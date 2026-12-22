// (C) 2009-2026, Kees Verruijt, Harlingen, The Netherlands.

//! EByte ECAN-E01 / ECAN-W01 CAN-to-Ethernet gateways, raw CAN frames over TCP.
//!
//! The gateway speaks a line of fixed 13-byte records over TCP (port 8881 for
//! CAN1 on an E01/E01S, and the same on the W01/W01S):
//!
//!   88 1c ff 00 09 3f 9f dc ff ff ff ff ff
//!
//!   b0   frame info: bit 7 extended, bit 6 remote, bits 3-0 the data length;
//!        bits 5-4 are reserved and must be zero (they select the bit rate
//!        command on a W01, which this codec never sends)
//!   b1-4 identifier, big-endian
//!   b5-12 the eight data bytes, always eight: the length says how many count
//!
//! There is no sync word and no checksum, so a record can only be recognised by
//! its shape: the reserved bits must be zero, the length at most eight and the
//! identifier no wider than the kind allows. A record that fails those checks is
//! skipped one byte at a time until the next one lines up. Records may be split
//! across TCP segments and several may arrive together; until two records are
//! found in a row, a record only counts once the start of the next one is seen
//! to be plausible too (or the stream ends), so how the reads split the stream
//! never changes what comes out.
//!
//! When the gateway has more TCP clients than it allows it drops the connection
//! and answers with the 13 ASCII bytes `Sorry,Limited`, which is reported as an
//! error rather than decoded as a frame.
//!
//! Protocol from the EByte manual (E01/E01S §4.1.3, W01/W01S §4.2.7),
//! cross-checked against pmarches/ecan-bridge and kolyag87/UDP_CAN.
//!
//! Every record is one CAN frame, so the codec joins fast-packets on the way in
//! and splits a message into frames on the way out, as [`super::usb_can_a`] does.
//! Frames are stamped with the time they are received.

use smallvec::SmallVec;

use super::raw_can::CanFrame;

/// Bytes in a record.
pub const FRAME_LEN: usize = 13;

/// The gateway's answer when it has no free TCP client slot: 13 ASCII
/// bytes, sent instead of records.
pub const LIMITED: &[u8; 13] = b"Sorry,Limited";

/// What [`LIMITED`] means, for the user.
pub(crate) const SATURATED: &str = "the EByte gateway has no free TCP client slot (it answered \"Sorry,Limited\"): \
     disconnect another client, or raise its limit";

/// Append the record that carries `frame`.
pub(crate) fn encode_frame(frame: &CanFrame, out: &mut Vec<u8>) {
    debug_assert!(frame.data.len() <= 8);
    let start = out.len();
    out.resize(start + FRAME_LEN, 0);
    let rec = &mut out[start..];
    rec[0] = (u8::from(frame.extended) << 7) | (frame.data.len() as u8);
    rec[1..5].copy_from_slice(&frame.id.to_be_bytes());
    rec[5..5 + frame.data.len()].copy_from_slice(&frame.data);
}

/// What a record holds.
enum Record {
    Data(CanFrame),
    /// A remote frame: skipped.
    Other,
}

/// The record at the start of `r`, or `None` when that is no record.
fn record(r: &[u8; FRAME_LEN]) -> Option<Record> {
    let info = r[0];
    // Bits 5-4 select the bit rate command on a W01; a data record never sets
    // them. The length is the low nibble.
    if info & 0x30 != 0 {
        return None;
    }
    let extended = info & 0x80 != 0;
    let remote = info & 0x40 != 0;
    let len = usize::from(info & 0x0f);
    if len > 8 {
        return None;
    }
    let id = u32::from_be_bytes([r[1], r[2], r[3], r[4]]);
    let id_mask = if extended { 0x1fff_ffff } else { 0x7ff };
    // An identifier outside the kind's width means the bytes are not a record.
    if id & !id_mask != 0 {
        return None;
    }
    if remote {
        return Some(Record::Other);
    }
    Some(Record::Data(CanFrame {
        id,
        extended,
        data: SmallVec::from_slice(&r[5..5 + len]),
    }))
}

/// Bytes of the next record that [`plausible`] looks at.
const LOOK_AHEAD: usize = 3;

/// Whether `b`, however few bytes of it there are, can start a record.
fn plausible(b: &[u8]) -> bool {
    let Some((&info, id)) = b.split_first() else {
        return true;
    };
    // The largest identifier, byte by byte from the high end.
    let max: [u8; 2] = if info & 0x80 != 0 {
        [0x1f, 0xff]
    } else {
        [0, 0]
    };
    info & 0x30 == 0 && info & 0x0f <= 8 && id.iter().zip(max).all(|(&b, max)| b <= max)
}

/// How many bytes at the end of `b` are the start of [`LIMITED`], which
/// the next read may complete. Its first byte occurs nowhere else in it,
/// so only the last such byte can start it.
fn limited_start(b: &[u8]) -> usize {
    let tail = &b[b.len().saturating_sub(LIMITED.len() - 1)..];
    match tail.iter().rposition(|&c| c == LIMITED[0]) {
        Some(i) if LIMITED.starts_with(&tail[i..]) => tail.len() - i,
        _ => 0,
    }
}

/// The records in a byte stream that may split them, or lose a byte.
///
/// Whatever the reads, the same stream gives the same frames: a record is
/// only decided once the bytes that decide it are there, so bytes that may
/// still turn out to be the start of [`LIMITED`], or the start of the next
/// record that a record not yet in line needs, wait for the next read.
#[derive(Debug, Default)]
pub struct Records {
    /// Bytes not decided yet.
    buf: Vec<u8>,
    /// Whether the last record was followed by another, so that the next one
    /// starts where that ended.
    aligned: bool,
    /// Bytes skipped to find the next record.
    pub skipped: u64,
    /// Set when the gateway answered that it is out of TCP client slots.
    /// Nothing after that is read.
    pub saturated: bool,
}

impl Records {
    /// Call `each` for every data record `bytes` completes.
    pub fn push(&mut self, bytes: &[u8], each: impl FnMut(CanFrame)) {
        if self.saturated {
            return;
        }
        self.buf.extend_from_slice(bytes);
        self.decode(false, each);
    }

    /// The stream has ended: call `each` for the records still waiting on
    /// bytes that will not come. A capture of a single record is one.
    pub fn finish(&mut self, each: impl FnMut(CanFrame)) {
        if self.saturated {
            return;
        }
        self.decode(true, each);
    }

    fn decode(&mut self, ended: bool, mut each: impl FnMut(CanFrame)) {
        // The reply ends the records where it starts, even inside one cut
        // short; bytes that may be its start are no record's yet.
        let reply = self.buf.windows(LIMITED.len()).position(|w| w == LIMITED);
        let (end, last) = match reply {
            Some(at) => {
                self.saturated = true;
                (at, true)
            }
            None if ended => (self.buf.len(), true),
            None => (self.buf.len() - limited_start(&self.buf), false),
        };
        let data = &self.buf[..end];
        let mut at = 0;
        while data.len() - at >= FRAME_LEN {
            let (r, rest) = data[at..].split_at(FRAME_LEN);
            let r: &[u8; FRAME_LEN] = r.try_into().expect("13 bytes");
            let next = &rest[..rest.len().min(LOOK_AHEAD)];
            // With no sync word, data bytes can look like a record (eight
            // zeros do). Until two records are found in a row, one counts
            // only when the start of the next can be a record too, so it
            // waits for that unless nothing more will come.
            let found = match record(r) {
                Some(found) if self.aligned => Some(found),
                Some(_) if next.len() < LOOK_AHEAD && !last => break,
                Some(found) => plausible(next).then_some(found),
                None => None,
            };
            let Some(found) = found else {
                self.aligned = false;
                self.skipped += 1;
                at += 1;
                continue;
            };
            self.aligned = true;
            at += FRAME_LEN;
            if let Record::Data(frame) = found {
                each(frame);
            }
        }
        if last {
            self.buf.clear();
        } else {
            self.buf.drain(..at);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(s: &str) -> Vec<u8> {
        s.split_whitespace()
            .map(|b| u8::from_str_radix(b, 16).unwrap())
            .collect()
    }

    fn frames(wire: &[u8]) -> Vec<CanFrame> {
        read(&[wire]).0
    }

    /// The frames and the saturation flag of `reads`, one after another,
    /// to the end of the stream.
    fn read(reads: &[&[u8]]) -> (Vec<CanFrame>, bool) {
        let mut records = Records::default();
        let mut out = Vec::new();
        for bytes in reads {
            records.push(bytes, |f| out.push(f));
        }
        records.finish(|f| out.push(f));
        (out, records.saturated)
    }

    /// `wire` gives the same frames and the same saturation however reads
    /// split it: at every offset, at every pair of offsets, and one byte at
    /// a time. Returns the one-read result.
    fn split_anywhere(wire: &[u8]) -> (Vec<CanFrame>, bool) {
        let whole = read(&[wire]);
        for a in 0..=wire.len() {
            let got = read(&[&wire[..a], &wire[a..]]);
            assert_eq!(got, whole, "split at {a}");
            for b in a..=wire.len() {
                let got = read(&[&wire[..a], &wire[a..b], &wire[b..]]);
                assert_eq!(got, whole, "split at {a} and {b}");
            }
        }
        let bytes: Vec<&[u8]> = wire.chunks(1).collect();
        assert_eq!(read(&bytes), whole, "one byte at a time");
        whole
    }

    /// The golden record from the issue's implementation prep: a Furuno
    /// Heave (PGN 65280) from source 0x09.
    #[test]
    fn the_golden_record() {
        let got = frames(&hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff"));
        assert_eq!(got.len(), 1);
        assert_eq!((got[0].id, got[0].extended), (0x1cff0009, true));
        assert_eq!(
            got[0].data.as_slice(),
            &[0x3f, 0x9f, 0xdc, 0xff, 0xff, 0xff, 0xff, 0xff]
        );
    }

    #[test]
    fn an_encoded_record_has_the_issue_layout() {
        let mut out = Vec::new();
        encode_frame(
            &CanFrame {
                id: 0x1cff0009,
                extended: true,
                data: SmallVec::from_slice(&[0x3f, 0x9f, 0xdc, 0xff, 0xff, 0xff, 0xff, 0xff]),
            },
            &mut out,
        );
        assert_eq!(out, hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff"));
    }

    /// A short frame is padded to the always-eight data bytes.
    #[test]
    fn a_short_frame_is_padded_to_thirteen() {
        let mut out = Vec::new();
        encode_frame(
            &CanFrame {
                id: 0x123,
                extended: false,
                data: SmallVec::from_slice(&[0x11, 0x22]),
            },
            &mut out,
        );
        assert_eq!(out.len(), FRAME_LEN);
        assert_eq!(out, hex("02 00 00 01 23 11 22 00 00 00 00 00 00"));
        let got = frames(&out);
        assert_eq!(got[0].data.as_slice(), &[0x11, 0x22]);
    }

    #[test]
    fn a_record_split_across_reads_is_joined() {
        let wire = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        let mut records = Records::default();
        let mut got = Vec::new();
        records.push(&wire[..7], |f| got.push(f));
        assert!(got.is_empty());
        records.push(&wire[7..], |f| got.push(f));
        // Not in line yet: it waits to see the next record start, or the
        // end of the stream.
        assert!(got.is_empty());
        records.finish(|f| got.push(f));
        assert_eq!(got.len(), 1);
    }

    #[test]
    fn several_records_in_one_read_all_come_out() {
        let mut wire = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        wire.extend(hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff"));
        assert_eq!(frames(&wire).len(), 2);
    }

    /// The saturation reply is 13 bytes, which is exactly a record long: it
    /// must be recognised, whole or split across reads, and yield no frame.
    #[test]
    fn the_saturation_reply_is_recognised_however_it_is_split() {
        for split in 1..LIMITED.len() {
            let mut records = Records::default();
            let mut got = Vec::new();
            records.push(&LIMITED[..split], |f| got.push(f));
            records.push(&LIMITED[split..], |f| got.push(f));
            assert!(got.is_empty(), "split at {split}: {got:?}");
            assert!(records.saturated, "split at {split}");
        }
        // And whole, in one read.
        let mut records = Records::default();
        let mut got = Vec::new();
        records.push(LIMITED, |f| got.push(f));
        assert!(got.is_empty());
        assert!(records.saturated);
    }

    /// A record that arrives before the reply still comes out: the reply
    /// only ends the stream from the point it is seen.
    #[test]
    fn records_before_the_saturation_reply_still_come_out() {
        let mut wire = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        wire.extend_from_slice(LIMITED);
        let mut records = Records::default();
        let mut got = Vec::new();
        records.push(&wire, |f| got.push(f));
        assert_eq!(got.len(), 1);
        assert!(records.saturated);
    }

    /// A lost byte, the reserved bits set, a length above eight and noise
    /// before the first record: only whole, good records come out.
    #[test]
    fn a_reader_finds_the_records_again() {
        let good = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");

        let mut lost = good.clone();
        lost.remove(6);
        assert!(frames(&lost).is_empty());

        // Reserved bits 5-4 set: the W01 bit rate command, not a record.
        let mut reserved = good.clone();
        reserved[0] |= 0x30;
        assert!(frames(&reserved).is_empty());

        // Length above eight.
        let mut long = good.clone();
        long[0] = (long[0] & 0xf0) | 0x09;
        assert!(frames(&long).is_empty());

        // Noise before a good record: it is found.
        let mut wire = vec![0xaa, 0x55, 0x00];
        wire.extend(&good);
        assert_eq!(frames(&wire).len(), 1);
    }

    /// A stream cut inside a record leaves data bytes first. Eight zeros
    /// look like an empty standard frame, which must not swallow the start
    /// of the real record behind it.
    #[test]
    fn data_that_looks_like_a_record_does_not_hide_the_next_one() {
        let good = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        let mut wire = vec![0; 8];
        wire.extend(good.repeat(2));
        let got = frames(&wire);
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(got.iter().all(|f| f.id == 0x1cff0009));
    }

    /// The reply behind a record that was cut short: found wherever the
    /// reads split it, also when its first bytes would complete that
    /// record, and no frame is made of them.
    #[test]
    fn the_reply_is_found_behind_a_cut_record() {
        let mut wire = hex("88 1c ff 00 09");
        wire.extend_from_slice(LIMITED);
        assert_eq!(split_anywhere(&wire), (vec![], true));

        // Aligned by the records before it, the start of the reply must
        // still not be read as the cut record's data.
        let good = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        let mut wire = good.repeat(2);
        wire.extend(hex("88 1c ff 00 09"));
        wire.extend_from_slice(LIMITED);
        let (got, saturated) = split_anywhere(&wire);
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(saturated);
    }

    /// A record right before the reply comes out however the reads split
    /// the two, even when only the reply's first byte follows the record.
    #[test]
    fn a_record_before_a_split_reply_is_kept() {
        let good = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        let mut wire = good.clone();
        wire.extend_from_slice(LIMITED);
        let (got, saturated) = read(&[&wire[..FRAME_LEN + 1], &wire[FRAME_LEN + 1..]]);
        assert_eq!(got, frames(&good));
        assert!(saturated);
        assert_eq!(split_anywhere(&wire), (frames(&good), true));
    }

    /// The eight zeros of a cut record, then the start of the real one, in
    /// one read: they wait for the rest instead of becoming an empty frame
    /// that eats the real record's header.
    #[test]
    fn a_record_is_not_confirmed_by_nothing_after_it() {
        let good = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        let mut wire = vec![0; 8];
        wire.extend(good.repeat(2));
        let (got, _) = read(&[&wire[..13], &wire[13..]]);
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(got.iter().all(|f| f.id == 0x1cff0009));
        assert_eq!(split_anywhere(&wire).0, got);
    }

    /// A lone record waits for what follows it, but the end of the stream
    /// decides it: a capture of one record has that record.
    #[test]
    fn a_single_record_capture_comes_out_at_the_end() {
        let good = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        let mut records = Records::default();
        let mut got = Vec::new();
        records.push(&good, |f| got.push(f));
        assert!(got.is_empty());
        records.finish(|f| got.push(f));
        assert_eq!(got.len(), 1);
        assert_eq!(split_anywhere(&good).0, got);
    }

    /// Data bytes that start like the reply but are not it are released
    /// as data once they stop matching, and the records stay in line.
    #[test]
    fn data_that_starts_like_the_reply_is_still_data() {
        let mut wire = Vec::new();
        for data in [
            b"Sorry,Li".as_slice(),
            b"xxxxxSor",
            b"ry,Limit",
            b"S\0\0\0\0\0\0S",
        ] {
            wire.extend(hex("88 1c ff 00 09"));
            wire.extend_from_slice(data);
        }
        let (got, saturated) = split_anywhere(&wire);
        assert!(!saturated);
        assert_eq!(got.len(), 4, "{got:?}");
        assert_eq!(got[0].data.as_slice(), b"Sorry,Li");
        assert_eq!(got[3].data.as_slice(), b"S\0\0\0\0\0\0S");
    }

    /// Every stream the other tests use, split every way: the reads never
    /// change what comes out.
    #[test]
    fn the_reads_never_change_the_frames() {
        let good = hex("88 1c ff 00 09 3f 9f dc ff ff ff ff ff");
        let short = hex("02 00 00 01 23 11 22 00 00 00 00 00 00");
        let remote = hex("c0 00 00 01 23 00 00 00 00 00 00 00 00");
        let mut lost = good.clone();
        lost.remove(6);
        let streams: Vec<Vec<u8>> = vec![
            good.clone(),
            good.repeat(3),
            [good.clone(), short.clone(), remote, good.clone()].concat(),
            [vec![0xaa, 0x55, 0x00], good.clone(), short].concat(),
            [lost, good.clone(), good.clone()].concat(),
            [vec![0; 8], good.repeat(2)].concat(),
            [good.clone(), LIMITED.to_vec(), good.clone()].concat(),
            [hex("88 1c ff"), LIMITED.to_vec()].concat(),
            LIMITED.to_vec(),
        ];
        for wire in streams {
            split_anywhere(&wire);
        }
    }

    #[test]
    fn the_reply_starts_with_a_byte_it_has_nowhere_else() {
        assert!(!LIMITED[1..].contains(&LIMITED[0]));
        assert_eq!(limited_start(b"xxSorry"), 5);
        assert_eq!(limited_start(b"Sorry,Limite"), 12);
        assert_eq!(limited_start(b"Sorry,x"), 0);
        assert_eq!(limited_start(b""), 0);
    }
}
