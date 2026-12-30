# Weak Mixing Forces Mild Mixing in Every Relatively Independent Product of Mildly Mixing Systems

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/JBKKS.ZVBBC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25774309  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25774308

## Abstract

A square-integrable function on an invertible probability-preserving system is called rigid if it returns to itself in mean square along some sequence of positive integer times tending to infinity. The system is mildly mixing if only the constants are rigid. We prove that in a relatively independent product of a nonempty finite or countable family of mildly mixing systems over a common factor, every rigid function lies in the closed span of the eigenfunctions. Thus such a product is mildly mixing if and only if it is weakly mixing, although weak mixing does not imply mild mixing in general. The spectral conclusion holds more generally along any fixed sequence of positive integer times tending to infinity along which each individual system has only constant rigid functions. We also prove that a mildly mixing system is relatively weakly mixing over a factor if and only if its relatively independent product with an arbitrary extension of that factor has, along every sequence of positive integer times tending to infinity, exactly the rigid functions pulled back from that extension. The proof bounds the dimension of a space of returning Hilbert–Schmidt kernels by the rank of their common domain projection.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_mild_mixing_relative_products/tree/main/lean (checked by Lean 4, `lake comparator`, and `nanoda`). All six numbered results, both examples, and the supporting statements (19 declarations total) are proved using only Lean's three standard axioms, with no custom axioms and no unproved mathematical inputs. See `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md` for the theorem-by-theorem map and verification instructions.

## Contents

- `paper/mild_mixing_relative_products_v1.pdf`: the paper (v1, 6 pages).
- `paper/mild_mixing_relative_products_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: license for the Lean 4 files and repository documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mild_mixing_relative_products/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_mild_mixing_relative_products/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 02:08:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982242** (`2026-12-30 02:46:13 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mild_mixing_relative_products/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_mild_mixing_relative_products/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (161 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 02:25:24 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 02:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
