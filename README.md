# Extremal Exact-Transversal Polynomials — Computational Supplement

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25135719.svg)](https://doi.org/10.5281/zenodo.25135719)

This is the verification script for the manuscript

> J. Allagan, V. Voloshin, G. Morgan, R. Lopez-Bonilla and S. Langley,
> *Extremal Exact-Transversal Polynomials of Uniform Hypertrees and Bichromatic Partitions of 2-Trees* (2026).

No result in the paper depends on this computation. The script is an independent check.

## Requirements

Python 3.8 or later, with the standard library only. No external data is used.

## Usage

```bash
python3 verify_extremal_hypertrees.py
```

Do **not** run it with `python -O`: that disables the assertions, and the script exits if they are off.

## What is checked

All checks use exact integer and rational arithmetic, and random instances use a fixed seed. The script enumerates `r`-uniform hypertrees up to isomorphism (`r = 3, 4, 5`, sizes as in Table 1 of the paper) and verifies the following:

| Check | Statement |
|---|---|
| T1 | Universal moments `H(b) = r b^N`, `b H'(b) = mu H(b)` |
| T2 | Two-sided extremal theorem: both quotients lie in `Z_{>=0}[z]` |
| T3 | Equivalence of conditions (a)–(e) of the characterization theorem and the linear-time recognition |
| T4 | Quantitative stability bound |
| T5 | Attainability in every residue class (s-suns with petals) |
| T6 | Integral lattice criterion and weighted min/max recursion on random nonuniform incidence forests, against brute force |
| T7 | Classification of 9-vertex extremal 2-trees (the double sun) |
| T8 | Wasserstein stability bound |
| T9 | Full row rank and the postorder certificate for forests |
| T10 | Brute-force recomputation of `H` for hypertrees with at most 17 vertices |
| T11 | Upper equality case of the Wiener bound; min/max recursion against the support of `H` |
| T12 | Constructive recognition: the certificate `(E0, F0, beta)` |

## Expected output

The script prints the per-size counts of hypertrees and lower-extremal hypertrees (Table 1 of the paper). It then reports 400 eligible random forests with 1200 weight vectors, 234 brute-force hypertrees, and that all checks passed. A run takes about one minute on a typical machine.

## Citation

If you use this code, please cite the paper above and the archived release:

> J. Allagan, V. Voloshin, G. Morgan, R. Lopez-Bonilla and S. Langley,
> Computational supplement to *Extremal Exact-Transversal Polynomials of Uniform Hypertrees and Bichromatic Partitions of 2-Trees*, version 1.0.0, Zenodo (2026). https://doi.org/10.5281/zenodo.25135719

## License

MIT (see `LICENSE`).
