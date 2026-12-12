# Extremal exact-transversal polynomials

Computational supplement to *Extremal Exact-Transversal Polynomials of Uniform Hypertrees and Bichromatic Partitions of 2-Trees*, by Julian Allagan and Vitaly Voloshin.

## Reproduction

Requires Python 3.8 or later; no third-party dependencies or external data.

```sh
python3 verify_extremal_hypertrees.py
```

Do not use `python -O`, because it disables verification assertions. Runtime varies by machine. The script uses exact integer and rational arithmetic and a fixed random seed. It enumerates uniform incidence hypertrees, checks extremal bounds and structural criteria, and tests weighted certificates on nonuniform incidence forests. The mathematical proofs do not depend on computation.

## Citation

Cite the authors, this computational supplement, and the archived release DOI once assigned.
