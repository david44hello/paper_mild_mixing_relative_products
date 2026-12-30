<!-- LIVE-LINKS-START -->
**Checked by Lean 4 and nanoda. Comparator verified the Lean declarations.**

All six numbered results, both examples and the supporting statements are proved. The proofs use Lean’s three standard axioms. No mathematical result is taken as an extra axiom or an unproved input.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof in the solution has the stated type. | Passed |
| nanoda | An independent proof checker accepted the solution. | Passed |
| Comparator | The 19 results match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mild_mixing_relative_products/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Weak Mixing Forces Mild Mixing in Every Relatively Independent Product of Mildly Mixing Systems

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mild_mixing_relative_products).

The systems are invertible, measure-preserving transformations of standard Borel probability spaces. To form the relative product, sample a point of the common base, then draw each coordinate independently from its conditional distribution. A vector returns along a sequence if its translates converge to it in complex L². Mild mixing means that only constants return along any sequence tending to infinity.

- **Theorem 1.** In a nonempty finite or countable relative product of mildly mixing systems, every returning vector along times tending to infinity belongs to the closed span of eigenfunctions. Mild mixing of the product is equivalent to weak mixing.
- **Theorem 2.** Suppose the first system is mildly mixing. Its relative square is ergodic exactly when, for every second extension and every sequence tending to infinity, the returning product vectors are precisely the pullbacks of the returning vectors of that extension. These conditions are also equivalent to mild mixing of the square.
- **Lemmas 3 and 4.** Fix a sequence of nonnegative integer times along which only constants return on the original system. Let P be a returning L² kernel representing an orthogonal projection. If the fibre rank is at most d, the complex span of returning kernels K with KP = K has dimension at most d. For a sequence tending to infinity, the range of the projection lies in an invariant finite-rank module.
- **Proposition 5 and Corollary 6.** In a nonempty finite or countable relative product, fix times tending to infinity along which each coordinate has only constant returns. Every product vector returning along those times has pure point spectrum. It is a limit of vectors returning along the same times, each lying in a finite-dimensional invariant space and in the tensor product over the base of invariant finite-rank modules of finitely many coordinates. For mildly mixing coordinates, mild mixing of the product is equivalent to ergodicity with only constant eigenfunctions. For mildly mixing coordinates, the product is mildly mixing if each coordinate has an ergodic relative square.
- **Section 5.** A relative rotation by an irrational number of turns on ℝ/ℤ gives an ergodic relative product of Bernoulli systems with a nonconstant returning eigenfunction. The first example also gives two mildly mixing extensions with an ergodic relative product that fails mild mixing. The second example realizes every invertible standard Borel probability system as a factor of a joining of two Haar shifts.

## What the proof constructs

The [main declarations](RigidProducts/Paper/Results.lean) use the [definitions](RigidProducts/Defs/Registry.lean) of the systems, their conditional laws and the operators represented by kernels. Lean constructs disintegrations, relative products, measurable spectral decompositions, and the action of a kernel of essentially bounded fibre Hilbert–Schmidt norm on one coordinate. The proofs also construct a nontrivial rigid factor from a nonconstant returning vector. Lean proves that the eigenfunction criterion for weak mixing is equivalent to ergodicity of the Cartesian square. The proof equates the fixed-vector criterion with measure-theoretic ergodicity.

The [claim map](CLAIM_MAP.tsv) lists the 19 statements. The [reading guide](WHAT_TO_READ.md) follows the proofs, including the arguments that differ from the paper.

## How to verify

Install Lean through elan, then run the following from this directory. The pinned toolchain and Mathlib version are 4.37.1. Use a system with support for the Lake comparator sandbox.

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator
```

The first command builds the solution, scans the source and checks the axiom dependencies of the declarations listed in [the report](AUDIT.md). The comparator builds a separate file of statements and checks the solution against it. Only the statement file contains open proof bodies. A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. See the repository license.

All rights reserved.
