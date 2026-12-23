/-
The orthonormal polynomials of a finite measure, in Plücker coordinates: definitions.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Jacobi matrices with a given spectrum: definitions

Let `lam c`, for `c` in a finite set `S`, be distinct real numbers and `v c` positive weights. The
vectors `v`, `lam * v`, `lam ^ 2 * v`, … span a flag in `ℝ^S`. Its Plücker coordinates are
`plucker lam v U`; normalised in every degree they are the numbers `m U` with
`m = normalized (plucker lam v) S`. The orthonormal basis adapted to the flag has the rows
`row m S i`, and `lam`, seen as a diagonal matrix, has in this basis the entries
`jacobi lam m S i j`: a tridiagonal matrix with positive entries next to the diagonal, whose
eigenvalues are the `lam c`.

The rows are defined from the coordinates `m` alone, so that the same formula makes sense for
limits of the coordinates of flags.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι]

/-- The Plücker coordinate on the set `U` of the flag spanned by `v`, `lam * v`, `lam ^ 2 * v`, …:
the product of the weights `v c` for `c` in `U` and of the differences `lam c - lam t` for `t < c`
in `U`. -/
noncomputable def plucker (lam v : ι → ℝ) (U : Finset ι) : ℝ :=
  (∏ c ∈ U, v c) * ∏ c ∈ U, ∏ t ∈ U with t < c, (lam c - lam t)

/-- The length of the coordinates `P` on the subsets of `S` with `i` elements. -/
noncomputable def degreeNorm (P : Finset ι → ℝ) (S : Finset ι) (i : ℕ) : ℝ :=
  √(∑ U ∈ S.powersetCard i, P U ^ 2)

/-- The coordinates `P`, divided by their length in every degree. -/
noncomputable def normalized (P : Finset ι → ℝ) (S U : Finset ι) : ℝ :=
  P U / degreeNorm P S U.card

/-- The entry in `c` of the `i`-th vector of the orthonormal basis adapted to the flag with the
normalised Plücker coordinates `m`; the first vector is the one with `i = 0`. -/
def row (m : Finset ι → ℝ) (S : Finset ι) (i : ℕ) (c : ι) : ℝ :=
  ∑ U ∈ (S.erase c).powersetCard i, (-1) ^ {t ∈ U | c < t}.card * (m U * m (insert c U))

/-- The entries of the diagonal matrix `lam` in the orthonormal basis adapted to the flag with the
normalised Plücker coordinates `m`. -/
def jacobi (lam : ι → ℝ) (m : Finset ι → ℝ) (S : Finset ι) (i j : ℕ) : ℝ :=
  ∑ c ∈ S, lam c * (row m S i c * row m S j c)

end StatementNotions.KhovanovFlow
