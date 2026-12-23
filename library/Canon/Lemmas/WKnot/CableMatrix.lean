import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The matrix of a cabled diagram

For a square array `T` of integers (the spans of a diagram) and directions `d i = ±1` of its
indices (the crossings): the matrix of the diagram in which every crossing is replaced by
parallel copies `(i, 0), (i, 1), …`, and the power series `det (1 + T (1 - e ^ (-s d x)))`
for signs `s i = ±1`.
-/

namespace WKnot

variable {J : Type*} [DecidableEq J]

/-- The span matrix of a cabled diagram: between copies of different crossings the entry of
`T`; between two copies `(i, c)` and `(i, e)` of the same crossing `1` if `e < c` and `0`
otherwise when `d i = 1`, and `1` if `c < e` and `0` otherwise when `d i ≠ 1`. -/
def cableSpan (T : J → J → ℤ) (d : J → ℤ) (p q : J × ℕ) : ℤ :=
  if p.1 = q.1 then
    if d p.1 = 1 then (if q.2 < p.2 then 1 else 0) else (if p.2 < q.2 then 1 else 0)
  else T p.1 q.1

/-- The matrix of a cabled diagram: `1` on the diagonal, and off the diagonal minus the
direction of the row times the entry of the cabled span matrix. -/
def cableMatrix (T : J → J → ℤ) (d : J → ℤ) (p q : J × ℕ) : ℤ :=
  if p = q then 1 else -(d p.1 * cableSpan T d p q)

/-- The power series `det (1 + T (1 - e ^ (-s d x)))`. -/
noncomputable def alexanderSeries [Fintype J] (T : J → J → ℤ) (d s : J → ℤ) : PowerSeries ℚ :=
  (1 + (Matrix.of fun i j => ((T i j : ℤ) : PowerSeries ℚ)) * Matrix.diagonal fun i =>
    1 - (((PowerSeries.isUnit_exp ℚ).unit ^ (-(s i * d i)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)).det

end WKnot
