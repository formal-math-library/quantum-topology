import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Habiro's sum for the figure-eight knot at a root of unity

At `q = exp (2πi a / N)`, `a` real, the factors of Habiro's formula for the coloured Jones
polynomials of the figure-eight knot are real numbers. This file names these factors, their
products and the sum; that the sum is the value of the polynomial of the knot is proved in
`Canon.Lemmas.VolumeConjecture.FigureEightValue`.

## Main definitions

* `VolumeConjecture.figureEightFactor a N i`: the number `2 cos (2πa) - 2 cos (2πa i / N)`.
* `VolumeConjecture.figureEightProd a N k`: the product of the factors `1, …, k`.
* `VolumeConjecture.figureEightSum a N`: the sum of the products for `k < N`.
-/

namespace VolumeConjecture

/-- The factor `2 cos (2πa) - 2 cos (2πa i / N)` of Habiro's formula for the figure-eight knot at
`q = exp (2πi a / N)`. -/
noncomputable def figureEightFactor (a : ℝ) (N i : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi * a) - 2 * Real.cos (2 * Real.pi * a * i / N)

/-- The product of the factors `figureEightFactor a N i` for `i = 1, …, k`. -/
noncomputable def figureEightProd (a : ℝ) (N k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, figureEightFactor a N (i + 1)

/-- The sum of the products `figureEightProd a N k` for `k < N`: the value of the `N`-th coloured
Jones polynomial of the figure-eight knot at `q = exp (2πi a / N)`. -/
noncomputable def figureEightSum (a : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, figureEightProd a N k

end VolumeConjecture
