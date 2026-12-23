import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# The coloured Jones function of the figure-eight knot

Habiro's formula for the coloured Jones polynomials of the figure-eight knot, as a function of an
integer with values in a commutative ring with a unit `t`:
`J n = [n] ∑_{k < n} ∏_{i = 1}^{k} (t ^ (4 n) + t ^ (-4 n) - t ^ (4 i) - t ^ (-4 i))` for `n ≥ 1`,
where `[n] = (t ^ (2 n) - t ^ (-2 n)) / (t ^ 2 - t ^ (-2))`, extended by `J 0 = 0` and
`J (-n) = -J n`.

* `QHolonomic.figureEightSeq t`: this function.
-/

namespace QHolonomic

variable {R : Type*} [CommRing R]

/-- The coloured Jones function of the figure-eight knot in the normalisation with the value
`[n]` on the unknot: for `n ≥ 1` the value at `n` is
`[n] ∑_{k < n} ∏_{i = 1}^{k} (t ^ (4 n) + t ^ (-4 n) - t ^ (4 i) - t ^ (-4 i))` with
`[n] = ∑_{j < n} t ^ (2 (n - 1 - 2 j))`; the value at `0` is `0` and the value at `-n` is minus
the value at `n`. -/
def figureEightSeq (t : Rˣ) (n : ℤ) : R :=
  (n.sign : R) * ((∑ j ∈ Finset.range n.natAbs,
      ((t ^ (2 * ((n.natAbs : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R)) *
    ∑ k ∈ Finset.range n.natAbs, ∏ i ∈ Finset.range k,
      (((t ^ (4 * (n.natAbs : ℤ)) : Rˣ) : R) + ((t ^ (-(4 * (n.natAbs : ℤ))) : Rˣ) : R) -
        ((t ^ (4 * ((i : ℤ) + 1)) : Rˣ) : R) - ((t ^ (-(4 * ((i : ℤ) + 1))) : Rˣ) : R)))

/-- The value at the colour `0` is `0`. -/
theorem figureEightSeq_zero (t : Rˣ) : figureEightSeq t 0 = 0 := by
  simp [figureEightSeq]

/-- The function is odd. -/
theorem figureEightSeq_neg (t : Rˣ) (n : ℤ) : figureEightSeq t (-n) = -figureEightSeq t n := by
  simp [figureEightSeq, Int.sign_neg]

end QHolonomic
