/-
The torus chart of real projective three-space does not depend on the square root.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.TorusVec

/-!
# The square root in the torus chart

The torus chart `Skein.RP3.torusChart` of real projective three-space is defined through a square
root `a` of the first coordinate `l`: `((l, m), t) ↦ [cos θ · a, sin θ · a / m]`.  The two square
roots give opposite vectors, hence the same point.

## Main results

* `Skein.RP3.circleSqrt_sq`: the square of the square root.
* `Skein.RP3.torusChart_sq_div`: the torus chart at `((a², a / b), t)` is the point
  `[cos θ · a, sin θ · b]` with `θ = angle t`.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-- The square of the square root of a unit complex number. -/
theorem circleSqrt_sq (l : Circle) : circleSqrt l ^ 2 = l := by
  rw [circleSqrt, ← Circle.exp_nsmul]
  have h : (2 : ℕ) • (Complex.arg (l : ℂ) / 2) = Complex.arg (l : ℂ) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [h, Circle.exp_arg]

/-- S1. The value of the torus chart does not depend on the square root. -/
theorem torusChart_sq_div (a b : Circle) (t : ℝ) :
    torusChart ((a ^ 2, a / b), t) = point (torusVec (angle t) a b) := by
  have h1 : circleSqrt (a ^ 2) ^ 2 = a ^ 2 := circleSqrt_sq _
  have h2 : circleSqrt (a ^ 2) = a ∨ circleSqrt (a ^ 2) = -a := by
    have h3 : ((circleSqrt (a ^ 2) : Circle) : ℂ) ^ 2 = (a : ℂ) ^ 2 := by
      rw [← Circle.coe_pow, h1, Circle.coe_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · exact Or.inl (Circle.coe_injective h)
    · exact Or.inr (Circle.coe_injective h)
  unfold torusChart
  rcases h2 with h | h
  · simp only [h]
    rw [div_div_cancel]
  · simp only [h]
    have h3 : -a / (a / b) = -b := by
      rw [neg_div, div_div_cancel]
    rw [h3, torusVec_neg, point_neg]

end Skein.RP3
