/-
Angles counted anticlockwise from a point of a circle about the origin.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Counting anticlockwise along a circle about the origin

For points `w` and `p` of a circle about the origin, the number
`toIcoMod Real.two_pi_pos 0 (Complex.arg (p / w))` of `[0, 2π)` is the angle from `w` to `p`,
counted anticlockwise.  It is less than `π` when `p / w` lies in the upper half plane and more
than `π` when `p / w` lies in the lower half plane.  Seen from a point `w` to the left of the
imaginary axis, the point `-i` therefore comes before the point `i`.
-/

open Complex
open scoped Real

namespace PlanarCurve

/-- The anticlockwise angle of a point of the upper half plane is less than `π`. -/
theorem toIcoMod_arg_lt_pi {u : ℂ} (h : 0 < u.im) :
    toIcoMod Real.two_pi_pos 0 (arg u) < π := by
  have h1 : 0 ≤ arg u := arg_nonneg_iff.2 h.le
  have h2 : arg u < π := arg_lt_pi_iff.2 (Or.inr h.ne')
  rw [(toIcoMod_eq_self Real.two_pi_pos).2 ⟨h1, by linarith [Real.pi_pos]⟩]
  exact h2

/-- The anticlockwise angle of a point of the lower half plane is more than `π`. -/
theorem pi_lt_toIcoMod_arg {u : ℂ} (h : u.im < 0) :
    π < toIcoMod Real.two_pi_pos 0 (arg u) := by
  have h1 : arg u < 0 := arg_neg_iff.2 h
  have h2 : -π < arg u := neg_pi_lt_arg u
  have h3 : toIcoMod Real.two_pi_pos 0 (arg u) = arg u + 2 * π :=
    (toIcoMod_eq_iff Real.two_pi_pos).2 ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  rw [h3]
  linarith

/-- The imaginary part of `y i / w`. -/
theorem ofReal_mul_I_div_im (y : ℝ) (w : ℂ) :
    ((y : ℂ) * I / w).im = y * w.re / normSq w := by
  simp [div_im]

/-- Counted anticlockwise from a point to the left of the imaginary axis, the point `-i` comes
before the point `i`. -/
theorem toIcoMod_arg_neg_I_div_lt {w : ℂ} (hw : w.re < 0) :
    toIcoMod Real.two_pi_pos 0 (arg (-I / w)) < toIcoMod Real.two_pi_pos 0 (arg (I / w)) := by
  have hn : 0 < normSq w := normSq_pos.2 fun h => by simp [h] at hw
  have h1 : 0 < (-I / w).im := by
    have := ofReal_mul_I_div_im (-1) w
    rw [ofReal_neg, ofReal_one, neg_one_mul] at this
    rw [this]
    exact div_pos (by linarith) hn
  have h2 : (I / w).im < 0 := by
    have := ofReal_mul_I_div_im 1 w
    rw [ofReal_one, one_mul] at this
    rw [this]
    exact div_neg_of_neg_of_pos (by linarith) hn
  exact (toIcoMod_arg_lt_pi h1).trans (pi_lt_toIcoMod_arg h2)

end PlanarCurve
