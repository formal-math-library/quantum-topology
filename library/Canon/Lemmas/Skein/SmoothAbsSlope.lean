/-
The slope of the rounded absolute value is at most one.
-/
import Canon.Lemmas.Skein.Kink.Infty
import Canon.Lemmas.Analysis.SmoothTransitionSlope

/-!
# The slope of the rounded absolute value

The rounded absolute value `Skein.smoothAbs` is not monotone on `[0, ∞)`: it decreases on a part
of `1 < u < √2`.  But its slope is at most `1` in absolute value, so that a curve
`x = μ * smoothAbs (y / μ)` is transverse to every direction which is closer to the `x`-axis
than the diagonals.

## Main results

* `Skein.abs_deriv_smoothAbs_le`: the derivative of the rounded absolute value is at most `1` in
  absolute value.
* `Skein.abs_smoothAbs_sub_le`: the rounded absolute value is `1`-Lipschitz.
-/

open Real

noncomputable section

namespace Skein

/-- The derivative of the rounded absolute value is at most `1` in absolute value. -/
theorem abs_deriv_smoothAbs_le (u : ℝ) : |deriv smoothAbs u| ≤ 1 := by
  rw [(Kink.hasDerivAt_smoothAbs u).deriv]
  have h0 := deriv_smoothTransition_nonneg (2 - u * u)
  have h2 := deriv_smoothTransition_le_two (2 - u * u)
  have hs := smoothAbs_pos u
  have hu := abs_le_smoothAbs u
  rw [abs_div, abs_of_pos hs, div_le_one hs, abs_mul]
  have h1 : |1 - deriv smoothTransition (2 - u * u)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |u| * |1 - deriv smoothTransition (2 - u * u)| ≤ |u| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
    _ ≤ smoothAbs u := by rw [mul_one]; exact hu

/-- The rounded absolute value is `1`-Lipschitz. -/
theorem abs_smoothAbs_sub_le (u v : ℝ) : |smoothAbs u - smoothAbs v| ≤ |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := smoothAbs) (s := Set.univ) (C := 1)
    (fun x _ => (Kink.hasDerivAt_smoothAbs x).differentiableAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact abs_deriv_smoothAbs_le x) convex_univ
    (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using h

end Skein
