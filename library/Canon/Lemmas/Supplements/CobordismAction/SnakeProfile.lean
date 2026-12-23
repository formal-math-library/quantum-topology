import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of a strip that turns twice

A level of the sum of two functions of one variable, of which the first has no critical point and
the second has two, is a curve in the plane that turns twice with respect to the first variable.
Both functions are squares near the first turn.  The second one can be deformed to a function
without critical points, such that far away nothing happens.

## Main definitions

* `Supplements.fallHeight`: the function without critical points.
* `Supplements.snakeHeight`: the functions with two critical points, and their deformation.

## Main results

* `Supplements.deriv_fallHeight_neg`: the slope of the first function.
* `Supplements.hasDerivAt_snakeHeight_of_lt`, `Supplements.hasDerivAt_snakeHeight_of_gt`: the
  slopes of the second.
-/

open Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Supplements

/-- The function `x ^ 2 - 1` up to `-5 / 8`, continued with negative slope by a line. -/
def fallHeight (x : ℝ) : ℝ :=
  smoothTransition (-8 * x - 4) * (x ^ 2 + x + 1) - x - 2

/-- The function is smooth. -/
theorem contDiff_fallHeight : ContDiff ℝ ∞ fallHeight :=
  (((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (((contDiff_id.pow 2).add contDiff_id).add contDiff_const)).sub contDiff_id).sub contDiff_const

/-- Up to `-5 / 8` the function is a square less one. -/
theorem fallHeight_of_le {x : ℝ} (hx : x ≤ -5 / 8) : fallHeight x = x ^ 2 - 1 := by
  rw [fallHeight, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- From `-1 / 2` on the function is affine. -/
theorem fallHeight_of_ge {x : ℝ} (hx : -1 / 2 ≤ x) : fallHeight x = -x - 2 := by
  rw [fallHeight, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The slope of the function is negative. -/
theorem deriv_fallHeight_neg (x : ℝ) : deriv fallHeight x < 0 := by
  have h₁ : HasDerivAt smoothTransition (deriv smoothTransition (-8 * x - 4)) (-8 * x - 4) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h₂ : HasDerivAt fallHeight (deriv smoothTransition (-8 * x - 4) * (-8) * (x ^ 2 + x + 1) +
      smoothTransition (-8 * x - 4) * (2 * x + 1) - 1) x := by
    have h₃ : HasDerivAt (fun x : ℝ => -8 * x - 4) (-8) x := by
      simpa using ((hasDerivAt_id x).const_mul (-8)).sub_const 4
    have h₄ : HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * x + 1) x := by
      simpa using ((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).add_const 1
    exact (((h₁.comp x h₃).mul h₄).sub (hasDerivAt_id x)).sub_const 2
  rw [h₂.deriv]
  have h₅ : 0 ≤ deriv smoothTransition (-8 * x - 4) := smoothTransition.monotone.deriv_nonneg
  have h₆ : smoothTransition (-8 * x - 4) * (2 * x + 1) ≤ 0 := by
    rcases le_or_gt (-8 * x - 4) 0 with h | h
    · rw [smoothTransition.zero_of_nonpos h, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) (by linarith)
  nlinarith [mul_nonneg h₅ (show 0 ≤ x ^ 2 + x + 1 by nlinarith [sq_nonneg (x + 1 / 2)])]

/-- The function is strictly decreasing. -/
theorem strictAnti_fallHeight : StrictAnti fallHeight :=
  strictAnti_of_deriv_neg deriv_fallHeight_neg

/-- A line up to `-3`, and the square of the variable from `-2` on when the first number is `1`; for
the first number `0` the line continues. -/
def snakeHeight (p : ℝ × ℝ) : ℝ :=
  p.1 * smoothTransition (p.2 + 3) * (p.2 ^ 2 - p.2 - 7) + p.2 + 7

/-- The functions are smooth. -/
theorem contDiff_snakeHeight : ContDiff ℝ ∞ snakeHeight :=
  (((contDiff_fst.mul (smoothTransition.contDiff.comp (contDiff_snd.add contDiff_const))).mul
    (((contDiff_snd.pow 2).sub contDiff_snd).sub contDiff_const)).add contDiff_snd).add
      contDiff_const

variable {c v : ℝ}

/-- Up to `-3` the functions are affine. -/
theorem snakeHeight_of_le (hv : v ≤ -3) : snakeHeight (c, v) = v + 7 := by
  simp only [snakeHeight, smoothTransition.zero_of_nonpos (show v + 3 ≤ 0 by linarith)]
  ring

/-- From `-2` on the functions are polynomials. -/
theorem snakeHeight_of_ge (hv : -2 ≤ v) :
    snakeHeight (c, v) = c * v ^ 2 + (1 - c) * (v + 7) := by
  simp only [snakeHeight, smoothTransition.one_of_one_le (show 1 ≤ v + 3 by linarith)]
  ring

/-- The slope up to `-3`. -/
theorem hasDerivAt_snakeHeight_of_lt (hv : v < -3) :
    HasDerivAt (fun v => snakeHeight (c, v)) 1 v :=
  ((hasDerivAt_id v).add_const 7).congr_of_eventuallyEq
    ((eventually_lt_nhds hv).mono fun _ h => snakeHeight_of_le h.le)

/-- The slope from `-2` on. -/
theorem hasDerivAt_snakeHeight_of_gt (hv : -2 < v) :
    HasDerivAt (fun v => snakeHeight (c, v)) (c * (2 * v) + (1 - c)) v := by
  have h : HasDerivAt (fun v : ℝ => c * v ^ 2 + (1 - c) * (v + 7)) (c * (2 * v) + (1 - c)) v := by
    simpa using ((hasDerivAt_pow 2 v).const_mul c).fun_add
      (((hasDerivAt_id v).add_const 7).const_mul (1 - c))
  exact h.congr_of_eventuallyEq ((eventually_gt_nhds hv).mono fun _ h => snakeHeight_of_ge h.le)

variable (hc : c ∈ Set.Icc (0 : ℝ) 1)

include hc

/-- The values are between those of a square and of a line. -/
theorem snakeHeight_eq (v : ℝ) : ∃ s ∈ Set.Icc (0 : ℝ) 1,
    snakeHeight (c, v) = s * v ^ 2 + (1 - s) * (v + 7) :=
  ⟨c * smoothTransition (v + 3), ⟨mul_nonneg hc.1 (smoothTransition.nonneg _),
    mul_le_one₀ hc.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩, by
      simp only [snakeHeight]
      ring⟩

/-- From `-3` on the values are not negative. -/
theorem snakeHeight_nonneg (hv : -3 ≤ v) : 0 ≤ snakeHeight (c, v) := by
  obtain ⟨s, hs, h⟩ := snakeHeight_eq hc v
  rw [h]
  exact add_nonneg (mul_nonneg hs.1 (sq_nonneg v)) (mul_nonneg (by linarith [hs.2]) (by linarith))

/-- Up to `0` the values are at most `9`. -/
theorem snakeHeight_le (hv : v ≤ 0) : snakeHeight (c, v) ≤ 9 := by
  rcases le_or_gt v (-3) with h₃ | h₃
  · rw [snakeHeight_of_le h₃]
    linarith
  obtain ⟨s, hs, h⟩ := snakeHeight_eq hc v
  rw [h]
  nlinarith [hs.1, hs.2, mul_nonneg hs.1 (show 0 ≤ 9 - v ^ 2 by nlinarith),
    mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2]) (show 0 ≤ 2 - v by linarith)]

/-- Far away the values are large. -/
theorem abs_le_abs_snakeHeight : |v| ≤ |snakeHeight (c, v)| + 7 := by
  rcases le_or_gt v (-3) with h₃ | h₃
  · rw [snakeHeight_of_le h₃]
    have := abs_sub_abs_le_abs_sub v (-7)
    rw [sub_neg_eq_add] at this
    norm_num at this
    linarith
  rcases le_or_gt v 1 with h₁ | h₁
  · have := abs_nonneg (snakeHeight (c, v))
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨s, hs, h⟩ := snakeHeight_eq hc v
  have h₂ : v ≤ snakeHeight (c, v) := by
    rw [h]
    nlinarith [hs.1, hs.2, mul_nonneg hs.1 (show 0 ≤ v ^ 2 - v by nlinarith)]
  rw [abs_of_pos (by linarith)]
  linarith [le_abs_self (snakeHeight (c, v))]

omit hc in
/-- Between `-3` and `-2` the values are at least `4`. -/
theorem four_le_snakeHeight (h₃ : -3 ≤ v) (h₂ : v ≤ -2) : 4 ≤ snakeHeight (1, v) := by
  obtain ⟨s, hs, h⟩ := snakeHeight_eq (c := 1) (by simp) v
  rw [h]
  nlinarith [mul_nonneg hs.1 (show 0 ≤ v ^ 2 - 4 by nlinarith),
    mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2]) (show 0 ≤ v + 3 by linarith)]

end Supplements
