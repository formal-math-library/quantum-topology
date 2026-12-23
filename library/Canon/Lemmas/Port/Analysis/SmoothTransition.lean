import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The smooth transition

It is strictly increasing between `0` and `1`, with positive slope there and slope `2` in the
middle.
-/

noncomputable section

open Real Filter
open scoped Topology

namespace Port

theorem smoothTransition_strictMonoOn : StrictMonoOn smoothTransition (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · rw [← h0, smoothTransition.zero]
    exact smoothTransition.pos_of_pos (h0 ▸ hxy)
  rcases eq_or_lt_of_le hy.2 with h1 | h1
  · rw [h1, smoothTransition.one]
    exact smoothTransition.lt_one_of_lt_one (h1 ▸ hxy)
  simp only [smoothTransition]
  rw [div_lt_div_iff₀ (smoothTransition.pos_denom x) (smoothTransition.pos_denom y)]
  have ha : expNegInvGlue x < expNegInvGlue y := by
    simp only [expNegInvGlue, not_le.2 h0, not_le.2 (h0.trans hxy), if_false]
    exact exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ (h0.trans hxy) h0).2 hxy))
  have hb : expNegInvGlue (1 - y) ≤ expNegInvGlue (1 - x) :=
    expNegInvGlue.monotone (by linarith)
  nlinarith [expNegInvGlue.pos_of_pos h0, expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith),
    expNegInvGlue.nonneg (1 - y)]

theorem smoothTransition_hasDerivAt_half : HasDerivAt smoothTransition 2 (1 / 2) := by
  have he : HasDerivAt expNegInvGlue (4 * exp (-2)) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ exp (-x⁻¹)) (4 * exp (-2)) (1 / 2) := by
      refine ((hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg.exp).congr_deriv ?_
      norm_num
      ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    simp [expNegInvGlue, not_le.2 hx]
  have he' : HasDerivAt (fun x : ℝ ↦ expNegInvGlue (1 - x)) (-(4 * exp (-2))) (1 / 2) := by
    have h := HasDerivAt.comp (1 / 2 : ℝ) (h₂ := expNegInvGlue)
      (show HasDerivAt expNegInvGlue (4 * exp (-2)) (1 - 1 / 2) by norm_num; simpa using he)
      ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1)
    simpa [Function.comp_def] using h
  have hd := smoothTransition.pos_denom (1 / 2)
  refine (he.div (he.add he') hd.ne').congr_deriv ?_
  have h2 : expNegInvGlue (1 / 2) = exp (-2) := by norm_num [expNegInvGlue]
  have h3 : expNegInvGlue (1 - 1 / 2) = exp (-2) := by norm_num [expNegInvGlue]
  simp only [Pi.add_apply, h2, h3]
  field_simp
  ring

theorem deriv_smoothTransition_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < deriv smoothTransition x := by
  have key : ∀ y : ℝ, 0 < y → HasDerivAt expNegInvGlue (exp (-y⁻¹) * (y ^ 2)⁻¹) y := fun y hy => by
    have h : HasDerivAt (fun z : ℝ ↦ exp (-z⁻¹)) (exp (-y⁻¹) * (y ^ 2)⁻¹) y := by
      simpa using (hasDerivAt_inv hy.ne').neg.exp
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hy] with z hz
    simp [expNegInvGlue, not_le.2 hz]
  have hg := HasDerivAt.comp x (key (1 - x) (by linarith)) ((hasDerivAt_id' x).const_sub 1)
  have hd : HasDerivAt smoothTransition _ x :=
    (key x h0).div ((key x h0).add hg) (smoothTransition.pos_denom x).ne'
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos (smoothTransition.pos_denom x) 2)
  have f0 := expNegInvGlue.pos_of_pos h0
  have g0 := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)
  have d0 : 0 < exp (-x⁻¹) * (x ^ 2)⁻¹ := by positivity
  have d1 : 0 < exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹ := by
    have : (0 : ℝ) < 1 - x := by linarith
    positivity
  nlinarith [mul_pos d0 g0, mul_pos f0 d1]

lemma smoothTransition_lt_half {x : ℝ} (h : x < 1 / 2) : smoothTransition x < 1 / 2 := by
  rcases le_or_gt x 0 with h0 | h0
  · simp [smoothTransition.zero_of_nonpos h0]
  · have hlt : expNegInvGlue x < expNegInvGlue (1 - x) := by
      simp only [expNegInvGlue, h0.not_ge, (by linarith : ¬ (1 - x ≤ 0)), if_false]
      gcongr
      linarith
    rw [smoothTransition, div_lt_div_iff₀ (smoothTransition.pos_denom x) two_pos]
    linarith

theorem smoothTransition_half : smoothTransition (1 / 2) = 1 / 2 := by
  have := smoothTransition.pos_denom (1 / 2)
  rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at *
  field_simp
  ring

end Port
