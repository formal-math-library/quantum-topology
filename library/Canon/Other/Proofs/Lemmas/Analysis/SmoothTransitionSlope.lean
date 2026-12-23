import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The slope of the smooth transition

The slope of the smooth transition lies between `0` and `2`, its value in the middle.
-/

noncomputable section

open Real Filter
open scoped Topology

namespace Canon

lemma two_add_sq_le_exp_add_exp_neg (a : ℝ) : 2 + a ^ 2 ≤ exp a + exp (-a) := by
  have h : (a / 2) ^ 2 ≤ sinh (a / 2) ^ 2 := by
    rcases le_total 0 (a / 2) with ha | ha
    · exact pow_le_pow_left₀ ha (self_le_sinh_iff.2 ha) 2
    · have := pow_le_pow_left₀ (neg_nonneg.2 ha) (self_le_sinh_iff.2 (neg_nonneg.2 ha)) 2
      simpa [sinh_neg] using this
  have e : exp a + exp (-a) = 2 + 4 * sinh (a / 2) ^ 2 := by
    have h1 := cosh_eq a
    rw [show a = 2 * (a / 2) by ring, cosh_two_mul, cosh_sq'] at h1
    rw [show (2 * (a / 2) : ℝ) = a by ring] at h1
    linarith
  rw [e]
  linarith [show (a / 2) ^ 2 = a ^ 2 / 4 by ring]

/-- The slope of the smooth transition is at most `2`. -/
theorem deriv_smoothTransition_le_two (x : ℝ) : deriv smoothTransition x ≤ 2 := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  suffices h : ∀ y : ℝ, y ≠ 0 → y ≠ 1 → deriv smoothTransition y ≤ 2 by
    by_contra! hx
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually (eventually_gt_nhds hx))
    obtain ⟨y, hy0, hy1, hy⟩ : ∃ y : ℝ, y ≠ 0 ∧ y ≠ 1 ∧ dist y x < ε := by
      rcases eq_or_ne x 0 with rfl | h0
      · exact ⟨min (ε / 2) (1 / 2), (lt_min (by linarith) one_half_pos).ne',
          ne_of_lt ((min_le_right _ _).trans_lt (by norm_num)), by
          rw [dist_zero_right, norm_eq_abs, abs_of_pos (lt_min (by linarith) one_half_pos)]
          exact (min_le_left _ _).trans_lt (by linarith)⟩
      rcases eq_or_ne x 1 with rfl | h1
      · exact ⟨1 + ε / 2, by positivity, by linarith, by
          rw [dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith⟩
      exact ⟨x, h0, h1, by simpa using hε⟩
    linarith [hball hy, h y hy0 hy1]
  intro y hy0 hy1
  rcases lt_or_gt_of_ne hy0 with h0 | h0
  · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ((eventually_lt_nhds h0).mono
      fun z hz => smoothTransition.zero_of_nonpos hz.le), deriv_const]
    norm_num
  rcases lt_or_gt_of_ne hy1 with h1 | h1
  swap
  · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ((eventually_gt_nhds h1).mono
      fun z hz => smoothTransition.one_of_one_le hz.le), deriv_const]
    norm_num
  have key : ∀ z : ℝ, 0 < z → HasDerivAt expNegInvGlue (exp (-z⁻¹) * (z ^ 2)⁻¹) z := fun z hz => by
    have h : HasDerivAt (fun w : ℝ ↦ exp (-w⁻¹)) (exp (-z⁻¹) * (z ^ 2)⁻¹) z := by
      simpa using (hasDerivAt_inv hz.ne').neg.exp
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hz] with w hw
    simp [expNegInvGlue, not_le.2 hw]
  have hg := HasDerivAt.comp y (key (1 - y) (by linarith)) ((hasDerivAt_id' y).const_sub 1)
  have hd : HasDerivAt smoothTransition _ y :=
    (key y h0).div ((key y h0).add hg) (smoothTransition.pos_denom y).ne'
  rw [hd.deriv, div_le_iff₀ (pow_pos (smoothTransition.pos_denom y) 2)]
  have ef : expNegInvGlue y = exp (-y⁻¹) := by simp [expNegInvGlue, not_le.2 h0]
  have eg : expNegInvGlue (1 - y) = exp (-(1 - y)⁻¹) := by simp [expNegInvGlue, not_le.2 h1]
  simp only [ef, eg]
  set f := exp (-y⁻¹) with hf
  set g := exp (-(1 - y)⁻¹) with hg'
  have hy' : (0 : ℝ) < 1 - y := by linarith
  set a := (1 - y)⁻¹ - y⁻¹ with ha
  have hfg : f * exp (-a) = g := by rw [hf, hg', ← exp_add, ha]; ring_nf
  have hgf : g * exp a = f := by rw [hf, hg', ← exp_add, ha]; ring_nf
  have hsum : f * g * (2 + (2 + a ^ 2)) ≤ (f + g) ^ 2 := by
    calc f * g * (2 + (2 + a ^ 2)) ≤ f * g * (2 + (exp a + exp (-a))) :=
          mul_le_mul_of_nonneg_left (by linarith [two_add_sq_le_exp_add_exp_neg a])
            (mul_pos (exp_pos _) (exp_pos _)).le
      _ = 2 * (f * g) + f * (g * exp a) + g * (f * exp (-a)) := by ring
      _ = (f + g) ^ 2 := by rw [hfg, hgf]; ring
  have hrat : (y ^ 2)⁻¹ + ((1 - y) ^ 2)⁻¹ ≤ 8 + 2 * a ^ 2 := by
    rw [ha]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (2 * y - 1))
      (show 0 ≤ 1 - 2 * (y * (1 - y)) by nlinarith [sq_nonneg (2 * y - 1)])]
  nlinarith [mul_le_mul_of_nonneg_left hrat (mul_pos (exp_pos (-y⁻¹)) (exp_pos (-(1 - y)⁻¹))).le]

/-- The slope of the smooth transition is non-negative and bounded. -/
theorem exists_smoothTransition_deriv_le :
    ∃ M : ℝ, ∀ x, 0 ≤ deriv smoothTransition x ∧ deriv smoothTransition x ≤ M :=
  ⟨2, fun x => ⟨smoothTransition.monotone.deriv_nonneg, deriv_smoothTransition_le_two x⟩⟩

/-- The slope of the smooth transition is bounded in absolute value. -/
theorem exists_bound_deriv_smoothTransition : ∃ C, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C :=
  ⟨2, zero_le_two, fun x => (abs_of_nonneg smoothTransition.monotone.deriv_nonneg).trans_le
    (deriv_smoothTransition_le_two x)⟩

end Canon

end
