import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Closing a strip by a cap

The strip `0 ≤ im z ≤ 1` is closed off on the left of the line `re z = -1` by a smooth cap, the
zero set of one function with nowhere vanishing differential there, and the strip is retracted
onto the part behind the cap.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Real

namespace Canon

/-- The profile of the cap: `0` up to `-2`, then increasing, `2` at `-1`. -/
def capProfile (s : ℝ) : ℝ := 2 / expNegInvGlue 1 * expNegInvGlue (s + 2)

/-- The function that is negative behind the cap. -/
def capFun (z : ℂ) : ℝ := (2 * z.im - 1) ^ 2 + capProfile z.re - 1

lemma contDiff_capProfile : ContDiff ℝ ∞ capProfile :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const))

lemma contDiff_capFun : ContDiff ℝ ∞ capFun :=
  ((((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const).pow 2).add
    (contDiff_capProfile.comp Complex.reCLM.contDiff)).sub contDiff_const

lemma capProfile_coeff_pos : 0 < 2 / expNegInvGlue 1 :=
  div_pos two_pos (expNegInvGlue.pos_of_pos one_pos)

lemma capProfile_nonneg (s : ℝ) : 0 ≤ capProfile s :=
  mul_nonneg capProfile_coeff_pos.le (expNegInvGlue.nonneg _)

lemma capProfile_of_le {s : ℝ} (hs : s ≤ -2) : capProfile s = 0 := by
  rw [capProfile, expNegInvGlue.zero_of_nonpos (show s + 2 ≤ 0 by linarith), mul_zero]

lemma capProfile_neg_one : capProfile (-1) = 2 := by
  rw [capProfile, show (-1 : ℝ) + 2 = 1 by norm_num,
    div_mul_cancel₀ _ (expNegInvGlue.pos_of_pos one_pos).ne']

lemma hasDerivAt_capProfile {s : ℝ} (hs : -2 < s) :
    HasDerivAt capProfile (2 / expNegInvGlue 1 * (exp (-(s + 2)⁻¹) / (s + 2) ^ 2)) s := by
  have hne : s + 2 ≠ 0 := by linarith
  have h := ((((hasDerivAt_id s).add_const 2).inv hne).neg.exp).const_mul (2 / expNegInvGlue 1)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id, one_div, neg_div, neg_neg, Pi.neg_apply, Pi.inv_apply]
    ring
  · filter_upwards [eventually_gt_nhds hs] with t ht
    simp [capProfile, expNegInvGlue, show ¬ t + 2 ≤ 0 by linarith]

lemma strictMonoOn_capProfile : StrictMonoOn capProfile (Ici (-2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    contDiff_capProfile.continuous.continuousOn fun s hs => ?_
  rw [interior_Ici] at hs
  rw [(hasDerivAt_capProfile hs).deriv]
  have : 0 < s + 2 := by linarith [mem_Ioi.1 hs]
  exact mul_pos capProfile_coeff_pos (by positivity)

lemma exists_capTip : ∃ s₀ ∈ Ioo (-2 : ℝ) (-1), capProfile s₀ = 1 :=
  intermediate_value_Ioo (by norm_num) contDiff_capProfile.continuous.continuousOn
    (by rw [capProfile_of_le le_rfl, capProfile_neg_one]; norm_num)

/-- The tip of the cap. -/
def capTip : ℝ := exists_capTip.choose

lemma capTip_mem : capTip ∈ Ioo (-2 : ℝ) (-1) := exists_capTip.choose_spec.1

lemma capProfile_capTip : capProfile capTip = 1 := exists_capTip.choose_spec.2

lemma capProfile_le_one_iff {s : ℝ} : capProfile s ≤ 1 ↔ s ≤ capTip := by
  rcases le_total s (-2) with hs | hs
  · simp [capProfile_of_le hs, hs.trans capTip_mem.1.le]
  · rw [← capProfile_capTip]
    exact strictMonoOn_capProfile.le_iff_le hs capTip_mem.1.le

lemma capProfile_mono : Monotone capProfile := fun a b hab => by
  rcases le_total a (-2) with ha | ha
  · rw [capProfile_of_le ha]
    exact capProfile_nonneg b
  · exact strictMonoOn_capProfile.monotoneOn ha (mem_Ici.2 (ha.trans hab)) hab

/-- Behind the cap one is in the strip and left of its tip. -/
lemma mem_of_capFun_nonpos {z : ℂ} (h : capFun z ≤ 0) :
    z.im ∈ Icc 0 1 ∧ z.re ≤ capTip := by
  unfold capFun at h
  have := capProfile_nonneg z.re
  refine ⟨⟨by nlinarith, by nlinarith⟩, capProfile_le_one_iff.1 ?_⟩
  nlinarith [sq_nonneg (2 * z.im - 1)]

lemma capFun_nonpos_of_le {z : ℂ} (hs : z.re ≤ -2) (hu : z.im ∈ Icc (0 : ℝ) 1) :
    capFun z ≤ 0 := by
  rw [capFun, capProfile_of_le hs]
  nlinarith [hu.1, hu.2]

lemma capFun_eq_zero_iff_of_le {z : ℂ} (hs : z.re ≤ -2) :
    capFun z = 0 ↔ z.im = 0 ∨ z.im = 1 := by
  rw [capFun, capProfile_of_le hs, add_zero, sub_eq_zero, sq_eq_one_iff]
  exact ⟨fun h => h.symm.imp (fun h => by linarith) fun h => by linarith,
    fun h => h.symm.imp (fun h => by linarith) fun h => by linarith⟩

/-- The cap is a regular zero set. -/
lemma fderiv_capFun_ne_zero {z : ℂ} (h : capFun z = 0) : fderiv ℝ capFun z ≠ 0 := by
  intro h0
  have hd := (contDiff_capFun.differentiable (by simp) z).hasFDerivAt
  rw [h0] at hd
  have hI : HasDerivAt (fun t : ℝ => capFun (z + t * Complex.I)) (4 * (2 * z.im - 1)) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul 2).sub_const 1).pow 2
    refine ((h1.add_const (capProfile z.re)).sub_const 1).congr_deriv (by simp; ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [capFun]
  have hu : 2 * z.im - 1 = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => z + t * Complex.I) Complex.I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add z
    have h3 := (show HasFDerivAt capFun (0 : ℂ →L[ℝ] ℝ) (z + (0 : ℝ) * Complex.I) by
      simpa using hd).comp_hasDerivAt (0 : ℝ) h2
    have := hI.unique h3
    simpa using this
  have hs : z.re = capTip := by
    have h1 : capProfile z.re = capProfile capTip := by
      rw [capProfile_capTip]
      rw [capFun, hu] at h
      linarith
    rcases le_total z.re (-2) with hle | hle
    · rw [capProfile_of_le hle, capProfile_capTip] at h1
      norm_num at h1
    · exact strictMonoOn_capProfile.injOn hle capTip_mem.1.le h1
  have hR : HasDerivAt (fun t : ℝ => capFun (z + t))
      (2 / expNegInvGlue 1 * (exp (-(z.re + 2)⁻¹) / (z.re + 2) ^ 2)) 0 := by
    have h1 : HasDerivAt capProfile
        (2 / expNegInvGlue 1 * (exp (-(z.re + 2)⁻¹) / (z.re + 2) ^ 2)) (z.re + 0) := by
      rw [add_zero]
      exact hasDerivAt_capProfile (hs ▸ capTip_mem.1)
    refine (((h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add z.re)).const_add
      ((2 * z.im - 1) ^ 2)).sub_const 1).congr_deriv (by simp) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
    simp [capFun]
  have h2 : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add z
  have h3 := (show HasFDerivAt capFun (0 : ℂ →L[ℝ] ℝ) (z + (0 : ℝ)) by
    simpa using hd).comp_hasDerivAt (0 : ℝ) h2
  have hpos : 0 < z.re + 2 := by linarith [capTip_mem.1, hs]
  exact (mul_pos capProfile_coeff_pos
    (show 0 < exp (-(z.re + 2)⁻¹) / (z.re + 2) ^ 2 by positivity)).ne' (hR.unique h3)

/-- The half width behind the cap at height `min s capTip`. -/
def capWidth (s : ℝ) : ℝ := √(1 - capProfile (min s capTip)) / 2

/-- The retraction of the strip onto the part behind the cap. -/
def capRetract (z : ℂ) : ℂ :=
  ⟨min z.re capTip, 1 / 2 + max (-capWidth z.re) (min (capWidth z.re) (z.im - 1 / 2))⟩

lemma continuous_capRetract : Continuous capRetract := by
  have hs : Continuous fun z : ℂ => min z.re capTip := Complex.continuous_re.min continuous_const
  have hw : Continuous fun z : ℂ => capWidth z.re :=
    ((continuous_const.sub (contDiff_capProfile.continuous.comp hs)).sqrt).div_const 2
  exact Complex.equivRealProdCLM.symm.continuous.comp (hs.prodMk
    (continuous_const.add (hw.neg.max (hw.min (Complex.continuous_im.sub continuous_const)))))

lemma sq_capWidth (s : ℝ) : (2 * capWidth s) ^ 2 = 1 - capProfile (min s capTip) := by
  rw [capWidth, mul_div_cancel₀ _ two_ne_zero, Real.sq_sqrt]
  linarith [capProfile_le_one_iff.2 (min_le_right s capTip)]

lemma capWidth_nonneg (s : ℝ) : 0 ≤ capWidth s := div_nonneg (sqrt_nonneg _) zero_le_two

lemma capWidth_le (s : ℝ) : capWidth s ≤ 1 / 2 := by
  nlinarith [sq_capWidth s, capWidth_nonneg s, capProfile_nonneg (min s capTip)]

lemma capFun_capRetract (z : ℂ) : capFun (capRetract z) ≤ 0 := by
  have h1 : |max (-capWidth z.re) (min (capWidth z.re) (z.im - 1 / 2))| ≤ capWidth z.re :=
    abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (capWidth_nonneg _)) (min_le_left _ _)⟩
  have h2 := sq_capWidth z.re
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h3
  simp only [capRetract, capFun]
  linarith [mul_pow 2 (capWidth z.re) 2]

lemma capFun_capRetract_eq_zero {z : ℂ} (hu : z.im = 0 ∨ z.im = 1) :
    capFun (capRetract z) = 0 := by
  have hw := capWidth_le z.re
  have hw0 := capWidth_nonneg z.re
  have h2 := sq_capWidth z.re
  simp only [capRetract, capFun]
  rcases hu with hu | hu <;> rw [hu]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    linarith [mul_pow 2 (capWidth z.re) 2]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    linarith [mul_pow 2 (capWidth z.re) 2]

lemma capRetract_eq_self {z : ℂ} (h : capFun z ≤ 0) : capRetract z = z := by
  have hs := (mem_of_capFun_nonpos h).2
  have h2 := sq_capWidth z.re
  rw [min_eq_left hs] at h2
  have h3 : |z.im - 1 / 2| ≤ capWidth z.re := by
    rw [← abs_of_nonneg (capWidth_nonneg z.re), ← sq_le_sq]
    rw [capFun] at h
    linarith [mul_pow 2 (capWidth z.re) 2]
  obtain ⟨ha, hb⟩ := abs_le.1 h3
  apply Complex.ext <;> simp only [capRetract, min_eq_left hs]
  rw [min_eq_right hb, max_eq_right ha]
  ring

lemma capRetract_of_capTip_le {z : ℂ} (hs : capTip ≤ z.re) :
    capRetract z = ⟨capTip, 1 / 2⟩ := by
  have h2 := sq_capWidth z.re
  rw [min_eq_right hs, capProfile_capTip] at h2
  have hw : capWidth z.re = 0 := by nlinarith
  apply Complex.ext <;> simp only [capRetract, min_eq_right hs, hw]
  simp

lemma capFun_tip : capFun ⟨capTip, 1 / 2⟩ = 0 := by
  simp [capFun, capProfile_capTip]

/-- Each point of the cap comes from an edge of the strip. -/
lemma exists_capRetract_eq {z : ℂ} (h : capFun z = 0) :
    ∃ w : ℂ, (w.im = 0 ∨ w.im = 1) ∧ w.re = z.re ∧ capRetract w = z := by
  have hs := (mem_of_capFun_nonpos h.le).2
  have h2 := sq_capWidth z.re
  rw [min_eq_left hs] at h2
  have hw := capWidth_le z.re
  have hw0 := capWidth_nonneg z.re
  rw [capFun] at h
  rcases le_total (1 / 2) z.im with hu | hu
  · refine ⟨⟨z.re, 1⟩, .inr rfl, rfl, ?_⟩
    have : z.im - 1 / 2 = capWidth z.re := by
      have h4 : (2 * (z.im - 1 / 2)) ^ 2 = (2 * capWidth z.re) ^ 2 := by linarith
      nlinarith [pow_left_inj₀ (by linarith : (0:ℝ) ≤ 2 * (z.im - 1 / 2))
        (by linarith : (0:ℝ) ≤ 2 * capWidth z.re) two_ne_zero |>.1 h4]
    apply Complex.ext <;> simp only [capRetract, min_eq_left hs]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    linarith
  · refine ⟨⟨z.re, 0⟩, .inl rfl, rfl, ?_⟩
    have : 1 / 2 - z.im = capWidth z.re := by
      have h4 : (2 * (1 / 2 - z.im)) ^ 2 = (2 * capWidth z.re) ^ 2 := by linarith
      nlinarith [pow_left_inj₀ (by linarith : (0:ℝ) ≤ 2 * (1 / 2 - z.im))
        (by linarith : (0:ℝ) ≤ 2 * capWidth z.re) two_ne_zero |>.1 h4]
    apply Complex.ext <;> simp only [capRetract, min_eq_left hs]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    linarith

end Canon
