import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A plane whose first line is a circle with one point left out

A smooth embedding of the plane that carries the half plane below the line at height one onto an
open disc and that line onto the circle round it, all but one chosen point.

## Main results

* `Canon.exists_rimPlane`
-/

noncomputable section

open Set Function Metric Complex
open scoped Manifold ContDiff

namespace Canon

/-- A plane which carries the half plane `im < 1` onto the open disc of radius `‖b‖` and the line
`im = 1` onto its circle without `b`. -/
theorem exists_rimPlane {b : ℂ} (hb : b ≠ 0) :
    ∃ K : ℂ → ℂ, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ K ∧ Injective K ∧
      (∀ z, ‖K z‖ ≤ ‖b‖ ↔ z.im ≤ 1) ∧ (∀ z, ‖K z‖ < ‖b‖ ↔ z.im < 1) ∧
      closedBall 0 ‖b‖ \ {b} ⊆ range K := by
  set Ψ : ℂ → ℂ := fun z => equivRealProdCLM.symm (z.re, 2 - Real.exp (1 - z.im)) with hΨ
  have hΨre : ∀ z, (Ψ z).re = z.re := fun z => by simp [hΨ]
  have hΨim : ∀ z, (Ψ z).im = 2 - Real.exp (1 - z.im) := fun z => by simp [hΨ]
  have hne : ∀ z, Ψ z - 2 * I ≠ 0 := fun z h => by
    have := congrArg Complex.im h
    simp [hΨim] at this
  set K : ℂ → ℂ := fun z => b * Ψ z / (Ψ z - 2 * I) with hK
  have hsq : ∀ z, ‖K z‖ ^ 2 * ‖Ψ z - 2 * I‖ ^ 2 = ‖b‖ ^ 2 * ‖Ψ z‖ ^ 2 := fun z => by
    rw [← mul_pow, ← mul_pow, ← norm_mul, hK, div_mul_cancel₀ _ (hne z), norm_mul]
  have hdiff : ∀ z, ‖Ψ z - 2 * I‖ ^ 2 - ‖Ψ z‖ ^ 2 = 4 * (1 - (Ψ z).im) := fun z => by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, I_re, I_im,
      re_ofNat, im_ofNat]
    ring
  have hexp : ∀ z : ℂ, ((Ψ z).im ≤ 1 ↔ z.im ≤ 1) ∧ ((Ψ z).im < 1 ↔ z.im < 1) := fun z => by
    rw [hΨim]
    constructor
    · rw [show 2 - Real.exp (1 - z.im) ≤ 1 ↔ 1 ≤ Real.exp (1 - z.im) by
        constructor <;> intro h <;> linarith, Real.one_le_exp_iff, sub_nonneg]
    · rw [show 2 - Real.exp (1 - z.im) < 1 ↔ 1 < Real.exp (1 - z.im) by
        constructor <;> intro h <;> linarith, Real.one_lt_exp_iff, sub_pos]
  have hbpos : 0 < ‖b‖ ^ 2 := by positivity
  have hden : ∀ z, 0 < ‖Ψ z - 2 * I‖ ^ 2 := fun z => by
    have := norm_pos_iff.2 (hne z)
    positivity
  have hle : ∀ z, ‖K z‖ ≤ ‖b‖ ↔ z.im ≤ 1 := fun z => by
    rw [← (hexp z).1, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← mul_le_mul_iff_of_pos_right (hden z), hsq, mul_le_mul_iff_of_pos_left hbpos]
    constructor <;> intro h <;> nlinarith [hdiff z]
  have hlt : ∀ z, ‖K z‖ < ‖b‖ ↔ z.im < 1 := fun z => by
    rw [← (hexp z).2, ← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← mul_lt_mul_iff_of_pos_right (hden z), hsq, mul_lt_mul_iff_of_pos_left hbpos]
    constructor <;> intro h <;> nlinarith [hdiff z]
  have hΨc : ContDiff ℝ ∞ Ψ := equivRealProdCLM.symm.contDiff.comp
    (reCLM.contDiff.prodMk (contDiff_const.sub (contDiff_const.sub imCLM.contDiff).exp))
  have hKc : ContDiff ℝ ∞ K := by
    simp only [hK, div_eq_mul_inv]
    exact (contDiff_const.mul hΨc).mul ((hΨc.sub contDiff_const).inv hne)
  have hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) K z) := fun z => by
    have hd : HasFDerivAt Ψ ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        (reCLM.prod (Real.exp (1 - z.im) • imCLM))) z := by
      have h1 : HasFDerivAt (fun w : ℂ => 2 - Real.exp (1 - w.im))
          (Real.exp (1 - z.im) • imCLM) z := by
        have h0 : HasFDerivAt (fun w : ℂ => 2 - Real.exp (1 - w.im)) _ z :=
          ((imCLM.hasFDerivAt (x := z)).const_sub 1).exp.const_sub 2
        simpa using h0
      exact equivRealProdCLM.symm.hasFDerivAt.comp z (reCLM.hasFDerivAt.prodMk h1)
    have hh : HasDerivAt (fun w : ℂ => b * w / (w - 2 * I))
        (-2 * I * b / (Ψ z - 2 * I) ^ 2) (Ψ z) := by
      refine (((hasDerivAt_id' (Ψ z)).const_mul b).div ((hasDerivAt_id' (Ψ z)).sub_const _)
        (hne z)).congr_deriv ?_
      ring
    rw [mfderiv_eq_fderiv, show K = (fun w : ℂ => b * w / (w - 2 * I)) ∘ Ψ from rfl,
      (hh.hasFDerivAt.restrictScalars ℝ |>.comp z hd).fderiv]
    have hd0 : -2 * I * b / (Ψ z - 2 * I) ^ 2 ≠ 0 :=
      div_ne_zero (by simp [hb]) (pow_ne_zero _ (hne z))
    have hinj : Injective ((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (-2 * I * b / (Ψ z - 2 * I) ^ 2))).comp
          ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
            (reCLM.prod (Real.exp (1 - z.im) • imCLM)))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_eq_zero, hd0, or_false] at hv
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.map_eq_zero_iff] at hv
      simp [Prod.ext_iff] at hv
      exact Complex.ext hv.1 hv.2
    exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ)
      (f := (_ : ℂ →L[ℝ] ℂ).toLinearMap)).1 hinj⟩
  refine ⟨K, isLocalDiffeomorph_of_bijective_mfderiv hKc.contMDiff hbij, fun z w h => ?_, hle,
    hlt, ?_⟩
  · have h' : Ψ z = Ψ w := by
      simp only [hK] at h
      rw [div_eq_div_iff (hne z) (hne w)] at h
      have : b * (2 * I) * (Ψ w - Ψ z) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h0 | h0
      · simp [hb] at h0
      · exact (sub_eq_zero.1 h0).symm
    refine Complex.ext (by simpa [hΨre] using congrArg Complex.re h') ?_
    simpa [hΨim] using congrArg Complex.im h'
  · rintro q ⟨hq, hqb⟩
    have hq1 : q - b ≠ 0 := sub_ne_zero.2 hqb
    set p := 2 * I * q / (q - b) with hp
    have hp1 : p.im ≤ 1 := by
      have h0 : ‖p‖ ≤ ‖p - 2 * I‖ := by
        have : p - 2 * I = 2 * I * b / (q - b) := by
          rw [hp]; field_simp; ring
        rw [this, hp, norm_div, norm_div, norm_mul (2 * I) q, norm_mul (2 * I) b]
        gcongr
        exact mem_closedBall_zero_iff.1 hq
      have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, I_re,
        I_im, re_ofNat, im_ofNat] at h1
      linarith
    refine ⟨⟨p.re, 1 - Real.log (2 - p.im)⟩, ?_⟩
    have hΨp : Ψ ⟨p.re, 1 - Real.log (2 - p.im)⟩ = p := Complex.ext (hΨre _) (by
      rw [hΨim, sub_sub_cancel, Real.exp_log (by linarith), sub_sub_cancel])
    simp only [hK, hΨp]
    have : p - 2 * I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [div_eq_iff this, hp]
    field_simp
    ring

end Canon
