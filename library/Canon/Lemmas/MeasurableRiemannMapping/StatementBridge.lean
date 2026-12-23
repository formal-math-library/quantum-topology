/-
Weak Wirtinger derivatives and distributional derivatives along the axes.
-/
import Canon.Analysis.Complex.BeltramiEquation
import Canon.Lemmas.MeasurableRiemannMapping.Weak

/-!
# The Beltrami equation in Wirtinger form

A distributional derivative along a vector is tested against real functions; by splitting into
real and imaginary parts it may be tested against complex ones.  So a solution of the Beltrami
equation is a locally integrable function with weak Wirtinger derivatives `p` and `μ p`.

## Main results

* `MeasurableRiemann.exists_hasWeakWirtinger_of_isBeltramiSolution`: one direction.
* `MeasurableRiemann.isBeltramiSolution_of_hasWeakWirtinger`: the other.
-/

open Complex MeasureTheory Set
open scoped ContDiff
open StableMappingClass.Moduli

namespace MeasurableRiemann

variable {f g p q μ : ℂ → ℂ} {v : ℂ}

/-- A function square integrable on compact sets is locally integrable. -/
theorem locallyIntegrable_of_memLp_two
    (h : ∀ K : Set ℂ, IsCompact K → MemLp p 2 (volume.restrict K)) : LocallyIntegrable p volume :=
  locallyIntegrable_iff.2 fun K hK =>
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    (h K hK).integrable one_le_two

/-- A locally integrable function times a continuous one of compact support is integrable. -/
theorem integrable_mul_test (hf : LocallyIntegrable f volume) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable fun z => f z * φ z := by
  simpa [smul_eq_mul, mul_comm] using hf.integrable_smul_left_of_hasCompactSupport hφ hc

/-- A distributional derivative integrates by parts against complex test functions. -/
theorem integral_mul_fderiv_of_hasDistribDeriv (h : HasDistribDeriv v f g) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, f z * fderiv ℝ φ z v = -∫ z, g z * φ z := by
  obtain ⟨hf, hg, hfg⟩ := h
  set a : ℂ → ℝ := fun z => (φ z).re
  set b : ℂ → ℝ := fun z => (φ z).im
  have ha : ContDiff ℝ ∞ a := reCLM.contDiff.comp hφ
  have hb : ContDiff ℝ ∞ b := imCLM.contDiff.comp hφ
  have hac : HasCompactSupport a := hc.comp_left Complex.zero_re
  have hbc : HasCompactSupport b := hc.comp_left Complex.zero_im
  have hd : ∀ z, fderiv ℝ φ z v = (fderiv ℝ a z v : ℂ) + I * (fderiv ℝ b z v : ℂ) := fun z => by
    have hdz := (hφ.differentiable (by simp) z).hasFDerivAt
    rw [show fderiv ℝ a z = reCLM.comp (fderiv ℝ φ z) from
        (reCLM.hasFDerivAt.comp z hdz).fderiv,
      show fderiv ℝ b z = imCLM.comp (fderiv ℝ φ z) from
        (imCLM.hasFDerivAt.comp z hdz).fderiv]
    conv_lhs => rw [← re_add_im (fderiv ℝ φ z v)]
    rw [mul_comm I]
    rfl
  have key : ∀ {c : ℂ → ℝ}, ContDiff ℝ ∞ c → HasCompactSupport c →
      (Integrable fun z => fderiv ℝ c z v • f z) ∧ Integrable fun z => c z • g z :=
    fun hc' hcc => ⟨hf.integrable_smul_left_of_hasCompactSupport
      ((hc'.continuous_fderiv (by simp)).clm_apply continuous_const) (hcc.fderiv_apply ℝ v),
      hg.integrable_smul_left_of_hasCompactSupport hc'.continuous hcc⟩
  have h1 : ∫ z, f z * fderiv ℝ φ z v =
      (∫ z, fderiv ℝ a z v • f z) + I * ∫ z, fderiv ℝ b z v • f z := by
    rw [← integral_const_mul, ← integral_add (key ha hac).1 ((key hb hbc).1.const_mul I)]
    congr 1 with z
    rw [hd, real_smul, real_smul]
    ring
  have h2 : ∫ z, g z * φ z = (∫ z, a z • g z) + I * ∫ z, b z • g z := by
    rw [← integral_const_mul, ← integral_add (key ha hac).2 ((key hb hbc).2.const_mul I)]
    congr 1 with z
    rw [real_smul, real_smul]
    linear_combination (-g z) * re_add_im (φ z)
  rw [h1, h2, hfg a ha hac, hfg b hb hbc]
  ring

/-- A solution of the Beltrami equation has weak Wirtinger derivatives `p` and `μ p`. -/
theorem exists_hasWeakWirtinger_of_isBeltramiSolution (h : IsBeltramiSolution μ f) :
    LocallyIntegrable f volume ∧ ∃ p : ℂ → ℂ, HasWeakWirtinger f p fun z => μ z * p z := by
  obtain ⟨fx, fy, hx, hy, hm, heq⟩ := h
  refine ⟨hx.1, fun z => (fx z - I * fy z) / 2, ?_⟩
  refine HasWeakWirtinger.congr (p := fun z => (fx z - I * fy z) / 2)
    (q := fun z => (fx z + I * fy z) / 2) ?_ (Filter.EventuallyEq.refl _ _) heq
  have hint : ∀ {φ : ℂ → ℂ} (v : ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable fun z => f z * fderiv ℝ φ z v := fun v hφ hc =>
    integrable_mul_test hx.1 ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v)
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun φ hφ hc => ?_, fun φ hφ hc => ?_⟩
  · simpa only [div_eq_inv_mul, Pi.sub_apply] using ((hm K hK).1.sub ((hm K hK).2.const_mul I)).const_mul 2⁻¹
  · simpa only [div_eq_inv_mul, Pi.add_apply] using ((hm K hK).1.add ((hm K hK).2.const_mul I)).const_mul 2⁻¹
  · calc ∫ z, f z * wirtinger φ z
        = ((∫ z, f z * fderiv ℝ φ z 1) - I * ∫ z, f z * fderiv ℝ φ z I) / 2 := by
          rw [← integral_const_mul, ← integral_sub (hint 1 hφ hc) ((hint I hφ hc).const_mul I),
            ← integral_div]
          congr 1 with z
          rw [wirtinger]
          ring
      _ = -(((∫ z, fx z * φ z) - I * ∫ z, fy z * φ z) / 2) := by
          rw [integral_mul_fderiv_of_hasDistribDeriv hx hφ hc,
            integral_mul_fderiv_of_hasDistribDeriv hy hφ hc]
          ring
      _ = -∫ z, (fx z - I * fy z) / 2 * φ z := by
          rw [← integral_const_mul, ← integral_sub (integrable_mul_test hx.2.1 hφ.continuous hc)
            ((integrable_mul_test hy.2.1 hφ.continuous hc).const_mul I), ← integral_div]
          congr 2 with z
          ring
  · calc ∫ z, f z * wirtingerBar φ z
        = ((∫ z, f z * fderiv ℝ φ z 1) + I * ∫ z, f z * fderiv ℝ φ z I) / 2 := by
          rw [← integral_const_mul, ← integral_add (hint 1 hφ hc) ((hint I hφ hc).const_mul I),
            ← integral_div]
          congr 1 with z
          rw [wirtingerBar]
          ring
      _ = -(((∫ z, fx z * φ z) + I * ∫ z, fy z * φ z) / 2) := by
          rw [integral_mul_fderiv_of_hasDistribDeriv hx hφ hc,
            integral_mul_fderiv_of_hasDistribDeriv hy hφ hc]
          ring
      _ = -∫ z, (fx z + I * fy z) / 2 * φ z := by
          rw [← integral_const_mul, ← integral_add (integrable_mul_test hx.2.1 hφ.continuous hc)
            ((integrable_mul_test hy.2.1 hφ.continuous hc).const_mul I), ← integral_div]
          congr 2 with z
          ring

/-- A locally integrable function with weak Wirtinger derivatives `p` and `q = μ p` almost
everywhere solves the Beltrami equation. -/
theorem isBeltramiSolution_of_hasWeakWirtinger (hf : LocallyIntegrable f volume)
    (h : HasWeakWirtinger f p q) (heq : ∀ᵐ z, q z = μ z * p z) : IsBeltramiSolution μ f := by
  have hp := locallyIntegrable_of_memLp_two h.memLp_left
  have hq := locallyIntegrable_of_memLp_two h.memLp_right
  refine ⟨fun z => p z + q z, fun z => I * (p z - q z), ⟨hf, hp.add hq, fun w hw hwc => ?_⟩,
    ⟨hf, (hp.sub hq).smul I, fun w hw hwc => ?_⟩, fun K hK => ⟨(h.memLp_left K hK).add
      (h.memLp_right K hK), ((h.memLp_left K hK).sub (h.memLp_right K hK)).const_mul I⟩, ?_⟩
  rotate_left 2
  · filter_upwards [heq] with z hz
    linear_combination hz + (1 / 2 + μ z / 2) * (p z - q z) * I_mul_I
  all_goals
    set φ : ℂ → ℂ := fun z => (w z : ℂ)
    have hφ : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp hw
    have hφc : HasCompactSupport φ := hwc.comp_left ofReal_zero
    have hd : ∀ z v, fderiv ℝ φ z v = (fderiv ℝ w z v : ℂ) := fun z v => by
      rw [show fderiv ℝ φ z = ofRealCLM.comp (fderiv ℝ w z) from
        (ofRealCLM.hasFDerivAt.comp z (hw.differentiable (by simp) z).hasFDerivAt).fderiv]
      rfl
    have hi1 : Integrable fun z => f z * wirtinger φ z :=
      integrable_mul_test hf (contDiff_wirtinger hφ).1.continuous
        (hasCompactSupport_wirtinger hφc).1
    have hi2 : Integrable fun z => f z * wirtingerBar φ z :=
      integrable_mul_test hf (contDiff_wirtinger hφ).2.continuous
        (hasCompactSupport_wirtinger hφc).2
    have hip := integrable_mul_test hp hφ.continuous hφc
    have hiq := integrable_mul_test hq hφ.continuous hφc
  · calc ∫ z, fderiv ℝ w z 1 • f z
        = (∫ z, f z * wirtinger φ z) + ∫ z, f z * wirtingerBar φ z := by
          rw [← integral_add hi1 hi2]
          congr 1 with z
          rw [real_smul, ← hd, wirtinger, wirtingerBar]
          ring
      _ = -((∫ z, p z * φ z) + ∫ z, q z * φ z) := by
          rw [h.integral_left φ hφ hφc, h.integral_right φ hφ hφc, neg_add]
      _ = -∫ z, w z • (p z + q z) := by
          rw [← integral_add hip hiq]
          congr 2 with z
          rw [real_smul]
          ring
  · calc ∫ z, fderiv ℝ w z I • f z
        = I * ((∫ z, f z * wirtinger φ z) - ∫ z, f z * wirtingerBar φ z) := by
          rw [← integral_sub hi1 hi2, ← integral_const_mul]
          congr 1 with z
          rw [real_smul, ← hd, wirtinger, wirtingerBar]
          linear_combination (f z * fderiv ℝ φ z I) * I_mul_I
      _ = -(I * ((∫ z, p z * φ z) - ∫ z, q z * φ z)) := by
          rw [h.integral_left φ hφ hφc, h.integral_right φ hφ hφc]
          ring
      _ = -∫ z, w z • (I * (p z - q z)) := by
          rw [← integral_sub hip hiq, ← integral_const_mul]
          congr 2 with z
          rw [real_smul]
          ring

end MeasurableRiemann
