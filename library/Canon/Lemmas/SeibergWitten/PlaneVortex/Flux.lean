/-
The flux of a connection through a disc with a nearly parallel section near the boundary.
-/
import Canon.Lemmas.ContinuousLog.Annulus
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The flux through a disc

A section that winds `m` times about an annulus, and is nearly parallel with nearly constant norm
there, forces the curvature of the connection to have the integral `2π m`, up to the errors.

## Main results

* `SeibergWitten.PlaneVortex.integral_curvature_mul`: the integral of the curvature against a
  cut-off function.
* `SeibergWitten.PlaneVortex.exists_abs_flux_sub_le`: **the flux.**
-/

open Complex Set Filter Metric MeasureTheory Topology ContinuousLog StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Laplacian

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The Wirtinger derivatives of the logarithm of the norm. -/
theorem wirtinger_log_norm {z : ℂ} (hz : z ≠ 0) :
    wirtinger (fun w => (Real.log ‖w‖ : ℂ)) z = (2 * z)⁻¹ ∧
      wirtingerBar (fun w => (Real.log ‖w‖ : ℂ)) z = (2 * conj z)⁻¹ := by
  have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log (by positivity)).const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun w : ℂ => Real.log ‖w‖) _ z :=
    h1.congr_of_eventuallyEq (.of_forall fun w => by
      beta_reduce
      rw [Real.log_pow]
      push_cast
      ring)
  have h3 := ofRealCLM.hasFDerivAt.comp z h2
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  have h5 : conj z ≠ 0 := (map_ne_zero _).2 hz
  refine (DFunLike.congr_fun h3.fderiv v).trans ?_
  have h6 : ((2 * (conj z * v).re : ℝ) : ℂ) = conj z * v + z * conj v := by
    rw [← add_conj, map_mul, conj_conj]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    Complex.inner, ofRealCLM_apply, smul_eq_mul]
  push_cast at h6 ⊢
  rw [← mul_conj' z]
  field_simp
  linear_combination h6

/-- The open annulus. -/
def annulus (r r' : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r'}

theorem isOpen_annulus (r r' : ℝ) : IsOpen (annulus r r') :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A real function and its Laplacian. -/
theorem wirtingerBar_wirtinger_ofReal {χ : ℂ → ℝ} {z : ℂ} (hχ : ContDiffAt ℝ 2 χ z) :
    wirtingerBar (wirtinger fun w => (χ w : ℂ)) z = (Δ χ z / 4 : ℝ) := by
  have h2 := laplacian_eq_wirtinger (f := fun w => (χ w : ℂ))
    (ofRealCLM.contDiff.contDiffAt.comp z hχ)
  have h3 : Δ (fun w => (χ w : ℂ)) z = (Δ χ z : ℝ) := hχ.laplacian_CLM_comp_left (l := ofRealCLM)
  rw [h3] at h2
  push_cast
  rw [h2]
  ring

/-- On an annulus a section with a winding number is a power times the exponential of a smooth
function. -/
theorem exists_contDiffOn_exp {α : ℂ → ℂ} {r r' : ℝ} (hr : 0 < r) {m : ℤ}
    (hα : ContDiffOn ℝ ∞ α (annulus r r'))
    (hlog : HasLogOn (fun z => α z * z ^ (-m)) (annulus r r')) :
    ∃ u : ℂ → ℂ, ContDiffOn ℝ ∞ u (annulus r r') ∧ ∀ z ∈ annulus r r', α z ≠ 0 ∧
      (u z).re = Real.log ‖α z‖ - m * Real.log ‖z‖ ∧ wirtingerBar α z = α z * wirtingerBar u z := by
  have hA := isOpen_annulus r r'
  obtain ⟨u, hu, hexp⟩ := hlog
  have hz0 (z : ℂ) (hz : z ∈ annulus r r') : z ≠ 0 := norm_pos_iff.1 (hr.trans hz.1)
  have hpow (z : ℂ) (hz : z ∈ annulus r r') : ContDiffAt ℝ ∞ (fun w : ℂ => w ^ (-m)) z :=
    (AnalyticAt.zpow (𝕜 := ℂ) analyticAt_id (hz0 z hz)).contDiffAt.restrict_scalars ℝ
  have hus : ContDiffOn ℝ ∞ u (annulus r r') := fun z hz =>
    (Lasagna.contDiffAt_of_exp_eq (hu.continuousAt (hA.mem_nhds hz))
      ((hα.contDiffAt (hA.mem_nhds hz)).mul (hpow z hz))
        (mem_of_superset (hA.mem_nhds hz) fun w hw => (hexp w hw).symm)).contDiffWithinAt
  refine ⟨u, hus, fun z hz => ?_⟩
  have h1 : α z ≠ 0 := fun h => exp_ne_zero (u z) (by simp [← hexp z hz, h])
  refine ⟨h1, ?_, ?_⟩
  · have h2 := congrArg (fun w => Real.log ‖w‖) (hexp z hz)
    simp only [norm_mul, norm_zpow, norm_exp, Real.log_exp] at h2
    rw [← h2, Real.log_mul (norm_ne_zero_iff.2 h1) (zpow_ne_zero _ (norm_ne_zero_iff.2 (hz0 z hz))),
      Real.log_zpow]
    push_cast
    ring
  · have h2 := (wirtinger_mul ((hα.contDiffAt (hA.mem_nhds hz)).differentiableAt (by simp))
      ((differentiableAt_zpow (m := -m).2 (.inl (hz0 z hz))).restrictScalars ℝ)).2
    rw [(wirtinger_of_differentiableAt (differentiableAt_zpow.2 (.inl (hz0 z hz)))).2, mul_zero,
      add_zero, (wirtinger_congr (mem_of_superset (hA.mem_nhds hz) hexp)).2,
      (wirtinger_exp ((hus.contDiffAt (hA.mem_nhds hz)).differentiableAt (by simp))).2,
      ← hexp z hz] at h2
    refine mul_right_cancel₀ (zpow_ne_zero (-m) (hz0 z hz)) (h2.symm.trans ?_)
    ring

/-- **The flux of a connection** with a section that winds `m` times about an annulus. -/
theorem integral_curvature_mul {q α : ℂ → ℂ} {r r' : ℝ} (hr : 0 < r) {m : ℤ}
    (hq : ContDiffOn ℝ ∞ q (ball 0 r')) (hα : ContDiffOn ℝ ∞ α (ball 0 r'))
    (hlog : HasLogOn (fun z => α z * z ^ (-m)) (annulus r r')) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport fun z => (χ z : ℂ)) (hs : tsupport (fun z => (χ z : ℂ)) ⊆ ball 0 r')
    (hs' : tsupport (wirtinger fun z => (χ z : ℂ)) ⊆ annulus r r') (h0 : χ 0 = 1) :
    ∫ z, 2 * (wirtinger q z).im * χ z = 2 * Real.pi * m - (∫ z, Real.log ‖α z‖ * Δ χ z) -
      2 * (∫ z, dbar q α z / α z * wirtinger (fun z => (χ z : ℂ)) z).re := by
  set X : ℂ → ℂ := fun z => (χ z : ℂ) with hX
  have hXs : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp hχ
  have hΔ (z : ℂ) : wirtingerBar (wirtinger X) z = (Δ χ z / 4 : ℝ) :=
    wirtingerBar_wirtinger_ofReal (contDiff_infty.1 hχ 2).contDiffAt
  have hXc : HasCompactSupport X := hc
  have hX' := contDiff_wirtinger hXs
  have hXc' := hasCompactSupport_wirtinger hXc
  have hA := isOpen_annulus r r'
  have hAb : annulus r r' ⊆ ball 0 r' := fun z hz => mem_ball_zero_iff.2 hz.2
  have hz0 (z : ℂ) (hz : z ∈ annulus r r') : z ≠ 0 := norm_pos_iff.1 (hr.trans hz.1)
  obtain ⟨u, hu, hαu⟩ := exists_contDiffOn_exp hr (hα.mono hAb) hlog
  set L : ℂ → ℂ := fun z => (Real.log ‖z‖ : ℂ) with hL
  have hLs : ContDiffOn ℝ ∞ L (annulus r r') := fun z hz =>
    (ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_norm ℝ (hz0 z hz)).log
      (norm_ne_zero_iff.2 (hz0 z hz)))).contDiffWithinAt
  -- the curvature
  have e1 : ∫ z, 2 * (wirtinger q z).im * χ z = -2 * (∫ z, q z * wirtinger X z).im := by
    have h1 := (contDiffOn_wirtinger isOpen_ball hq).1.continuousOn
    have h2 := integrable_mul_of_tsupport_subset isOpen_ball h1 hXs.continuous hXc hs
    rw [(integral_mul_wirtinger isOpen_ball hq hXs hXc hs).1, neg_im, neg_mul_neg, ← imCLM_apply,
      ← imCLM.integral_comp_comm h2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [hX, mul_assoc]
  have hsupp {f g : ℂ → ℂ} (h : ∀ z ∈ annulus r r', f z = g z) :
      ∫ z, f z * wirtinger X z = ∫ z, g z * wirtinger X z := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (wirtinger X)
    · simp only [h z (hs' hz)]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hint {f : ℂ → ℂ} (hf : ContinuousOn f (annulus r r')) :
      Integrable fun z => f z * wirtinger X z :=
    integrable_mul_of_tsupport_subset hA hf hX'.1.continuous hXc'.1 hs'
  have e2 : ∫ z, q z * wirtinger X z = -I * (2 * (∫ z, wirtingerBar u z * wirtinger X z) -
      ∫ z, dbar q α z / α z * wirtinger X z) := by
    have h1 := contDiffOn_wirtinger hA (hα.mono hAb)
    have h2 : ContinuousOn (fun z => dbar q α z / α z) (annulus r r') :=
      ((continuousOn_const.mul h1.2.continuousOn).sub ((continuousOn_const.mul
        (hq.continuousOn.mono hAb)).mul (hα.continuousOn.mono hAb))).div (hα.continuousOn.mono hAb)
          fun z hz => (hαu z hz).1
    rw [hsupp (g := fun z => -I * (2 * wirtingerBar u z - dbar q α z / α z)) fun z hz => ?_,
      ← integral_const_mul, ← integral_sub ((hint
        (contDiffOn_wirtinger hA hu).2.continuousOn).const_mul 2) (hint h2), ← integral_const_mul]
    · exact integral_congr_ae (.of_forall fun z => by ring)
    · obtain ⟨h3, -, h4⟩ := hαu z hz
      rw [dbar, h4]
      field_simp
      linear_combination q z * I_sq
  have e3 : ∫ z, wirtingerBar u z * wirtinger X z =
      -∫ z, u z * wirtingerBar (wirtinger X) z := by
    rw [(integral_mul_wirtinger hA hu hX'.1 hXc'.1 hs').2, neg_neg]
  have e4 : ∫ z, L z * wirtingerBar (wirtinger X) z = Real.pi / 2 := by
    rw [(integral_mul_wirtinger hA hLs hX'.1 hXc'.1 hs').2,
      hsupp (g := fun z => (2 * conj z)⁻¹) fun z hz => (wirtinger_log_norm (hz0 z hz)).2]
    have h1 := congrArg conj (integral_wirtingerBar_div (hXs.of_le (by simp)) hXc)
    rw [← integral_conj] at h1
    have h2 (z : ℂ) : (2 * conj z)⁻¹ * wirtinger X z = 2⁻¹ * conj (wirtingerBar X z / z) := by
      have h3 := (wirtinger_conj (hXs.differentiable (by simp) z)).1
      simp only [hX, conj_ofReal] at h3
      rw [hX, h3, map_div₀]
      ring
    simp only [h2]
    rw [integral_const_mul, h1]
    simp [hX, h0]
    ring
  have hXX : tsupport (wirtingerBar (wirtinger X)) ⊆ annulus r r' :=
    (tsupport_wirtinger_subset _).2.trans hs'
  have hint' {f : ℂ → ℂ} (hf : ContinuousOn f (annulus r r')) :
      Integrable fun z => f z * wirtingerBar (wirtinger X) z :=
    integrable_mul_of_tsupport_subset hA hf (contDiff_wirtinger hX'.1).2.continuous
      (hasCompactSupport_wirtinger hXc'.1).2 hXX
  have hlα : ContinuousOn (fun z => (Real.log ‖α z‖ : ℂ)) (annulus r r') :=
    continuous_ofReal.comp_continuousOn ((hα.continuousOn.mono hAb).norm.log
      fun z hz => norm_ne_zero_iff.2 (hαu z hz).1)
  have e5 : (∫ z, u z * wirtingerBar (wirtinger X) z).re =
      (∫ z, Real.log ‖α z‖ * Δ χ z) / 4 - m * (Real.pi / 2) := by
    have h1 : (∫ z, L z * wirtingerBar (wirtinger X) z).re = Real.pi / 2 := by
      rw [e4]
      norm_num [← ofReal_ofNat, ← ofReal_div]
    have h2 : ∫ z, Real.log ‖α z‖ * Δ χ z =
        4 * (∫ z, (Real.log ‖α z‖ : ℂ) * wirtingerBar (wirtinger X) z).re := by
      rw [← reCLM_apply, ← reCLM.integral_comp_comm (hint' hlα), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [hΔ, ← ofReal_mul, reCLM_apply, ofReal_re]
      ring
    rw [← h1, h2, mul_div_cancel_left₀ _ four_ne_zero]
    simp only [← reCLM_apply]
    rw [← reCLM.integral_comp_comm (hint' hlα), ← reCLM.integral_comp_comm (hint' hLs.continuousOn),
      ← reCLM.integral_comp_comm (hint' hu.continuousOn), ← integral_const_mul, ← integral_sub
        (reCLM.integrable_comp (hint' hlα))
        ((reCLM.integrable_comp (hint' hLs.continuousOn)).const_mul _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (wirtingerBar (wirtinger X))
    · simp only [hΔ, reCLM_apply, re_mul_ofReal, hL, ofReal_re, (hαu z (hXX hz)).2.1]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have e6 (V W : ℂ) : -2 * (-I * (2 * -V - W)).im = -4 * V.re - 2 * W.re := by
    simp
    ring
  rw [e1, e2, e3, e6, e5]
  ring

/-- The integral of a bounded function with support in a disc. -/
theorem norm_integral_le_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    {R C : ℝ} (hR : 0 ≤ R) (h0 : ∀ z, R < ‖z‖ → f z = 0) (hC : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ C) :
    ‖∫ z, f z‖ ≤ C * (Real.pi * R ^ 2) := by
  have h1 : ∫ z, f z = ∫ z in closedBall 0 R, f z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 z (not_le.1 fun h =>
      hz (mem_closedBall_zero_iff.2 h))).symm
  have h2 : volume.real (closedBall (0 : ℂ) R) = Real.pi * R ^ 2 := by
    rw [measureReal_def, Complex.volume_closedBall]
    simp [hR, mul_comm]
  rw [h1, ← h2]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    fun z hz => hC z (mem_closedBall_zero_iff.1 hz)

/-- **The flux** through a disc with a nearly parallel section near its boundary. -/
theorem exists_abs_flux_sub_le : ∃ C, 0 ≤ C ∧ ∀ (R : ℝ) (m : ℤ) (δ ε : ℝ) (q α : ℂ → ℂ), 0 < R →
    ContDiffOn ℝ ∞ q (ball 0 (2 * R)) → ContDiffOn ℝ ∞ α (ball 0 (2 * R)) →
    HasLogOn (fun z => α z * z ^ (-m)) (annulus R (2 * R)) →
    (∀ z ∈ annulus R (2 * R), |Real.log ‖α z‖| ≤ δ ∧ ‖dbar q α z / α z‖ ≤ ε) →
      |(∫ z, 2 * (wirtinger q z).im * discCutoff R z) - 2 * Real.pi * m| ≤ C * (δ + R * ε) := by
  obtain ⟨C, hC⟩ := exists_norm_wirtinger_discCutoff_le
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 one_pos 0).1
  refine ⟨16 * Real.pi * C, by positivity, fun R m δ ε q α hR hq hα hlog h => ?_⟩
  have hs := tsupport_wirtinger_discCutoff_subset hR
  have hs' : tsupport (wirtinger fun z => (discCutoff R z : ℂ)) ⊆ annulus R (2 * R) := fun z hz =>
    ⟨by linarith [(hs hz).1], by linarith [(hs hz).2]⟩
  set X : ℂ → ℂ := fun z => (discCutoff R z : ℂ)
  have hΔ (z : ℂ) : wirtingerBar (wirtinger X) z = (Δ (discCutoff R) z / 4 : ℝ) :=
    wirtingerBar_wirtinger_ofReal (contDiff_infty.1 (contDiff_discCutoff R) 2).contDiffAt
  have hX0 (z : ℂ) (hz : z ∉ annulus R (2 * R)) : wirtinger X z = 0 ∧ Δ (discCutoff R) z = 0 := by
    refine ⟨image_eq_zero_of_notMem_tsupport fun h => hz (hs' h), ?_⟩
    have h1 := image_eq_zero_of_notMem_tsupport fun h =>
      hz (hs' ((tsupport_wirtinger_subset (wirtinger X)).2 h))
    rw [hΔ] at h1
    exact_mod_cast (div_eq_zero_iff.1 (ofReal_eq_zero.1 h1)).resolve_right four_ne_zero
  have hX1 (z : ℂ) : |Δ (discCutoff R) z| ≤ 4 * (C / R ^ 2) := by
    have h1 := (hC R hR z).2
    rw [hΔ, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_four' ℝ),
      div_le_iff₀ (zero_lt_four' ℝ)] at h1
    linarith
  obtain ⟨hδ, hε⟩ : 0 ≤ δ ∧ 0 ≤ ε := by
    have h1 : ((3 / 2 * R : ℝ) : ℂ) ∈ annulus R (2 * R) := by
      constructor <;> rw [norm_real, Real.norm_of_nonneg (by positivity)] <;> linarith
    exact ⟨(abs_nonneg _).trans (h _ h1).1, (norm_nonneg _).trans (h _ h1).2⟩
  rw [integral_curvature_mul hR hq hα hlog (contDiff_discCutoff R)
    (hasCompactSupport_discCutoff hR) ((tsupport_discCutoff_subset hR).trans
    (closedBall_subset_ball (by linarith))) hs' (discCutoff_eq_one hR (by simp; positivity))]
  have h1 : ‖∫ z, Real.log ‖α z‖ * Δ (discCutoff R) z‖ ≤
      δ * (4 * (C / R ^ 2)) * (Real.pi * (2 * R) ^ 2) := by
    refine norm_integral_le_of_forall (by positivity) (fun z hz => ?_) fun z hz => ?_
    · rw [(hX0 z fun h => hz.not_gt h.2).2, mul_zero]
    · by_cases hz' : z ∈ annulus R (2 * R)
      · rw [norm_mul]
        exact mul_le_mul (h z hz').1 (hX1 z) (norm_nonneg _) hδ
      · rw [(hX0 z hz').2, mul_zero, norm_zero]
        positivity
  have h2 : ‖∫ z, dbar q α z / α z * wirtinger X z‖ ≤ ε * (C / R) * (Real.pi * (2 * R) ^ 2) := by
    refine norm_integral_le_of_forall (by positivity) (fun z hz => ?_) fun z hz => ?_
    · rw [(hX0 z fun h => hz.not_gt h.2).1, mul_zero]
    · by_cases hz' : z ∈ annulus R (2 * R)
      · rw [norm_mul]
        exact mul_le_mul (h z hz').2 (hC R hR z).1 (norm_nonneg _) hε
      · rw [(hX0 z hz').1, mul_zero, norm_zero]
        positivity
  have h3 := (abs_re_le_norm _).trans h2
  have h4 : δ * (4 * (C / R ^ 2)) * (Real.pi * (2 * R) ^ 2) = 16 * Real.pi * C * δ := by
    field_simp
    ring
  have h5 : ε * (C / R) * (Real.pi * (2 * R) ^ 2) = 4 * Real.pi * C * (R * ε) := by
    field_simp
    ring
  rw [h4, Real.norm_eq_abs] at h1
  rw [h5] at h3
  have h6 : 0 ≤ Real.pi * C * (R * ε) := by positivity
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

end SeibergWitten.PlaneVortex
