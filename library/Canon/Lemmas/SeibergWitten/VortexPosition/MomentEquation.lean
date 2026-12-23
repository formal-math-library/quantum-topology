/-
The linearised equation of holomorphic curves for the first moment of the zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisSlope

/-!
# The equation of the first moment

The zeros of a vortex section near a holomorphic curve are within a small distance `δ` of it. We
show that their first moment in the fibres obeys the linearised equation of holomorphic curves up to
`o(δ)`, weakly. The derivative of the moment is the mixed part of the curvature, and the part of
type `(0, 2)` of the curvature is small.

## Main results

* `SeibergWitten.VortexPosition.exists_norm_integral_zeroMoment_le`.
-/

open Complex EmbeddedContact MeasureTheory Metric Set Topology
open StableMappingClass.Moduli (wirtingerBar)
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.VortexPosition

variable {k : ℂ → ℝ}

/-- The derivative of the cut-off function along the axis. -/
theorem fderiv_axisCutoff_fst (hk : ContDiff ℝ ∞ k) (s : ℝ) (p : ℂ × ℂ) (v : ℂ) :
    fderiv ℝ (axisCutoff k s) p (v, 0) = axisCutoff (fun ζ => fderiv ℝ k ζ v) s p := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => k p.1) ((fderiv ℝ k p.1).comp (.fst ℝ ℂ ℂ)) p :=
    (hk.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => fibreBump (s⁻¹ • p.2))
      ((fderiv ℝ fibreBump (s⁻¹ • p.2)).comp (s⁻¹ • .snd ℝ ℂ ℂ)) p :=
    (fibreBump.contDiff.differentiable (n := ∞) (by simp) _).hasFDerivAt.comp p
      (hasFDerivAt_snd.const_smul s⁻¹)
  rw [show fderiv ℝ (axisCutoff k s) p = _ from (h1.mul h2).fderiv]
  simp [axisCutoff, mul_comm]

/-- Near the axis the cut-off function does not depend on the second variable. -/
theorem fderiv_axisCutoff_snd {s : ℝ} (hs : 0 < s) {p : ℂ × ℂ} (hp : ‖p.2‖ < s / 2) (b : ℂ)
    (hk : ContDiff ℝ ∞ k) : fderiv ℝ (axisCutoff k s) p (0, b) = 0 := by
  have h1 : axisCutoff k s =ᶠ[𝓝 p] fun p => k p.1 := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact axisCutoff_eq hs hq.le
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => k p.1) ((fderiv ℝ k p.1).comp (.fst ℝ ℂ ℂ)) p :=
    (hk.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  rw [h1.fderiv_eq, h2.fderiv]
  simp

/-- The derivative of the cut-off function across the axis against the curvature. -/
theorem exists_abs_integral_border_le (K : ℝ) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hk1 : tsupport k ⊆ ball 0 1) : ∃ C, 0 ≤ C ∧ ∀ {J r σ w A}, IsThinSheet J K r σ w A →
      ∀ (ℓ : ℂ →L[ℝ] ℝ) (b : ℂ) (x y : ℂ × ℂ), |∫ p, fderiv ℝ (axisCutoff k (σ ^ 3)) p (0, b) *
        ℓ p.2 * connectionCurvature A p x y| ≤ C * ‖ℓ‖ * ‖b‖ * ‖x‖ * ‖y‖ * σ ^ 6 := by
  obtain ⟨C, hC, hdecay⟩ := exists_abs_one_sub_le K
  obtain ⟨M, hM, hbound⟩ := exists_norm_iteratedFDeriv_axisCutoff_le hk hc
  refine ⟨10 * M * C, by positivity, fun {J r σ w A} h ℓ b x y => ?_⟩
  have hσ := h.pos
  have hσ1 : σ ≤ 1 := by linarith [h.lt_one]
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have h1 (p) (hp : p ∉ tsupport (axisCutoff k (σ ^ 3))) :
      fderiv ℝ (axisCutoff k (σ ^ 3)) p (0, b) * ℓ p.2 * connectionCurvature A p x y = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hp, zero_apply, zero_mul, zero_mul]
  refine (integral_le_of_axis hs (M := M * C * ‖ℓ‖ * ‖b‖ * ‖x‖ * ‖y‖) (fun p => ?_)
    fun p hp => h1 p fun hp' => ?_).trans_eq (by ring)
  · by_cases hp : p ∈ tsupport (axisCutoff k (σ ^ 3))
    swap
    · rw [h1 p hp, abs_zero]
      positivity
    rcases lt_or_ge ‖p.2‖ (σ ^ 3 / 2) with h2 | h2
    · rw [fderiv_axisCutoff_snd hs h2 b hk, zero_mul, zero_mul, abs_zero]
      positivity
    obtain ⟨h3, h4⟩ := tsupport_axisCutoff_subset hs hp
    rw [mem_closedBall_zero_iff] at h4
    have h5 := (hdecay h p (by linarith [mem_ball_zero_iff.1 (hk1 h3)]) (by linarith) h2).2 x y
    have h6 := (hbound hs hs1 p 1 one_le_two).1
    rw [norm_iteratedFDeriv_one, pow_one] at h6
    have h7 := (fderiv ℝ (axisCutoff k (σ ^ 3)) p).le_of_opNorm_le h6 (0, b)
    have h8 := ℓ.le_opNorm p.2
    rw [Real.norm_eq_abs] at h7 h8
    have h9 : ‖((0, b) : ℂ × ℂ)‖ = ‖b‖ := by simp
    rw [h9] at h7
    rw [abs_mul, abs_mul]
    calc _ ≤ M / σ ^ 3 * ‖b‖ * (‖ℓ‖ * σ ^ 3) * (C * ‖x‖ * ‖y‖) := by
          gcongr
          exact h8.trans (by gcongr)
      _ = _ := by
        field_simp
  · obtain ⟨h4, h5⟩ := tsupport_axisCutoff_subset hs hp'
    exact hp.elim (fun h6 => h6 (ball_subset_closedBall (hk1 h4)))
      fun h6 => h6.not_ge (mem_closedBall_zero_iff.1 h5)

/-- **The derivative of the first moment** is the mixed part of the curvature. -/
theorem exists_abs_integral_fderiv_mul_zeroMoment_le (K : ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) (v : ℂ) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {J r σ w A}, IsThinSheet J K r σ w A →
      IsStripForm ((ball 0 2).indicator (windingForm w A)) 2 (σ ^ 4) →
        |2 * π * (∫ ζ, fderiv ℝ k ζ v * ℓ (zeroMoment w A ζ)) +
          (ℓ 1 * (∫ p, axisCutoff k (σ ^ 3) p * connectionCurvature A p (v, 0) (0, I)) -
            ℓ I * ∫ p, axisCutoff k (σ ^ 3) p * connectionCurvature A p (v, 0) (0, 1))| ≤
              C * σ ^ 6 := by
  have hv : ContDiff ℝ ∞ fun ζ => fderiv ℝ k ζ v :=
    (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hvc : HasCompactSupport fun ζ => fderiv ℝ k ζ v := hc.fderiv_apply ℝ v
  have hvs : tsupport (fun ζ => fderiv ℝ k ζ v) ⊆ ball 0 1 :=
    (tsupport_fderiv_apply_subset ℝ v).trans hk1
  obtain ⟨C₁, hC₁, hweak⟩ := exists_abs_integral_axisCutoff_mul_le K hv hvc hvs
  obtain ⟨C₂, hC₂, hborder⟩ := exists_abs_integral_border_le K hk hc hk1
  refine ⟨C₁ * ‖ℓ‖ + 2 * (C₂ * ‖ℓ‖ * ‖v‖), by positivity, fun {J r σ w A} h hT => ?_⟩
  have hσ := h.pos
  have hσ1 : σ ≤ 1 := by linarith [h.lt_one]
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hσ4 : σ ^ 4 < σ ^ 3 / 4 := by nlinarith [pow_pos hσ 3, h.lt_one]
  have hsup := tsupport_axisCutoff_subset_ball hk1 hs hs1
  have hvsup := tsupport_axisCutoff_subset_ball hvs hs hs1
  have hw := h.isNearAxis.isVortexSection.contDiffOn
  have hA := h.isNearAxis.isVortexSection.contDiffOn_form
  have hℓ : ContDiff ℝ ∞ fun p : ℂ × ℂ => ℓ p.2 := ℓ.contDiff.comp contDiff_snd
  have hℓd (p : ℂ × ℂ) : HasFDerivAt (fun p : ℂ × ℂ => ℓ p.2) (ℓ.comp (.snd ℝ ℂ ℂ)) p :=
    ℓ.hasFDerivAt.comp p hasFDerivAt_snd
  have hℓn : ‖ℓ.comp (.snd ℝ ℂ ℂ)‖ ≤ ‖ℓ‖ :=
    (ℓ.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ))
  -- the moment and the curvature
  have h1 := hweak h (c := fun p => ℓ p.2) (B := ‖ℓ‖) hℓ.contDiffOn (fun p _ => ⟨ℓ.le_opNorm _, by
    rwa [(hℓd p).fderiv], by
    rw [← norm_fderiv_fderiv, show fderiv ℝ (fun p : ℂ × ℂ => ℓ p.2) = fun _ =>
      ℓ.comp (.snd ℝ ℂ ℂ) from funext fun p => (hℓd p).fderiv, fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.opNorm_zero]
    exact norm_nonneg ℓ⟩) (0, 1) (0, I)
  rw [show ‖((0, 1) : ℂ × ℂ)‖ = 1 by simp, show ‖((0, I) : ℂ × ℂ)‖ = 1 by simp, mul_one,
    mul_one] at h1
  -- the moment as an integral
  have h2 : ∫ ζ, fderiv ℝ k ζ v * ℓ (zeroMoment w A ζ) =
      ∫ p, axisCutoff (fun ζ => fderiv ℝ k ζ v) (σ ^ 3) p * ℓ p.2 *
        windingForm w A p ![(0, 1), (0, I)] := by
    have hvs2 := hvs.trans (ball_subset_ball (one_le_two (α := ℝ)))
    have h3 := hT.integral_clm_mul_eq (L := fun ζ => fderiv ℝ k ζ v • ℓ)
      (hv.continuous.smul continuous_const) hvc.isCompact hvs2 fun ζ hζ => by
        rw [image_eq_zero_of_notMem_tsupport hζ, zero_smul]
    refine .trans (integral_congr_ae (.of_forall fun ζ => ?_)) (h3.symm.trans
      (integral_congr_ae (.of_forall fun p => ?_)))
    · beta_reduce
      by_cases hζ : ζ ∈ tsupport fun ζ => fderiv ℝ k ζ v
      · rw [zeroMoment_eq (by linarith) hT (hvs2 hζ), smul_apply, smul_eq_mul]
      · have h4 := image_eq_zero_of_notMem_tsupport hζ
        rw [h4, zero_mul, zero_smul, zero_apply]
    · beta_reduce
      rw [smul_apply, smul_eq_mul]
      by_cases hp : p ∈ ball 0 2
      swap
      · rw [indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport fun h => hp (hvsup h)]
        simp
      rcases lt_or_ge (σ ^ 4) ‖p.2‖ with h4 | h4
      · have h5 := hT.eq_zero h4
        rw [indicator_of_mem hp] at h5 ⊢
        simp [h5]
      · rw [axisCutoff_eq hs (by linarith), indicator_of_mem hp]
  -- the curvature is closed
  have hg := contDiff_axisCutoff hk (s := σ ^ 3)
  have hgc := hasCompactSupport_axisCutoff hs hc
  have hH (p x : ℂ × ℂ) : fderiv ℝ (fun p => axisCutoff k (σ ^ 3) p * ℓ p.2) p x =
      axisCutoff k (σ ^ 3) p * ℓ x.2 + fderiv ℝ (axisCutoff k (σ ^ 3)) p x * ℓ p.2 := by
    rw [show fderiv ℝ (fun p => axisCutoff k (σ ^ 3) p * ℓ p.2) p = _ from
      ((hg.differentiable (by simp) p).hasFDerivAt.mul (hℓd p)).fderiv]
    simp [mul_comm]
  have h3 := integral_fderiv_mul_connectionCurvature isOpen_ball hA (hg.mul hℓ) hgc.mul_right
    ((tsupport_mul_subset_left (f := axisCutoff k (σ ^ 3))).trans hsup) (v, 0) (0, 1) (0, I)
  simp only [hH, fderiv_axisCutoff_fst hk, map_zero, mul_zero, zero_add] at h3
  have hi {F G : ℂ × ℂ → ℝ} (hF : Continuous F) (hFs : tsupport F ⊆ tsupport (axisCutoff k (σ ^ 3)))
      (hG : ContinuousOn G (ball 0 2)) : Integrable fun p => F p * G p :=
    integrable_mul_of_tsupport_subset hF (hgc.of_isClosed_subset isClosed_closure hFs)
      (hFs.trans hsup) hG
  have h4 (b c : ℂ) : ∫ p, (axisCutoff k (σ ^ 3) p * ℓ b +
      fderiv ℝ (axisCutoff k (σ ^ 3)) p (0, b) * ℓ p.2) * connectionCurvature A p (v, 0) (0, c) =
      ℓ b * (∫ p, axisCutoff k (σ ^ 3) p * connectionCurvature A p (v, 0) (0, c)) +
        ∫ p, fderiv ℝ (axisCutoff k (σ ^ 3)) p (0, b) * ℓ p.2 *
          connectionCurvature A p (v, 0) (0, c) := by
    have h5 := (contDiffOn_connectionCurvature isOpen_ball hA (v, 0) (0, c)).continuousOn
    rw [← integral_const_mul, ← integral_add ((hi hg.continuous subset_rfl h5).const_mul _)
      (hi (F := fun p => fderiv ℝ (axisCutoff k (σ ^ 3)) p (0, b) * ℓ p.2)
        (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul hℓ.continuous)
        (tsupport_mul_subset_left.trans (tsupport_fderiv_apply_subset ℝ _)) h5)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    ring
  rw [h4, h4] at h3
  have h5 : ∫ p, axisCutoff (fun ζ => fderiv ℝ k ζ v) (σ ^ 3) p * ℓ p.2 *
      (2 * π * windingForm w A p ![(0, 1), (0, I)] + connectionCurvature A p (0, 1) (0, I)) =
      2 * π * (∫ p, axisCutoff (fun ζ => fderiv ℝ k ζ v) (σ ^ 3) p * ℓ p.2 *
        windingForm w A p ![(0, 1), (0, I)]) +
        ∫ p, axisCutoff (fun ζ => fderiv ℝ k ζ v) (σ ^ 3) p * ℓ p.2 *
          connectionCurvature A p (0, 1) (0, I) := by
    have h6 {G : ℂ × ℂ → ℝ} (hG : ContinuousOn G (ball 0 2)) : Integrable fun p =>
        axisCutoff (fun ζ => fderiv ℝ k ζ v) (σ ^ 3) p * ℓ p.2 * G p :=
      integrable_mul_of_tsupport_subset ((contDiff_axisCutoff hv).mul hℓ).continuous
        (hasCompactSupport_axisCutoff hs hvc).mul_right (tsupport_mul_subset_left.trans hvsup) hG
    rw [← integral_const_mul, ← integral_add ((h6 (continuousOn_windingForm isOpen_ball hw hA _
      _)).const_mul _) (h6 (contDiffOn_connectionCurvature isOpen_ball hA _ _).continuousOn)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    ring
  rw [h5, ← h2, h3] at h1
  have h6 := hborder h ℓ 1 (v, 0) (0, I)
  have h7 := hborder h ℓ I (v, 0) (0, 1)
  rw [show ‖((v, 0) : ℂ × ℂ)‖ = ‖v‖ by simp, show ‖((0, 1) : ℂ × ℂ)‖ = 1 by simp] at h7
  rw [show ‖((v, 0) : ℂ × ℂ)‖ = ‖v‖ by simp, show ‖((0, I) : ℂ × ℂ)‖ = 1 by simp] at h6
  simp only [norm_one, norm_I, mul_one] at h6 h7
  rw [abs_le] at *
  constructor <;> linarith

/-- The integrands in the linearised equation for real test functions. -/
def momentIntegrand (k : ℂ → ℝ) (N : ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (fderiv ℝ k ζ 1 + I * fderiv ℝ k ζ I) * f ζ + I * k ζ * N ζ (f ζ)

/-- **The linearised equation** against a real function. -/
theorem exists_norm_integral_momentIntegrand_le (K : ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) : ∃ C, 0 < C ∧ ∀ {J r σ w A},
      IsThinSheet J K r σ w A → C * σ ≤ 1 →
        Integrable (momentIntegrand k (axisSlope J) (zeroMoment w A)) ∧
        ‖∫ ζ, momentIntegrand k (axisSlope J) (zeroMoment w A) ζ‖ ≤ C * σ ^ 6 := by
  obtain ⟨C₀, hC₀, hslope⟩ := exists_slope K
  obtain ⟨C₁, hC₁, h11⟩ := exists_abs_integral_fderiv_mul_zeroMoment_le K hk hc hk1 1 reCLM
  obtain ⟨C₂, hC₂, h12⟩ := exists_abs_integral_fderiv_mul_zeroMoment_le K hk hc hk1 1 imCLM
  obtain ⟨C₃, hC₃, h13⟩ := exists_abs_integral_fderiv_mul_zeroMoment_le K hk hc hk1 I reCLM
  obtain ⟨C₄, hC₄, h14⟩ := exists_abs_integral_fderiv_mul_zeroMoment_le K hk hc hk1 I imCLM
  obtain ⟨C₅, hC₅, h15⟩ := exists_abs_integral_connectionCurvature_le K hk hc hk1
  refine ⟨C₀ + C₁ + C₂ + C₃ + C₄ + 2 * C₅, by positivity, fun {J r σ w A} h hCσ => ?_⟩
  have hσ := h.pos
  have hσ1 : 4 * σ < 1 := h.lt_one
  obtain ⟨hT, -⟩ := hslope h (by nlinarith)
  replace h11 := h11 h hT
  replace h12 := h12 h hT
  replace h13 := h13 h hT
  replace h14 := h14 h hT
  have h16 := h15 h (by nlinarith) 1 (by simp)
  have h17 := h15 h (by nlinarith) I (by simp)
  have hk2 : tsupport k ⊆ ball 0 2 := hk1.trans (ball_subset_ball one_le_two)
  have hf : ContinuousOn (zeroMoment w A) (ball 0 2) := hT.contDiffOn_fibreMoment.continuousOn.congr
    fun ζ hζ => zeroMoment_eq (pow_lt_one₀ hσ.le (by linarith) (by norm_num)) hT hζ
  have hN := h.isAlongAxis.continuousOn_axisSlope.clm_apply hf
  have hi1 (v : ℂ) (ℓ : ℂ →L[ℝ] ℝ) : Integrable fun ζ => fderiv ℝ k ζ v * ℓ (zeroMoment w A ζ) :=
    integrable_mul_of_tsupport_subset ((hk.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hk2)
      (ℓ.continuous.comp_continuousOn hf)
  have hi2 (c : ℂ) : Integrable fun ζ =>
      k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * c)).im :=
    integrable_mul_of_tsupport_subset hk.continuous hc hk2 (continuous_im.comp_continuousOn
      ((continuous_conj.comp_continuousOn hN).mul continuousOn_const))
  have hre (ζ : ℂ) : (momentIntegrand k (axisSlope J) (zeroMoment w A) ζ).re =
      fderiv ℝ k ζ 1 * reCLM (zeroMoment w A ζ) - fderiv ℝ k ζ I * imCLM (zeroMoment w A ζ) -
        k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * I)).im := by
    simp [momentIntegrand]
    ring
  have him (ζ : ℂ) : (momentIntegrand k (axisSlope J) (zeroMoment w A) ζ).im =
      fderiv ℝ k ζ 1 * imCLM (zeroMoment w A ζ) + fderiv ℝ k ζ I * reCLM (zeroMoment w A ζ) +
        k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * 1)).im := by
    simp [momentIntegrand]
  have hi3 := ((hi1 1 reCLM).sub (hi1 I imCLM)).sub (hi2 I)
  have hi4 := ((hi1 1 imCLM).add (hi1 I reCLM)).add (hi2 1)
  have hi : Integrable (momentIntegrand k (axisSlope J) (zeroMoment w A)) :=
    (hi3.ofReal.add (hi4.ofReal.mul_const I)).congr (.of_forall fun ζ => by
      refine .trans ?_ (re_add_im _)
      rw [hre, him]
      rfl)
  refine ⟨hi, (norm_le_abs_re_add_abs_im _).trans ?_⟩
  have h18 : (∫ ζ, momentIntegrand k (axisSlope J) (zeroMoment w A) ζ).re =
      (∫ ζ, fderiv ℝ k ζ 1 * reCLM (zeroMoment w A ζ)) -
        (∫ ζ, fderiv ℝ k ζ I * imCLM (zeroMoment w A ζ)) -
          ∫ ζ, k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * I)).im := by
    rw [← integral_sub (hi1 1 reCLM) (hi1 I imCLM)]
    refine (reCLM.integral_comp_comm hi).symm.trans ((integral_congr_ae (.of_forall hre)).trans
      (integral_sub ((hi1 1 reCLM).sub (hi1 I imCLM)) (hi2 I)))
  have h19 : (∫ ζ, momentIntegrand k (axisSlope J) (zeroMoment w A) ζ).im =
      (∫ ζ, fderiv ℝ k ζ 1 * imCLM (zeroMoment w A ζ)) +
        (∫ ζ, fderiv ℝ k ζ I * reCLM (zeroMoment w A ζ)) +
          ∫ ζ, k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * 1)).im := by
    rw [← integral_add (hi1 1 imCLM) (hi1 I reCLM)]
    refine (imCLM.integral_comp_comm hi).symm.trans ((integral_congr_ae (.of_forall him)).trans
      (integral_add ((hi1 1 imCLM).add (hi1 I reCLM)) (hi2 1)))
  -- the mixed parts of the curvature
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le (by linarith)
  have hiΩ (x y : ℂ × ℂ) : Integrable fun p =>
      axisCutoff k (σ ^ 3) p * connectionCurvature A p x y :=
    integrable_mul_of_tsupport_subset (contDiff_axisCutoff hk).continuous
      (hasCompactSupport_axisCutoff hs hc) (tsupport_axisCutoff_subset_ball hk1 hs hs1)
      (contDiffOn_connectionCurvature isOpen_ball h.isNearAxis.isVortexSection.contDiffOn_form x
        y).continuousOn
  have h20 : ∫ p, axisCutoff k (σ ^ 3) p * (connectionCurvature A p (I • (1, 0)) (I • (0, 1)) -
      connectionCurvature A p (1, 0) (0, 1)) =
      (∫ p, axisCutoff k (σ ^ 3) p * connectionCurvature A p (I, 0) (0, I)) -
        ∫ p, axisCutoff k (σ ^ 3) p * connectionCurvature A p (1, 0) (0, 1) := by
    rw [← integral_sub (hiΩ _ _) (hiΩ _ _)]
    simp [mul_sub]
  have h21 : ∫ p, axisCutoff k (σ ^ 3) p * (connectionCurvature A p (I • (1, 0)) (I • (0, I)) -
      connectionCurvature A p (1, 0) (0, I)) =
      -((∫ p, axisCutoff k (σ ^ 3) p * connectionCurvature A p (I, 0) (0, 1)) +
        ∫ p, axisCutoff k (σ ^ 3) p * connectionCurvature A p (1, 0) (0, I)) := by
    rw [← integral_add (hiΩ _ _) (hiΩ _ _), ← integral_neg]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have e : I • ((0, I) : ℂ × ℂ) = -(0, 1) := by ext <;> simp
    have e' : I • ((1, 0) : ℂ × ℂ) = (I, 0) := by ext <;> simp
    simp only [e, e', connectionCurvature, map_neg, neg_apply]
    ring
  rw [h20] at h16
  rw [h21] at h17
  simp only [reCLM_apply, imCLM_apply, one_re, one_im, I_re, I_im, one_mul, zero_mul, sub_zero,
    zero_sub] at h11 h12 h13 h14
  rw [h18, h19]
  simp only [reCLM_apply, imCLM_apply]
  have h22 (t : ℝ) : |t| ≤ |2 * π * t| := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact le_mul_of_one_le_left (abs_nonneg t) (by linarith [Real.pi_gt_three])
  have h23 : 0 ≤ C₀ * σ ^ 6 := by positivity
  refine (add_le_add (h22 _) (h22 _)).trans ?_
  simp only [mul_sub, mul_add]
  rw [abs_le] at h11 h12 h13 h14 h16 h17
  have h24 {a b : ℝ} (h1 : |a| ≤ (C₁ + C₄ + C₅) * σ ^ 6) (h2 : |b| ≤ (C₂ + C₃ + C₅) * σ ^ 6) :
      |a| + |b| ≤ (C₀ + C₁ + C₂ + C₃ + C₄ + 2 * C₅) * σ ^ 6 := by linarith
  exact h24 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **The linearised equation of the zeros** of a section near `ℂ × {0}`, weakly. -/
theorem exists_norm_integral_zeroMoment_le {K η : ℝ} (hη : 0 < η) {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) : ∃ δ₀ > 0, ∀ J r δ w A, δ ≤ δ₀ →
      1 ≤ K * δ * √r → IsAlongAxis J K → IsNearAxis J K r δ w A →
        ‖∫ ζ, (wirtingerBar k ζ * zeroMoment w A ζ +
          k ζ * (I / 2 * (fderiv ℝ J (ζ, 0) (0, zeroMoment w A ζ) (1, 0)).2))‖ ≤ η * δ := by
  have hs (L : ℂ →L[ℝ] ℝ) : tsupport (fun ζ => L (k ζ)) ⊆ ball 0 1 :=
    (closure_mono (Function.support_comp_subset L.map_zero k)).trans hk1
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_integral_momentIntegrand_le K (k := fun ζ => reCLM (k ζ))
    (reCLM.contDiff.comp hk) (hkc.comp_left reCLM.map_zero) (hs _)
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_integral_momentIntegrand_le K (k := fun ζ => imCLM (k ζ))
    (imCLM.contDiff.comp hk) (hkc.comp_left imCLM.map_zero) (hs _)
  set s₀ := min (1 / 8) (min 1 η / (C₁ + C₂)) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  refine ⟨s₀ ^ 4, by positivity, fun J r δ w A hδ hKδ hJ hw => ?_⟩
  have hr : 0 < √r := by
    by_contra! h
    rw [le_antisymm h (Real.sqrt_nonneg r), mul_zero] at hKδ
    linarith
  have hK := hw.isVortexSection.nonneg (Real.sqrt_pos.1 hr) (mem_ball_self two_pos)
  have hδ0 : 0 < δ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hK h) hr.le
    linarith
  have hσ4 : √(√δ) ^ 4 = δ := by
    rw [show √(√δ) ^ 4 = (√(√δ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hδ0.le]
  set σ := √(√δ)
  have hσ : 0 < σ := by positivity
  have hσs : σ ≤ s₀ := le_of_pow_le_pow_left₀ four_ne_zero hs₀0.le (hσ4.trans_le hδ)
  have hσC : (C₁ + C₂) * σ ≤ min 1 η := by
    have := hσs.trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  have hσ8 : σ ≤ 1 / 8 := hσs.trans (min_le_left _ _)
  have h : IsThinSheet J K r σ w A := ⟨hσ, by linarith, by rwa [hσ4], hJ, by rwa [hσ4]⟩
  have h3 := hσC.trans (min_le_left _ _)
  obtain ⟨hi1, h4⟩ := h1 h (by nlinarith)
  obtain ⟨hi2, h5⟩ := h2 h (by nlinarith)
  have h6 (ζ : ℂ) : wirtingerBar k ζ * zeroMoment w A ζ +
      k ζ * (I / 2 * (fderiv ℝ J (ζ, 0) (0, zeroMoment w A ζ) (1, 0)).2) =
      (momentIntegrand (fun ζ => reCLM (k ζ)) (axisSlope J) (zeroMoment w A) ζ +
        I * momentIntegrand (fun ζ => imCLM (k ζ)) (axisSlope J) (zeroMoment w A) ζ) / 2 := by
    have h7 := (hk.differentiable (by simp) ζ).hasFDerivAt
    have h8 (L : ℂ →L[ℝ] ℝ) (v : ℂ) : fderiv ℝ (fun ζ => L (k ζ)) ζ v = L (fderiv ℝ k ζ v) :=
      congrArg (· v) (L.hasFDerivAt.comp ζ h7).fderiv
    rw [momentIntegrand, momentIntegrand, wirtingerBar, ← axisSlope_apply, h8, h8, h8, h8]
    simp only [reCLM_apply, imCLM_apply]
    conv_lhs => rw [← re_add_im (fderiv ℝ k ζ 1), ← re_add_im (fderiv ℝ k ζ I), ← re_add_im (k ζ)]
    ring
  simp only [h6]
  rw [integral_div, integral_add hi1 (hi2.const_mul I), integral_const_mul, norm_div,
    Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  have h7 : (C₁ + C₂) * σ ^ 6 ≤ η * δ := by
    calc _ = (C₁ + C₂) * σ * σ * σ ^ 4 := by ring
      _ ≤ η * 1 * σ ^ 4 := by
        gcongr
        exacts [hσC.trans (min_le_right _ _), by linarith]
      _ = η * δ := by rw [mul_one, hσ4]
  have h8 : 0 ≤ η * δ := by positivity
  linarith

end SeibergWitten.VortexPosition
