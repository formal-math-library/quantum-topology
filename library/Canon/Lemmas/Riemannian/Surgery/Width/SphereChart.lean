/-
The two charts of the sphere: inversion of integrals, of sizes and of first variations.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalPoint

/-!
# The chart at infinity

Inversion exchanges the two charts of the sphere and preserves the round measure, the energy
density against it and hence the perturbed energy and its first variation.

## Main results

* `Riemannian.Width.integral_roundDensity_mul_comp_inv`: the round measure is invariant.
* `Riemannian.Width.integral_growth_inv_le`: the size in one chart controls that in the other.
* `Riemannian.Width.perturbedVariation_inv`: the first variation does not depend on the chart.
* `Riemannian.Width.IsSphereMap.integrable_growth`, `IsSphereMap.of_hasCompactSupport`.
-/

open MeasureTheory Filter Set Complex
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of inversion. -/
theorem hasFDerivAt_inv_real {z : ℂ} (hz : z ≠ 0) : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => z⁻¹)
    ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
  ((hasDerivAt_inv hz).hasFDerivAt).restrictScalars ℝ

/-- The Jacobian of inversion turns the round density into the round density. -/
theorem abs_det_inv_mul_roundDensity {z : ℂ} (hz : z ≠ 0) :
    |((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ).det| *
      roundDensity z⁻¹ = roundDensity z := by
  rw [ContinuousLinearMap.det, show
    (((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (-(z ^ 2)⁻¹) from LinearMap.ext fun v => mul_comm v _,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _),
    normSq_neg, normSq_inv, map_pow, roundDensity_inv hz,
    inv_mul_cancel_left₀ (pow_ne_zero 2 (normSq_pos.2 hz).ne')]

/-- Inversion maps the punctured plane onto itself. -/
theorem image_inv_compl_zero : (fun z : ℂ => z⁻¹) '' {0}ᶜ = {0}ᶜ := by
  ext z
  refine ⟨?_, fun hz => ⟨z⁻¹, by simpa using hz, inv_inv z⟩⟩
  rintro ⟨w, hw, rfl⟩
  simpa using hw

/-- A point has no area. -/
theorem ae_ne_zero : ∀ᵐ z : ℂ, z ≠ 0 :=
  compl_mem_ae_iff.2 (measure_singleton 0)

/-- **The round measure is invariant under inversion.** -/
theorem integral_roundDensity_mul_comp_inv (F : ℂ → ℝ) :
    ∫ z, roundDensity z * F z⁻¹ = ∫ z, roundDensity z * F z := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_singleton (0 : ℂ)).compl
    (fun z hz => (hasFDerivAt_inv_real hz).hasFDerivWithinAt) inv_injective.injOn
    fun z => roundDensity z * F z
  rw [image_inv_compl_zero, restrict_compl_singleton] at h
  rw [h]
  refine integral_congr_ae (ae_ne_zero.mono fun z hz => ?_)
  simp only [smul_eq_mul, ← mul_assoc, abs_det_inv_mul_roundDensity hz]

/-- Inversion preserves integrability against the round measure. -/
theorem integrable_roundDensity_mul_comp_inv {F : ℂ → ℝ}
    (hF : Integrable fun z => roundDensity z * F z) :
    Integrable fun z => roundDensity z * F z⁻¹ := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_singleton (0 : ℂ)).compl
    (fun z hz => (hasFDerivAt_inv_real hz).hasFDerivWithinAt) inv_injective.injOn
    fun z => roundDensity z * F z
  rw [image_inv_compl_zero, IntegrableOn, IntegrableOn, restrict_compl_singleton] at h
  refine (h.1 hF).congr (ae_ne_zero.mono fun z hz => ?_)
  simp only [smul_eq_mul, ← mul_assoc, abs_det_inv_mul_roundDensity hz]

/-- A map that is another one after inversion has derivative at most that of the other one, divided
by the square of the distance from the origin. -/
theorem norm_fderiv_comp_inv_le {u v : ℂ → E} (hv : Differentiable ℝ v)
    (huv : ∀ z ≠ 0, u z = v z⁻¹) {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ u z‖ ≤ ‖fderiv ℝ v z⁻¹‖ * (‖z‖ ^ 2)⁻¹ := by
  have he : u =ᶠ[𝓝 z] fun w => v w⁻¹ :=
    eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => huv w hw
  rw [he.fderiv_eq,
    show (fun w => v w⁻¹) = v ∘ fun w : ℂ => w⁻¹ from rfl,
    ((hv _).hasFDerivAt.comp z (hasFDerivAt_inv_real hz)).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton,
    norm_neg, norm_inv, norm_pow]

/-- The derivative of a map of the sphere is bounded against the round area. -/
theorem exists_pairSq_derivPair_le {u v : ℂ → E} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (huv : ∀ z ≠ 0, u z = v z⁻¹) :
    ∃ B, 0 ≤ B ∧ ∀ z, pairSq (derivPair (fderiv ℝ u z)) ≤ B * roundDensity z := by
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hu.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hv.continuous_fderiv one_ne_zero).continuousOn
  set B := max B₁ B₂
  refine ⟨2 * B ^ 2, by positivity, fun z => (pairSq_derivPair_le _).trans ?_⟩
  rw [mul_assoc 2]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have h1 : ‖fderiv ℝ u z‖ ≤ B :=
      (hB₁ z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (le_mul_of_one_le_right (sq_nonneg B) ?_)
    rw [roundDensity, le_div_iff₀ (pow_pos (by linarith [normSq_nonneg z]) 2), one_mul,
      normSq_eq_norm_sq]
    nlinarith [norm_nonneg z, mul_self_le_mul_self (norm_nonneg z) hz]
  · have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
    have hm : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ hz.le
    have h1 : ‖fderiv ℝ u z‖ ≤ B * (‖z‖ ^ 2)⁻¹ :=
      (norm_fderiv_comp_inv_le (hv.differentiable one_ne_zero) huv hz0).trans
        (mul_le_mul_of_nonneg_right ((hB₂ _ hm).trans (le_max_right _ _)) (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
    rw [roundDensity, normSq_eq_norm_sq, inv_pow,
      le_div_iff₀ (pow_pos (by positivity) 2), inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_self_le_mul_self zero_le_one hz.le]

/-- A map of the sphere has integrable size. -/
theorem IsSphereMap.integrable_growth {u : ℂ → E} (hu : IsSphereMap u) {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z))) := by
  obtain ⟨hu, v, hv, huv⟩ := hu
  obtain ⟨B, hB0, hB⟩ :=
    exists_pairSq_derivPair_le (hu.of_le (by simp)) (hv.of_le (by simp)) huv
  refine (integrable_roundDensity.const_mul ((1 + B) ^ (1 + ε))).mono'
    (continuous_growth_pairSq hε (hu.of_le (by simp))).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hσ := roundDensity_pos z
  rw [Real.norm_eq_abs, abs_of_nonneg (growth_nonneg hσ (pairSq_nonneg _)), mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by have := pairSq_nonneg (derivPair (fderiv ℝ u z)); positivity) ?_ (by linarith)) hσ.le
  have := (div_le_iff₀ hσ).2 (hB z)
  linarith

/-- A smooth map with compact support is a map of the sphere. -/
theorem IsSphereMap.of_hasCompactSupport {ξ : ℂ → E} (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) :
    IsSphereMap ξ := by
  classical
  refine ⟨hξ, fun z => if z = 0 then 0 else ξ z⁻¹, ?_, fun z hz => by simp [hz]⟩
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ z : ℂ, ‖z‖ * (|R| + 1) < 1 → (if z = 0 then 0 else ξ z⁻¹) = 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · simp
    rw [if_neg h0]
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have h1 : ‖z⁻¹‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR hm)).trans (le_abs_self R)
    rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h0)] at h1
    nlinarith [norm_nonneg z]
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.mul_const (|R| + 1)).tendsto' (0 : ℂ) 0 (by simp)
      (Iio_mem_nhds one_pos)] with w hw using hzero w hw
  · refine (hξ.contDiffAt.comp z (contDiffAt_inv ℝ hz)).congr_of_eventuallyEq ?_
    exact eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => by simp [if_neg hw]

/-- The second half of a map of the sphere is one. -/
theorem IsSphereMap.of_second_half {u v : ℂ → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huv : ∀ z ≠ 0, u z = v z⁻¹) : IsSphereMap v :=
  ⟨hv, u, hu, fun z hz => by rw [huv _ (inv_ne_zero hz), inv_inv]⟩

variable {ε : ℝ}

/-- **The size in the chart at infinity** is controlled by the size in the first chart. -/
theorem integral_growth_inv_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {u v : ℂ → E} (hu : ContDiff ℝ 1 u)
    (huv : ∀ z ≠ 0, u z = v z⁻¹)
    (hui : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z)))) :
    ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ v z))) ≤
      16 * ((∫ z, roundDensity z) +
        4 * ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z)))) := by
  set F : ℂ → ℝ := fun w =>
    16 * (1 + 4 * growth (roundDensity w) ε (pairSq (derivPair (fderiv ℝ u w))) / roundDensity w)
  have hF : ∀ w, roundDensity w * F w =
      16 * (roundDensity w + 4 * growth (roundDensity w) ε (pairSq (derivPair (fderiv ℝ u w)))) :=
    fun w => by
      have := (roundDensity_pos w).ne'
      simp only [F]
      field_simp
  have hFi : Integrable fun w => roundDensity w * F w := by
    simp_rw [hF]
    exact (integrable_roundDensity.add (hui.const_mul 4)).const_mul 16
  calc ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ v z)))
      ≤ ∫ z, roundDensity z * F z⁻¹ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
          growth_nonneg (roundDensity_pos z) (pairSq_nonneg _))
          (integrable_roundDensity_mul_comp_inv hFi) (ae_ne_zero.mono fun z hz => ?_)
        have hσ := roundDensity_pos z
        have hσ' := roundDensity_pos z⁻¹
        have hn : 0 < ‖z‖ ^ 2 := by positivity
        have hv := norm_fderiv_comp_inv_le (u := v) (hu.differentiable one_ne_zero)
          (fun w hw => by rw [huv _ (inv_ne_zero hw), inv_inv]) hz
        refine (growth_derivPair_le hσ hε hε1 _).trans ?_
        set g := growth (roundDensity z⁻¹) ε (pairSq (derivPair (fderiv ℝ u z⁻¹)))
        have hg : roundDensity z⁻¹ ^ (-ε) * ‖fderiv ℝ u z⁻¹‖ ^ (2 + 2 * ε) ≤ 4 * g :=
          rpow_norm_le_growth hσ' hε hε1 _
        have hpow : roundDensity z ^ (-ε) * ((‖z‖ ^ 2)⁻¹) ^ (2 + 2 * ε) =
            roundDensity z / roundDensity z⁻¹ * roundDensity z⁻¹ ^ (-ε) := by
          have e1 : roundDensity z⁻¹ = (‖z‖ ^ 2) ^ 2 * roundDensity z := by
            rw [roundDensity_inv hz, normSq_eq_norm_sq]
          rw [e1, Real.mul_rpow (by positivity) hσ.le, Real.inv_rpow hn.le, ← Real.rpow_neg hn.le,
            show roundDensity z / ((‖z‖ ^ 2) ^ 2 * roundDensity z) = ((‖z‖ ^ 2) ^ (2 : ℝ))⁻¹ by
              rw [Real.rpow_two]; field_simp,
            ← Real.rpow_two (‖z‖ ^ 2), ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le, ← mul_assoc,
            ← Real.rpow_add hn, mul_comm]
          ring_nf
        have h1 : roundDensity z ^ (-ε) * ‖fderiv ℝ v z‖ ^ (2 + 2 * ε) ≤
            roundDensity z / roundDensity z⁻¹ * (4 * g) := by
          calc _ ≤ roundDensity z ^ (-ε) *
                (‖fderiv ℝ u z⁻¹‖ * (‖z‖ ^ 2)⁻¹) ^ (2 + 2 * ε) := by
                gcongr
            _ = roundDensity z ^ (-ε) * ((‖z‖ ^ 2)⁻¹) ^ (2 + 2 * ε) *
                ‖fderiv ℝ u z⁻¹‖ ^ (2 + 2 * ε) := by
                rw [Real.mul_rpow (norm_nonneg _) (by positivity)]; ring
            _ = roundDensity z / roundDensity z⁻¹ *
                (roundDensity z⁻¹ ^ (-ε) * ‖fderiv ℝ u z⁻¹‖ ^ (2 + 2 * ε)) := by rw [hpow]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
        have h2 : roundDensity z * F z⁻¹ =
            16 * (roundDensity z + roundDensity z / roundDensity z⁻¹ * (4 * g)) := by
          simp only [F, g]
          ring
        show _ ≤ roundDensity z * F z⁻¹
        rw [h2]
        linarith
    _ = ∫ z, roundDensity z * F z := integral_roundDensity_mul_comp_inv F
    _ = _ := by
        simp_rw [hF]
        rw [integral_const_mul, integral_add integrable_roundDensity (hui.const_mul 4),
          integral_const_mul]

/-- **The first variation does not depend on the chart.** -/
theorem perturbedVariation_inv {G : E → E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ}
    (hs : ∀ x v w, G x v w = G x w v) (hG : Differentiable ℝ G) {u v ξ η : ℂ → E}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η)
    (huv : ∀ z ≠ 0, u z = v z⁻¹) (hξη : ∀ z ≠ 0, ξ z = η z⁻¹) :
    perturbedVariation G a v η = perturbedVariation G a u ξ := by
  have key : ∀ (u v : ℂ → E), ContDiff ℝ 1 u → (∀ z ≠ 0, v z = u z⁻¹) → ∀ z ≠ 0,
      meanDensity G v z = meanDensity G u z⁻¹ / normSq z ^ 2 := by
    intro u v hu h z hz
    have he : v =ᶠ[𝓝 z] fun w => u w⁻¹ :=
      eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => h w hw
    rw [meanDensity_inv hs hz (hu.differentiable one_ne_zero _),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (normSq_pos.2 hz).ne')]
    simp only [meanDensity, he.fderiv_eq, h z hz]
  have hvu : ∀ z ≠ 0, v z = u z⁻¹ := fun z hz => by rw [huv _ (inv_ne_zero hz), inv_inv]
  have hηξ : ∀ z ≠ 0, η z = ξ z⁻¹ := fun z hz => by rw [hξη _ (inv_ne_zero hz), inv_inv]
  have hmv : ∀ z ≠ 0,
      meanVariation G v η z = meanVariation G u ξ z⁻¹ / normSq z ^ 2 := by
    intro z hz
    refine (hasDerivAt_meanDensity (hG _) (hv.differentiable one_ne_zero z)
      (hη.differentiable one_ne_zero z)).unique ?_
    refine ((hasDerivAt_meanDensity (hG _) (hu.differentiable one_ne_zero z⁻¹)
      (hξ.differentiable one_ne_zero z⁻¹)).div_const (normSq z ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun h => ?_)
    exact key (fun w => u w + h • ξ w) (fun w => v w + h • η w) (hu.add (hξ.const_smul h))
      (fun w hw => by rw [hvu w hw, hηξ w hw]) z hz
  calc perturbedVariation G a v η
      = ∫ z, roundDensity z * ((1 + 2 * roundEnergyDensity G u z⁻¹) ^ (a - 1) *
          meanVariation G u ξ z⁻¹ / roundDensity z⁻¹) := by
        refine integral_congr_ae (ae_ne_zero.mono fun z hz => ?_)
        have h1 : roundEnergyDensity G v z = roundEnergyDensity G u z⁻¹ := by
          rw [roundEnergyDensity, roundEnergyDensity, key u v hu hvu z hz, roundDensity_inv hz,
            div_div]
        simp only [h1, hmv z hz, roundDensity_inv hz]
        have := (roundDensity_pos z).ne'
        field_simp
    _ = ∫ z, roundDensity z * ((1 + 2 * roundEnergyDensity G u z) ^ (a - 1) *
          meanVariation G u ξ z / roundDensity z) :=
        integral_roundDensity_mul_comp_inv
          (fun w => (1 + 2 * roundEnergyDensity G u w) ^ (a - 1) * meanVariation G u ξ w /
            roundDensity w)
    _ = perturbedVariation G a u ξ := integral_congr_ae (Eventually.of_forall fun z =>
        mul_div_cancel₀ _ (roundDensity_pos z).ne')

end Riemannian.Width
