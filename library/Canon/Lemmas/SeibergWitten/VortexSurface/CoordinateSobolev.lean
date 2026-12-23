/-
The inequality of Sobolev with two scales, in coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SobolevScales
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The inequality of Sobolev in coordinates

On the product of two planes the norm with exponent four of a function is bounded by the derivatives
along the first plane, times those along the second one. We show this for open convex sets with
coordinates whose derivatives are nearly constant. The constant depends only on the bounds of the
coordinates.

## Main results

* `SeibergWitten.VortexSurface.exists_openPartialHomeomorph`: maps with nearly constant derivatives.
* `SeibergWitten.VortexSurface.exists_setLIntegral_image_le`: integrals over Lipschitz images.
* `SeibergWitten.VortexSurface.exists_lintegral_pow_four_le_of_coordinates`: the inequality.
-/

open MeasureTheory Module Set
open scoped ContDiff NNReal ENNReal Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The inequality of Sobolev with two scales for functions on the product. -/
theorem exists_lintegral_pow_four_le (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : ∃ C : ℝ≥0, ∀ g : ℂ × ℂ → W, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫⁻ q, ‖g q‖ₑ ^ 4 ≤ C * (∫⁻ q, ‖(fderiv ℝ g q).comp (.inl ℝ ℂ ℂ)‖ₑ ^ 2) *
        ∫⁻ q, ‖(fderiv ℝ g q).comp (.inr ℝ ℂ ℂ)‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_integral_pow_four_le W
  refine ⟨C.toNNReal, fun g hg hgc => ?_⟩
  have h1 := hC (fun b z => g (b, z)) hg hgc
  have hd (p : ℂ × ℂ) := (hg.differentiable (by simp) p).hasFDerivAt
  have hb (b z : ℂ) : fderiv ℝ (fun a => g (a, z)) b = _ :=
    (HasFDerivAt.comp (f := fun a => (a, z)) b (hd (b, z)) (hasFDerivAt_prodMk_left b z)).fderiv
  have hz (b z : ℂ) : fderiv ℝ (fun w => g (b, w)) z = _ :=
    (HasFDerivAt.comp (f := fun w => (b, w)) z (hd (b, z)) (hasFDerivAt_prodMk_right b z)).fderiv
  simp only [hb, hz] at h1
  have h2 {V : Type _} [NormedAddCommGroup V] {f : ℂ × ℂ → V} (hf : Continuous f)
      (hfc : HasCompactSupport f) {n : ℕ} (hn : n ≠ 0) :
      ∫⁻ q, ‖f q‖ₑ ^ n = ENNReal.ofReal (∫ b, ∫ z, ‖f (b, z)‖ ^ n) := by
    have h3 : Integrable fun q => ‖f q‖ ^ n :=
      (hf.norm.pow n).integrable_of_hasCompactSupport
        (hfc.mono fun q hq h0 => hq (by simp [h0, hn]))
    rw [← integral_prod (fun q => ‖f q‖ ^ n) h3]
    refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun q => by
      positivity)).symm
    exact lintegral_congr fun q => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h3 : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have h4 (M : ℂ →L[ℝ] ℂ × ℂ) : HasCompactSupport fun q => (fderiv ℝ g q).comp M :=
    (hgc.fderiv (𝕜 := ℝ)).mono fun q hq h0 => hq (by
      show (fderiv ℝ g q).comp M = 0
      rw [show fderiv ℝ g q = 0 from h0, ContinuousLinearMap.zero_comp])
  rw [h2 hg.continuous hgc (by simp), h2 (h3.clm_comp continuous_const) (h4 _) (by simp),
    h2 (h3.clm_comp continuous_const) (h4 _) (by simp), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  gcongr
  exact Real.le_coe_toNNReal C

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A linear map between spaces of the same dimension that is bounded below is an isomorphism. -/
theorem exists_equiv_of_norm_le (hE : finrank ℝ E = finrank ℝ E') {L : E →L[ℝ] E'} {c : ℝ}
    (hL : ∀ h, ‖h‖ ≤ c * ‖L h‖) : ∃ Φ : E ≃L[ℝ] E', (Φ : E →L[ℝ] E') = L := by
  have h1 : Function.Injective (L : E →ₗ[ℝ] E') := (injective_iff_map_eq_zero _).2 fun h hh => by
    have h2 := hL h
    rw [show L h = 0 from hh, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (L : E →ₗ[ℝ] E') h1 hE).toContinuousLinearEquiv, rfl⟩

/-- Maps whose derivative is nearly constant are coordinates. -/
theorem exists_openPartialHomeomorph (hE : finrank ℝ E = finrank ℝ E') {B : Set E} (hB : IsOpen B)
    (hBc : Convex ℝ B) {F : E → E'} (hF : DifferentiableOn ℝ F B) {L : E →L[ℝ] E'} {K : ℝ≥0}
    (hK : 1 ≤ K) (hL : ‖L‖ ≤ K) (hL' : ∀ h, ‖h‖ ≤ K * ‖L h‖)
    (hFL : ∀ x ∈ B, ‖fderiv ℝ F x - L‖ ≤ (2 * K)⁻¹) :
    ∃ φ : OpenPartialHomeomorph E E', φ.source = B ∧ φ = F ∧ LipschitzOnWith (2 * K) F B ∧
      LipschitzOnWith (2 * K) φ.symm φ.target ∧
      ∀ x ∈ B, ∀ h, ‖h‖ ≤ 2 * K * ‖fderiv ℝ F x h‖ := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_of_norm_le hE hL'
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le (by exact_mod_cast hK)
  have h1 (x : E) (hx : x ∈ B) (y : E) (hy : y ∈ B) :
      ‖F x - F y - L (x - y)‖ ≤ (2 * K : ℝ)⁻¹ * ‖x - y‖ :=
    hBc.norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hF z hz).differentiableAt (hB.mem_nhds hz)) hFL hy hx
  have h2 {h : E} {w : E'} (hw : ‖w - L h‖ ≤ (2 * K : ℝ)⁻¹ * ‖h‖) : ‖h‖ ≤ 2 * K * ‖w‖ := by
    have h3 : ‖L h‖ ≤ ‖w‖ + (2 * K : ℝ)⁻¹ * ‖h‖ := by
      have := norm_sub_norm_le (L h) w
      rw [norm_sub_rev] at this
      linarith
    have h4 := (hL' h).trans (mul_le_mul_of_nonneg_left h3 hK0.le)
    have h5 : K * ((2 * K : ℝ)⁻¹ * ‖h‖) = ‖h‖ / 2 := by field_simp
    rw [mul_add, h5] at h4
    linarith
  have hA : ApproximatesLinearOn F (Φ : E →L[ℝ] E') B (2 * K)⁻¹ := fun x hx y hy => by
    rw [hΦ]
    simpa using h1 x hx y hy
  have hc : Subsingleton E ∨ (2 * K)⁻¹ < ‖(Φ.symm : E' →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact .inl h
    · refine .inr ?_
      have h3 : ‖(Φ.symm : E' →L[ℝ] E)‖₊ ≤ K := by
        refine ContinuousLinearMap.opNorm_le_bound _ hK0.le fun w => ?_
        have := hL' (Φ.symm w)
        rwa [← hΦ, ContinuousLinearEquiv.coe_coe, Φ.apply_symm_apply] at this
      have h4 : 0 < ‖(Φ.symm : E' →L[ℝ] E)‖₊ := Φ.nnnorm_symm_pos
      refine (inv_lt_inv₀ (by positivity) h4).2 (h3.trans_lt ?_)
      have : (0 : ℝ≥0) < K := by exact_mod_cast hK0
      calc K = 1 * K := (one_mul K).symm
        _ < 2 * K := by gcongr; exact one_lt_two
  set φ := hA.toOpenPartialHomeomorph F B hc hB
  refine ⟨φ, rfl, rfl, ?_, ?_, fun x hx h => h2 ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h3 := h1 x hx y hy
    have h4 := norm_sub_norm_le (F x - F y) (L (x - y))
    have h5 := (L.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have h6 : (2 * K : ℝ)⁻¹ ≤ K := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      rw [inv_le_comm₀ (by positivity) hK0]
      exact (inv_le_one_of_one_le₀ this).trans (by linarith)
    have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg (x - y))
    push_cast
    linarith
  · refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    have h3 := h2 (h1 _ (φ.map_target hp) _ (φ.map_target hq))
    rw [show F (φ.symm p) = p from φ.right_inv hp, show F (φ.symm q) = q from φ.right_inv hq] at h3
    simpa [dist_eq_norm] using h3
  · refine (congrArg norm ?_).trans_le ((ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right (hFL x hx) (norm_nonneg h)))
    simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- Lipschitz maps between spaces of the same dimension increase integrals by a bounded factor. -/
theorem exists_setLIntegral_image_le (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure E')
    [ν.IsAddHaarMeasure] (hE : finrank ℝ E = finrank ℝ E') :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (F : E → E') (B : Set E) (h : E' → ℝ≥0∞), MeasurableSet B →
      LipschitzOnWith K F B → Measurable h →
        ∫⁻ q in F '' B, h q ∂ν ≤ C * K ^ finrank ℝ E * ∫⁻ x in B, h (F x) ∂μ := by
  set n := finrank ℝ E with hn
  have i1 : (μH[n] : Measure E).IsAddHaarMeasure := isAddHaarMeasure_hausdorffMeasure
  have i2 : (μH[n] : Measure E').IsAddHaarMeasure := hE ▸ isAddHaarMeasure_hausdorffMeasure
  set a := ν.addHaarScalarFactor (μH[n] : Measure E') with ha
  set b := (μH[n] : Measure E).addHaarScalarFactor μ with hb
  have h1 : ν = a • (μH[n] : Measure E') := Measure.isAddLeftInvariant_eq_smul _ _
  have h2 : (μH[n] : Measure E) = b • μ := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨a * b, fun K F B h hB hF hh => ?_⟩
  have h3 (S : Set E) (hS : S ⊆ B) : ν (F '' S) ≤ a * b * K ^ n * μ S := by
    have h4 := (hF.mono hS).hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
    rw [ENNReal.rpow_natCast] at h4
    calc ν (F '' S) = a * μH[n] (F '' S) := by
          conv_lhs => rw [h1]
          rfl
      _ ≤ a * (K ^ n * μH[n] S) := by gcongr
      _ = _ := by
          rw [h2]
          simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
          ring
  have hm : AEMeasurable F (μ.restrict B) := hF.continuousOn.aemeasurable hB
  have h4 : ν.restrict (F '' B) ≤ (a * b * K ^ n : ℝ≥0) • (μ.restrict B).map F := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.smul_apply, Measure.map_apply_of_aemeasurable hm hA,
      Measure.restrict_apply' hB, inter_comm, ← image_inter_preimage, inter_comm B]
    simpa [ENNReal.smul_def] using h3 _ inter_subset_right
  refine (lintegral_mono' h4 le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, lintegral_map' hh.aemeasurable hm]
  simp [ENNReal.smul_def]

/-- **The inequality of Sobolev with two scales in coordinates.** -/
theorem exists_lintegral_pow_four_le_of_coordinates (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 4) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {K : ℝ≥0} (hK : 1 ≤ K) : ∃ C : ℝ≥0, ∀ (B : Set E) (F : E → ℂ × ℂ)
      (L : E →L[ℝ] ℂ × ℂ) (f : E → W) (a b : E → ℝ≥0∞), IsOpen B → Convex ℝ B →
      ContDiffOn ℝ ∞ F B → ‖L‖ ≤ K → (∀ h, ‖h‖ ≤ K * ‖L h‖) →
      (∀ x ∈ B, ‖fderiv ℝ F x - L‖ ≤ (2 * K)⁻¹) → ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ B →
      (∀ x ∈ B, ∀ h, (fderiv ℝ F x h).2 = 0 → ‖fderiv ℝ f x h‖ₑ ≤ a x * ‖h‖ₑ) →
      (∀ x ∈ B, ‖fderiv ℝ f x‖ₑ ≤ b x) →
        ∫⁻ x, ‖f x‖ₑ ^ 4 ∂μ ≤ C * (∫⁻ x in B, a x ^ 2 ∂μ) * ∫⁻ x in B, b x ^ 2 ∂μ := by
  have hE' : finrank ℝ E = finrank ℝ (ℂ × ℂ) := by simp [hE, Complex.finrank_real_complex]
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_pow_four_le W
  obtain ⟨C₁, hC₁⟩ := exists_setLIntegral_image_le μ (volume : Measure (ℂ × ℂ)) hE'
  obtain ⟨C₂, hC₂⟩ := exists_setLIntegral_image_le (volume : Measure (ℂ × ℂ)) μ hE'.symm
  refine ⟨C₂ * (2 * K) ^ 4 * C₀ * (C₁ * (2 * K) ^ 6) ^ 2, fun B F L f a b hB hBc hF hL hL' hFL hf
    hfc hfB ha hb => ?_⟩
  obtain ⟨φ, hφs, hφF, hl, hl', hd⟩ := exists_openPartialHomeomorph hE' hB hBc
    (hF.differentiableOn (by simp)) hK hL hL' hFL
  set g : ℂ × ℂ → W := φ.target.indicator (f ∘ φ.symm) with hg
  have hgF (x : E) (hx : x ∈ B) : g (F x) = f x := by
    rw [← hφs] at hx
    rw [← hφF, hg, indicator_of_mem (φ.map_source hx), Function.comp_apply, φ.left_inv hx]
  have hS : IsCompact (φ '' tsupport f) :=
    hfc.isCompact.image_of_continuousOn (φ.continuousOn.mono (hfB.trans hφs.ge))
  have hST : φ '' tsupport f ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hφs ▸ hfB hx)
  have hg0 (q : ℂ × ℂ) (hq : q ∉ φ '' tsupport f) : g q = 0 := by
    by_cases hq' : q ∈ φ.target
    · rw [hg, indicator_of_mem hq', Function.comp_apply]
      exact image_eq_zero_of_notMem_tsupport fun h => hq ⟨_, h, φ.right_inv hq'⟩
    · exact indicator_of_notMem hq' _
  have hgc : HasCompactSupport g := HasCompactSupport.intro hS hg0
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ φ.target
    · have h1 : φ.symm q ∈ B := hφs ▸ φ.map_target hq
      obtain ⟨Φ, hΦ⟩ := exists_equiv_of_norm_le hE' (hd _ h1)
      have h2 : ContDiffAt ℝ ∞ F (φ.symm q) := hF.contDiffAt (hB.mem_nhds h1)
      have h3 : HasFDerivAt φ (Φ : E →L[ℝ] ℂ × ℂ) (φ.symm q) := by
        rw [hφF, hΦ]
        exact (h2.differentiableAt (by simp)).hasFDerivAt
      refine (hf.contDiffAt.comp q (φ.contDiffAt_symm hq h3 (hφF ▸ h2))).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hq] with z hz using indicator_of_mem hz _
    · refine contDiffAt_const (c := (0 : W)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds fun h => hq (hST h)] with z hz
        using hg0 z hz
  have hFB : F '' B = φ.target := by rw [← hφF, ← hφs, φ.image_source_eq_target]
  -- the derivatives of the two functions
  have h1 (x : E) (hx : x ∈ B) (h : E) : fderiv ℝ g (F x) (fderiv ℝ F x h) = fderiv ℝ f x h := by
    have h2 := (hgs.differentiable (by simp) (F x)).hasFDerivAt.comp x
      ((hF.contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h3 : g ∘ F =ᶠ[𝓝 x] f := by
      filter_upwards [hB.mem_nhds hx] with z hz using hgF z hz
    rw [← h3.fderiv_eq, h2.fderiv]
    rfl
  have h2 (M : ℂ →L[ℝ] ℂ × ℂ) (hM : ∀ β, ‖M β‖ = ‖β‖) (c : E → ℝ≥0∞) (hc : ∀ x ∈ B, ∀ h β,
      fderiv ℝ F x h = M β → ‖fderiv ℝ f x h‖ₑ ≤ c x * ‖h‖ₑ) :
      ∫⁻ q, ‖(fderiv ℝ g q).comp M‖ₑ ^ 2 ≤ C₁ * (2 * K) ^ 6 * ∫⁻ x in B, c x ^ 2 ∂μ := by
    have h3 (x : E) (hx : x ∈ B) : ‖(fderiv ℝ g (F x)).comp M‖ₑ ≤ 2 * K * c x := by
      obtain ⟨Φ, hΦ⟩ := exists_equiv_of_norm_le hE' (hd x hx)
      refine ContinuousLinearMap.opENorm_le_bound _ fun β => ?_
      have h4 : fderiv ℝ F x (Φ.symm (M β)) = M β := by
        rw [← hΦ]
        exact Φ.apply_symm_apply _
      have h5 : ‖Φ.symm (M β)‖₊ ≤ 2 * K * ‖β‖₊ := by
        have h6 := hd x hx (Φ.symm (M β))
        rw [h4, hM] at h6
        exact h6
      have h6 := hc x hx _ β h4
      rw [← h1 x hx, h4] at h6
      refine h6.trans ((mul_le_mul_right (ENNReal.coe_le_coe.2 h5) _).trans_eq ?_)
      push_cast
      rw [← enorm_eq_nnnorm]
      ring
    have h4 : ∫⁻ q, ‖(fderiv ℝ g q).comp M‖ₑ ^ 2 =
        ∫⁻ q in F '' B, ‖(fderiv ℝ g q).comp M‖ₑ ^ 2 := by
      rw [hFB, ← lintegral_indicator φ.open_target.measurableSet]
      refine lintegral_congr fun q => ?_
      by_cases hq : q ∈ φ.target
      · rw [indicator_of_mem hq]
      · have h5 : fderiv ℝ g q = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : W)) ?_, fderiv_const_apply]
          filter_upwards [hS.isClosed.isOpen_compl.mem_nhds fun h => hq (hST h)] with z hz
            using hg0 z hz
        rw [indicator_of_notMem hq, h5, ContinuousLinearMap.zero_comp, enorm_eq_nnnorm, nnnorm_zero,
          ENNReal.coe_zero, zero_pow two_ne_zero]
    have h5 : Measurable fun q => ‖(fderiv ℝ g q).comp M‖ₑ ^ 2 :=
      ((hgs.continuous_fderiv (by simp)).clm_comp continuous_const).measurable.enorm.pow_const 2
    rw [h4]
    refine (hC₁ (2 * K) F B _ hB.measurableSet hl h5).trans ?_
    rw [hE]
    calc _ ≤ (C₁ : ℝ≥0∞) * (2 * K : ℝ≥0) ^ 4 * ∫⁻ x in B, (2 * K * c x) ^ 2 ∂μ :=
          mul_le_mul' le_rfl (setLIntegral_mono' hB.measurableSet fun x hx =>
            pow_le_pow_left' (h3 x hx) 2)
      _ = _ := by
          simp only [mul_pow]
          rw [lintegral_const_mul' _ _ (by finiteness)]
          push_cast
          ring
  have h3 := h2 (.inl ℝ ℂ ℂ) (fun β => by simp) a fun x hx h β hh => ha x hx h (by rw [hh]; rfl)
  have h4 := h2 (.inr ℝ ℂ ℂ) (fun β => by simp) b fun x hx h β _ =>
    ((fderiv ℝ f x).le_opENorm h).trans (mul_le_mul_left (hb x hx) _)
  have h5 : ∫⁻ x, ‖f x‖ₑ ^ 4 ∂μ ≤ C₂ * (2 * K) ^ 4 * ∫⁻ q, ‖g q‖ₑ ^ 4 := by
    have h6 := hC₂ (2 * K) φ.symm φ.target (fun x => ‖f x‖ₑ ^ 4) φ.open_target.measurableSet hl'
      (hf.continuous.enorm.measurable.pow_const 4)
    rw [φ.symm_image_target_eq_source, hφs, ← hE', hE] at h6
    have h7 : ∫⁻ x, ‖f x‖ₑ ^ 4 ∂μ = ∫⁻ x in B, ‖f x‖ₑ ^ 4 ∂μ := by
      rw [← lintegral_indicator hB.measurableSet]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hfB h)]
        simp
    rw [h7]
    refine h6.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, ← lintegral_indicator φ.open_target.measurableSet]
    refine mul_le_mul' le_rfl ?_
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ φ.target
    · rw [indicator_of_mem hq, hg, indicator_of_mem hq, Function.comp_apply]
    · simp [indicator_of_notMem hq]
  refine h5.trans ((mul_le_mul_right ((hC₀ g hgs hgc).trans (mul_le_mul' (mul_le_mul_right h3 _)
    h4)) _).trans_eq ?_)
  push_cast
  ring

end SeibergWitten.VortexSurface
