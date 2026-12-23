import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.PeriodicLimit

/-!
# Square integrable invariant fields

Invariant fields whose square has a finite integral on a fundamental domain: cut-offs by invariant
functions keep them so, and the periodisations of mollified cut-off fields converge in the mean
square to them and to their weak images.

## Main results

* `Canon.IsSquareIntegrableField`
* `Canon.IsInvariantOperator.tendsto_periodise_apply`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace Filter
open scoped ContDiff RealInnerProductSpace

namespace Canon

open UpperHalfSpace3 EquivariantForm

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {Ω : Set UpperHalfSpace3}

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Γ → Space → E →L[ℝ] E}

/-- An invariant field whose square has a finite integral on the domain. -/
structure IsSquareIntegrableField (R : Γ → Space → E →L[ℝ] E) (Ω : Set UpperHalfSpace3)
    (u : Space → E) : Prop where
  isInvariantField : IsInvariantField R u
  aestronglyMeasurable : AEStronglyMeasurable u halfMeasure
  lintegral_lt_top : ∫⁻ p in Ω, ‖u p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure < ⊤

namespace IsSquareIntegrableField

variable {u : Space → E} (hu : IsSquareIntegrableField R Ω u)

include hu

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] [FiniteDimensional ℝ E] in
/-- Such a field is square integrable on the domain. -/
theorem memLp : MemLp (fun p => u p.toEuclidean) 2 (hyperbolicMeasure.restrict Ω) := by
  refine ⟨((measurePreserving_toEuclidean.aestronglyMeasurable_comp_iff
    measurableEmbedding_toEuclidean).2 hu.aestronglyMeasurable).restrict, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hu.lintegral_lt_top

omit [FiniteDimensional ℝ E] in
/-- Such a field is integrable on compact subsets of the half-space. -/
theorem integrableOn (hR : IsTransport R) (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    (K : Set Space) (hK : IsCompact K) (hKu : K ⊆ upperHalf) : IntegrableOn u K halfMeasure := by
  have hk := (memLp_indicator_iff_restrict hK.measurableSet).1 (hR.memLp_indicator hΩ
    hu.isInvariantField hu.aestronglyMeasurable hu.lintegral_lt_top hK hKu)
  have : IsFiniteMeasure (halfMeasure.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact halfMeasure_lt_top_of_isCompact hK hKu⟩
  exact hk.integrable one_le_two

omit [FiniteDimensional ℝ E] in
/-- A bounded continuous multiple with compact support is square integrable. -/
theorem memLp_smul (hR : IsTransport R) (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    {θ : Space → ℝ} {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf)
    (hθ : ContinuousOn θ upperHalf) (hθ0 : ∀ v ∉ K, θ v = 0) :
    MemLp (fun v => θ v • u v) 2 halfMeasure := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hθ.mono hKu)
  have hk := hR.memLp_indicator hΩ hu.isInvariantField hu.aestronglyMeasurable hu.lintegral_lt_top
    hK hKu
  have hm : AEStronglyMeasurable θ halfMeasure := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_upperHalf]
    exact hθ.aestronglyMeasurable isOpen_upperHalf.measurableSet
  refine hk.of_le_mul (c := M) (hm.smul hu.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ K
  · rw [indicator_of_mem hv, norm_smul]
    gcongr
    exact hM v hv
  · simp [hθ0 v hv, hv]

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] [FiniteDimensional ℝ E] in
/-- A multiple by a bounded invariant function is square integrable. -/
theorem smul {χ : Space → ℝ} (hχ : ContinuousOn χ upperHalf)
    (hinv : ∀ γ : Γ, ∀ x ∈ upperHalf, χ (chartMap γ.1 x) = χ x)
    (hbd : ∀ x ∈ upperHalf, |χ x| ≤ 1) : IsSquareIntegrableField R Ω fun x => χ x • u x := by
  refine ⟨fun γ x hx => by rw [map_smul, hinv γ x hx, hu.isInvariantField γ x hx], ?_,
    (lintegral_mono fun p => ?_).trans_lt hu.lintegral_lt_top⟩
  · rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_upperHalf]
    exact (hχ.aestronglyMeasurable isOpen_upperHalf.measurableSet).smul
      hu.aestronglyMeasurable.restrict
  · refine pow_le_pow_left' (enorm_le_iff_norm_le.2 ?_) 2
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbd _ (toEuclidean_mem_upperHalf p))

end IsSquareIntegrableField

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] [FiniteDimensional ℝ E] in
/-- The zero field is square integrable. -/
theorem isSquareIntegrableField_zero : IsSquareIntegrableField R Ω fun _ => (0 : E) :=
  ⟨fun γ x _ => (map_zero (R γ x)).symm, aestronglyMeasurable_const, by simp⟩

/-- A periodised test field is square integrable. -/
theorem IsTransport.isSquareIntegrableField_periodise (hR : IsTransport R)
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {ξ : Space → E} (hξ : IsTest ξ) :
    IsSquareIntegrableField R Ω (periodise R ξ) := by
  have hξ0 : ∀ v ∉ tsupport ξ, ξ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  refine ⟨hR.isInvariantField_periodise hξ.hasCompactSupport hξ.tsupport_subset hξ0, ?_,
    lintegral_enorm_sq_lt_top (hR.memLp_periodise hΩ hξ)⟩
  rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_upperHalf]
  exact (hR.contDiffOn_periodise hξ.hasCompactSupport hξ.tsupport_subset hξ0
    hξ.contDiff.contDiffOn).continuousOn.aestronglyMeasurable isOpen_upperHalf.measurableSet

omit [FiniteDimensional ℝ E] in
/-- The square integrable invariant field of a class on the domain. -/
theorem IsTransport.exists_field (hR : IsTransport R)
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) (L : Lp E 2 (hyperbolicMeasure.restrict Ω)) :
    ∃ (u : Space → E) (hu : IsSquareIntegrableField R Ω u), hu.memLp.toLp = L := by
  have hae := hR.domainExtension_ae_eq hΩ (fun p => L p)
  have hL : MemLp (fun p => domainExtension R Ω (fun p => L p) p.toEuclidean) 2
      (hyperbolicMeasure.restrict Ω) := (Lp.memLp L).ae_eq hae.symm
  exact ⟨_, ⟨hR.isInvariantField_domainExtension _,
    hR.aestronglyMeasurable_domainExtension hΩ (Lp.aestronglyMeasurable L),
    lintegral_enorm_sq_lt_top hL⟩, Lp.ext ((MemLp.coeFn_toLp _).trans hae)⟩

omit [FiniteDimensional ℝ E] in
/-- Periodisation is linear on fields with compact supports. -/
theorem periodise_add_smul {f g : Space → E} {K : Set Space} (hK : IsCompact K)
    (hKu : K ⊆ upperHalf) (hf : ∀ v ∉ K, f v = 0) (hg : ∀ v ∉ K, g v = 0) (c : ℝ) {v : Space}
    (hv : v ∈ upperHalf) :
    periodise R (fun x => f x + c • g x) v = periodise R f v + c • periodise R g v := by
  have hfin := finite_chartMap_mem (Γ := Γ) (isCompact_singleton (x := v))
    (singleton_subset_iff.2 hv) hK hKu
  have hmem : ∀ γ : Γ, chartMap γ.1 v ∈ K → γ ∈ hfin.toFinset := fun γ hγ =>
    hfin.mem_toFinset.2 ⟨_, rfl, hγ⟩
  rw [IsTransport.periodise_eq_sum hf hv hmem, IsTransport.periodise_eq_sum hg hv hmem,
    IsTransport.periodise_eq_sum (f := fun x => f x + c • g x)
      (fun x hx => by simp [hf x hx, hg x hx]) hv hmem, Finset.smul_sum, ← Finset.sum_add_distrib]
  simp [pullField]

/-- Pairing a test field with a cut-off invariant field and periodising. -/
theorem IsSquareIntegrableField.integral_inner_cutoff (hR : IsTransport R)
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {u : Space → E}
    (hu : IsSquareIntegrableField R Ω u) {χ θ : Space → ℝ} (hθ : IsTest θ)
    (hsum : ∀ v ∈ upperHalf, ∑ᶠ γ : Γ, θ (chartMap γ.1 v) = χ v)
    (hχu : IsSquareIntegrableField R Ω fun v => χ v • u v) {ζ : Space → E} (hζ : IsTest ζ) :
    ∫ v, ⟪θ v • u v, periodise R ζ v⟫ ∂halfMeasure = ∫ v, ⟪χ v • u v, ζ v⟫ ∂halfMeasure := by
  set K := tsupport θ
  have hK : IsCompact K := hθ.hasCompactSupport
  have h0 : ∀ v ∉ K, θ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  have hP := hR.isSquareIntegrableField_periodise hΩ hζ
  have hf0 : ∀ v ∉ K, θ v • u v = 0 := fun v hv => by simp [h0 v hv]
  have hk := hR.memLp_indicator hΩ hP.isInvariantField hP.aestronglyMeasurable hP.lintegral_lt_top
    hK hθ.tsupport_subset
  have hf := hu.memLp_smul hR hΩ hK hθ.tsupport_subset hθ.contDiff.continuous.continuousOn h0
  have hint : Integrable (fun v => ⟪periodise R ζ v, θ v • u v⟫) halfMeasure := by
    refine (L2.integrable_inner (𝕜 := ℝ) hk.toLp hf.toLp).congr ?_
    filter_upwards [hk.coeFn_toLp, hf.coeFn_toLp] with v h1 h2
    rw [h1, h2]
    by_cases hv : v ∈ K
    · rw [indicator_of_mem hv]
    · simp [hf0 v hv]
  calc ∫ v, ⟪θ v • u v, periodise R ζ v⟫ ∂halfMeasure
      = ∫ v, ⟪periodise R ζ v, θ v • u v⟫ ∂halfMeasure :=
        integral_congr_ae (ae_of_all _ fun v => real_inner_comm _ _)
    _ = ∫ p in Ω, ⟪periodise R ζ p.toEuclidean,
          periodise R (fun v => θ v • u v) p.toEuclidean⟫ ∂hyperbolicMeasure :=
        hR.integral_inner_periodise hΩ hP.isInvariantField hK hθ.tsupport_subset hf0 hint
    _ = ∫ p in Ω, ⟪χ p.toEuclidean • u p.toEuclidean, periodise R ζ p.toEuclidean⟫
          ∂hyperbolicMeasure := integral_congr_ae (ae_of_all _ fun p => by
        have hv := toEuclidean_mem_upperHalf p
        have hfin := finite_chartMap_mem (Γ := Γ) (isCompact_singleton (x := p.toEuclidean))
          (singleton_subset_iff.2 hv) hK hθ.tsupport_subset
        have hmem : ∀ γ : Γ, chartMap γ.1 p.toEuclidean ∈ K → γ ∈ hfin.toFinset := fun γ hγ =>
          hfin.mem_toFinset.2 ⟨_, rfl, hγ⟩
        simp only
        rw [real_inner_comm]
        congr 1
        rw [← hsum _ hv, IsTransport.periodise_eq_sum hf0 hv hmem,
          finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
            (fun γ hγ => hmem γ (by_contra fun h => hγ (h0 _ h))), Finset.sum_smul]
        exact Finset.sum_congr rfl fun γ _ => by
          rw [pullField, map_smul, hu.isInvariantField γ _ hv, hR.inv_apply γ hv])
    _ = _ := by
        rw [← hR.inner_toLp_periodise hΩ hχu.isInvariantField hχu.aestronglyMeasurable hχu.memLp hζ,
          L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hχu.memLp.coeFn_toLp, (hR.memLp_periodise hΩ hζ).coeFn_toLp] with p h1 h2
        rw [h1, h2]

end

/-- Cutting off one factor of a pairing outside a set where the other vanishes changes nothing. -/
theorem integral_inner_indicator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set Space} {a b : Space → E} (ha : ∀ x ∉ K, a x = 0) :
    ∫ x, ⟪a x, K.indicator b x⟫ ∂halfMeasure = ∫ x, ⟪a x, b x⟫ ∂halfMeasure :=
  integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [ha x hx])

/-- Classes converge in the mean square under dominated pointwise convergence. -/
theorem tendsto_toLp_of_dominated {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {F : ℕ → α → E} {f : α → E} {b : α → ℝ} (hF : ∀ n, MemLp (F n) 2 μ)
    (hf : MemLp f 2 μ) (hb : MemLp b 2 μ) (hbd : ∀ n, ∀ᵐ a ∂μ, ‖F n a‖ ≤ b a)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (f a))) :
    Tendsto (fun n => (hF n).toLp) atTop (𝓝 hf.toLp) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).2 ?_
  have hfin : ∫⁻ a, ‖b a + ‖f a‖‖ₑ ^ 2 ∂μ ≠ ⊤ := (lintegral_enorm_sq_lt_top (hb.add hf.norm)).ne
  have hsq : Tendsto (fun n => ∫⁻ a, ‖F n a - f a‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_of_dominated_convergence' (fun a => ‖b a + ‖f a‖‖ₑ ^ 2)
      (fun n => ((hF n).1.sub hf.1).enorm.pow_const 2) (fun n => ?_) hfin ?_
    · filter_upwards [hbd n] with a ha
      refine pow_le_pow_left' (enorm_le_iff_norm_le.2 ?_) 2
      exact ((norm_sub_le _ _).trans (add_le_add ha le_rfl)).trans (Real.le_norm_self _)
    · filter_upwards [hlim] with a ha
      have := ((ENNReal.continuous_pow 2).tendsto _).comp (ha.sub_const (f a)).enorm
      simpa [Function.comp_def] using this
  have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  refine h2.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp

/-- The image of `χ • u` when `v` is the image of `u`. -/
def leibnizImage {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : FrameOperator E F) (χ : Space → ℝ)
    (u : Space → E) (v : Space → F) (x : Space) : F :=
  χ x • v x + ∑ j, frameDeriv j χ x • T.lead j (u x)

section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {R : Γ → Space → E →L[ℝ] E} {R' : Γ → Space → F →L[ℝ] F} {U : FrameOperator E F}

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] in
/-- The image of an invariant field cut off by an invariant function is invariant and square
integrable when the function and its frame derivative are bounded. -/
theorem IsSquareIntegrableField.leibnizImage (hR : IsTransport R) (hR' : IsTransport R')
    (hU : IsInvariantOperator R R' U) {u : Space → E} {v : Space → F}
    (hu : IsSquareIntegrableField R Ω u) (hv : IsSquareIntegrableField R' Ω v) {χ : Space → ℝ}
    (hχ : ContDiffOn ℝ ∞ χ upperHalf) (hinv : ∀ γ : Γ, ∀ x ∈ upperHalf, χ (chartMap γ.1 x) = χ x)
    {C : ℝ} (hbd : ∀ x ∈ upperHalf, |χ x| ≤ 1 ∧ ∀ j, |frameDeriv j χ x| ≤ C) :
    IsSquareIntegrableField R' Ω (Canon.leibnizImage U χ u v) := by
  have hd : ∀ j, ContinuousOn (frameDeriv j χ) upperHalf := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.smul
      ((hχ.continuousOn_fderiv_of_isOpen isOpen_upperHalf (by simp)).clm_apply continuousOn_const)
  refine ⟨fun γ x hx => ?_, ?_, ?_⟩
  · have hγx := mapsTo_chartMap γ.1 hx
    have hχd : DifferentiableAt ℝ χ (chartMap γ.1 x) :=
      (hχ.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hγx)
    have hsym : ∀ c : E, ∑ j, frameDeriv j χ x • U.lead j (R γ⁻¹ (chartMap γ.1 x) c) =
        R' γ⁻¹ (chartMap γ.1 x) (∑ j, frameDeriv j χ (chartMap γ.1 x) • U.lead j c) := by
      intro c
      have hc : ContDiffOn ℝ ∞ (fun _ : Space => c) upperHalf := contDiffOn_const
      have h1 := hU γ (fun y => χ y • c) (hχ.smul hc) x hx
      have h2 := hU γ (fun _ => c) hc x hx
      have hev : pullField R γ (fun y => χ y • c) =ᶠ[𝓝 x]
          fun y => χ y • pullField R γ (fun _ => c) y :=
        Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hx) fun y hy => by
          simp only [pullField, map_smul, hinv γ y hy]
      rw [U.apply_congr hev, U.apply_smul ((hχ.differentiableOn (by simp)).differentiableAt
          (isOpen_upperHalf.mem_nhds hx))
        (((hR.contDiffOn_pullField le_rfl γ hc).differentiableOn (by simp)).differentiableAt
          (isOpen_upperHalf.mem_nhds hx)), h2, pullField, pullField, pullField,
        U.apply_smul hχd (differentiableAt_const c), map_add, map_smul, hinv γ x hx] at h1
      exact add_left_cancel h1
    have hkey := congrArg (R' γ x) (hsym (R γ x (u x)))
    rw [hR.inv_apply γ hx] at hkey
    have hback : ∀ y, R' γ x (R' γ⁻¹ (chartMap γ.1 x) y) = y := fun y => by
      have h := hR'.map_mul γ γ⁻¹ _ hγx y
      rw [mul_inv_cancel, hR'.map_one _ hγx, ← chartMap_mul, ← Subgroup.coe_mul, inv_mul_cancel,
        Subgroup.coe_one, chartMap_one hx] at h
      exact h.symm
    rw [hback] at hkey
    simp only [Canon.leibnizImage, map_add, map_smul]
    rw [hinv γ x hx, hu.isInvariantField γ x hx, hv.isInvariantField γ x hx, hkey]
  · rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_upperHalf]
    refine (hχ.continuousOn.aestronglyMeasurable isOpen_upperHalf.measurableSet).smul
      hv.aestronglyMeasurable.restrict |>.add ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      ((hd j).aestronglyMeasurable isOpen_upperHalf.measurableSet).smul
        ((U.lead j).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict)
  · have hA := hu.memLp
    have hB := hv.memLp
    refine lt_of_le_of_lt (lintegral_mono fun p => ?_) (lintegral_enorm_sq_lt_top
      (f := fun p => ‖v p.toEuclidean‖ + (∑ j, |C| * ‖U.lead j‖) * ‖u p.toEuclidean‖)
      (hB.norm.add (hA.norm.const_mul _)))
    have hp := toEuclidean_mem_upperHalf p
    refine pow_le_pow_left' (enorm_le_iff_norm_le.2 ?_) 2
    rw [Real.norm_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbd _ hp).1
    · rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (((hbd _ hp).2 j).trans (le_abs_self C)) ((U.lead j).le_opNorm _)
        (norm_nonneg _) (abs_nonneg C)

/-- Periodised images of mollified cut-off fields tend to the image of the invariant cut-off. -/
theorem IsInvariantOperator.tendsto_periodise_apply (hR : IsTransport R) (hR' : IsTransport R')
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) (hU : IsInvariantOperator R R' U)
    {u : Space → E} {v : Space → F} (hu : IsSquareIntegrableField R Ω u)
    (hv : IsSquareIntegrableField R' Ω v) (hw : U.IsWeakImage u v) {χ θ : Space → ℝ}
    (hθ : IsTest θ) (hχ : ContDiffOn ℝ ∞ χ upperHalf)
    (hsum : ∀ x ∈ upperHalf, ∑ᶠ γ : Γ, θ (chartMap γ.1 x) = χ x)
    (hχu : IsSquareIntegrableField R Ω fun x => χ x • u x)
    (ht : IsSquareIntegrableField R' Ω (Canon.leibnizImage U χ u v)) {K : Set Space}
    (hK : IsCompact K) (hKu : K ⊆ upperHalf) (hθK : tsupport θ ⊆ K) {w : ℕ → Space → E}
    (hwt : ∀ n, IsTest (w n)) (hwK : ∀ n, tsupport (w n) ⊆ K)
    (hwf : Tendsto (fun n => eLpNorm (w n - fun x => θ x • u x) 2 halfMeasure) atTop (𝓝 0))
    (hUw : Tendsto (fun n => eLpNorm (U.apply (w n) - Canon.leibnizImage U θ u v) 2 halfMeasure)
      atTop (𝓝 0))
    (hmeas : AEStronglyMeasurable (Canon.leibnizImage U θ u v) halfMeasure) :
    Tendsto (fun n => (hR'.memLp_periodise hΩ (U.isTest_apply (hwt n)).1).toLp) atTop
      (𝓝 ht.memLp.toLp) := by
  refine hR'.tendsto_toLp_periodise hΩ hK hKu (w := fun n => U.apply (w n))
    (fun n => (U.isTest_apply (hwt n)).1) (fun n => (U.isTest_apply (hwt n)).2.trans (hwK n))
    hmeas hUw fun ξ hξ => ?_
  set ζ := U.formalAdjoint.apply ξ
  have hζ : IsTest ζ := (U.formalAdjoint.isTest_apply hξ).1
  rw [hR'.inner_toLp_periodise hΩ ht.isInvariantField ht.aestronglyMeasurable ht.memLp hξ]
  have hweak := hw.smul hχ (hu.integrableOn hR hΩ) (hv.integrableOn hR' hΩ) ξ hξ
  have hlim : ∫ x, ⟪Canon.leibnizImage U χ u v x, ξ x⟫ ∂halfMeasure =
      ∫ x, ⟪θ x • u x, periodise R ζ x⟫ ∂halfMeasure :=
    hweak.trans (hu.integral_inner_cutoff hR hΩ hθ hsum hχu hζ).symm
  rw [hlim]
  have h0 : ∀ x ∉ tsupport θ, θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hP := hR.isSquareIntegrableField_periodise hΩ hζ
  have hk := hR.memLp_indicator hΩ hP.isInvariantField hP.aestronglyMeasurable hP.lintegral_lt_top
    hK hKu
  have hf := hu.memLp_smul hR hΩ hθ.hasCompactSupport hθ.tsupport_subset
    hθ.contDiff.continuous.continuousOn h0
  rw [← integral_inner_indicator (K := K) fun x hx => by simp [h0 x fun h => hx (hθK h)]]
  refine (tendsto_integral_inner (fun n => (hwt n).memLp) hf hk hwf).congr fun n => ?_
  rw [integral_inner_indicator fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hwK n h)]
  have hξ0 : ∀ x ∉ tsupport ξ, ξ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hparts := U.formalAdjoint.integral_inner_apply
    ((hR'.contDiffOn_periodise hξ.hasCompactSupport hξ.tsupport_subset hξ0
      hξ.contDiff.contDiffOn).of_le (by simp)) (hwt n)
  rw [U.formalAdjoint_formalAdjoint] at hparts
  calc ∫ x, ⟪w n x, periodise R ζ x⟫ ∂halfMeasure
      = ∫ x, ⟪U.formalAdjoint.apply (periodise R' ξ) x, w n x⟫ ∂halfMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_upperHalf] with x hx
        rw [(hU.formalAdjoint hR hR').apply_periodise hR' hξ hx, real_inner_comm]
    _ = ∫ x, ⟪periodise R' ξ x, U.apply (w n) x⟫ ∂halfMeasure := hparts
    _ = _ := integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)

end

end Canon

end
