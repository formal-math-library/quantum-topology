import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Mollifier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Square integrable invariant fields

A field on a fundamental domain extends to an invariant field, and pairing an invariant field that
is square integrable on a fundamental domain with a test field is pairing it there with the
periodisation of the test field.

## Main results

* `Canon.IsTransport.domainExtension_ae_eq`
* `Canon.IsTransport.inner_toLp_periodise`
* `Canon.IsTransport.ae_eq_zero_of_forall_integral_inner`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace Filter
open scoped ContDiff Pointwise RealInnerProductSpace

namespace Canon

open UpperHalfSpace3 EquivariantForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {Ω : Set UpperHalfSpace3}
  {R : Γ → Space → E →L[ℝ] E}

open Classical in
/-- The invariant field that agrees almost everywhere on `Ω` with a given field: its value at a
point is carried from the only translate of the point in `Ω`, and is zero without one. -/
def domainExtension (R : Γ → Space → E →L[ℝ] E) (Ω : Set UpperHalfSpace3) (h : UpperHalfSpace3 → E)
    (v : Space) : E :=
  if hv : v ∈ upperHalf ∧ ∃! γ : Γ, euclideanChart.symm (chartMap γ.1 v) ∈ Ω then
    R hv.2.exists.choose⁻¹ (chartMap hv.2.exists.choose.1 v)
      (h (euclideanChart.symm (chartMap hv.2.exists.choose.1 v)))
  else 0

namespace IsTransport

variable (hR : IsTransport R)

omit [FiniteDimensional ℝ E] in
/-- The value of the extension at a point with one translate in the domain. -/
theorem domainExtension_eq {h : UpperHalfSpace3 → E} {v : Space} (hv : v ∈ upperHalf) {γ : Γ}
    (hu : ∀ δ : Γ, euclideanChart.symm (chartMap δ.1 v) ∈ Ω ↔ δ = γ) :
    domainExtension R Ω h v = R γ⁻¹ (chartMap γ.1 v)
      (h (euclideanChart.symm (chartMap γ.1 v))) := by
  have hex : v ∈ upperHalf ∧ ∃! δ : Γ, euclideanChart.symm (chartMap δ.1 v) ∈ Ω :=
    ⟨hv, γ, (hu γ).2 rfl, fun δ hδ => (hu δ).1 hδ⟩
  rw [domainExtension, dif_pos hex, (hu _).1 hex.2.exists.choose_spec]

omit [FiniteDimensional ℝ E] in
include hR in
/-- The extension is invariant. -/
theorem isInvariantField_domainExtension (h : UpperHalfSpace3 → E) :
    IsInvariantField R (domainExtension R Ω h) := by
  intro δ v hv
  have hw := mapsTo_chartMap δ.1 hv
  by_cases hu : ∃! γ : Γ, euclideanChart.symm (chartMap γ.1 v) ∈ Ω
  · obtain ⟨γ, hγ, huniq⟩ := hu
    have h1 : ∀ ε : Γ, euclideanChart.symm (chartMap ε.1 v) ∈ Ω ↔ ε = γ :=
      fun ε => ⟨fun he => huniq ε he, fun he => he ▸ hγ⟩
    have h2 : ∀ ε : Γ, euclideanChart.symm (chartMap ε.1 (chartMap δ.1 v)) ∈ Ω ↔ ε = γ * δ⁻¹ :=
      fun ε => by
        rw [← chartMap_mul, ← Subgroup.coe_mul, h1]
        exact eq_mul_inv_iff_mul_eq.symm
    rw [domainExtension_eq hw h2, domainExtension_eq hv h1, ← chartMap_mul, ← Subgroup.coe_mul,
      inv_mul_cancel_right, mul_inv_rev, inv_inv,
      hR.map_mul δ γ⁻¹ _ (mapsTo_chartMap γ.1 hv), ← chartMap_mul, ← Subgroup.coe_mul,
      inv_mul_cancel, Subgroup.coe_one, chartMap_one hv]
  · rw [domainExtension, domainExtension, dif_neg, dif_neg (fun hc => hu hc.2), map_zero]
    rintro ⟨-, γ, hγ, huniq⟩
    refine hu ⟨γ * δ, ?_, fun ε hε => ?_⟩
    · show euclideanChart.symm (chartMap (γ * δ).1 v) ∈ Ω
      rwa [Subgroup.coe_mul, chartMap_mul]
    · refine mul_inv_eq_iff_eq_mul.1 (huniq _ ?_)
      show euclideanChart.symm (chartMap (ε * δ⁻¹).1 (chartMap δ.1 v)) ∈ Ω
      rwa [← chartMap_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]

omit [FiniteDimensional ℝ E] in
/-- Almost every point has exactly one translate in a fundamental domain. -/
theorem ae_existsUnique [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) :
    ∀ᵐ p ∂hyperbolicMeasure, ∃! γ : Γ, γ • p ∈ Ω := by
  have := countable_of_properlyDiscontinuous Γ
  have hd : ∀ᵐ p ∂hyperbolicMeasure, ∀ γ δ : Γ, γ ≠ δ → ¬ (γ • p ∈ Ω ∧ δ • p ∈ Ω) := by
    refine ae_all_iff.2 fun γ => ae_all_iff.2 fun δ => ?_
    by_cases h : γ = δ
    · exact Eventually.of_forall fun p hne => absurd h hne
    · have hne : γ⁻¹ ≠ δ⁻¹ := fun e => h (inv_injective e)
      refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (hΩ.aedisjoint hne))
      simp only [not_forall, not_not, mem_ofPred_eq] at hp
      exact ⟨mem_inv_smul_set_iff.2 hp.choose_spec.1, mem_inv_smul_set_iff.2 hp.choose_spec.2⟩
  filter_upwards [hΩ.ae_covers, hd] with p ⟨γ, hγ⟩ hp
  exact ⟨γ, hγ, fun δ hδ => by_contra fun hne => hp δ γ hne ⟨hδ, hγ⟩⟩

omit [FiniteDimensional ℝ E] in
include hR in
/-- The extension agrees almost everywhere on the domain. -/
theorem domainExtension_ae_eq [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) (h : UpperHalfSpace3 → E) :
    (fun p => domainExtension R Ω h p.toEuclidean) =ᵐ[hyperbolicMeasure.restrict Ω] h := by
  filter_upwards [ae_restrict_of_ae (ae_existsUnique hΩ), ae_restrict_mem₀ hΩ.nullMeasurableSet]
    with p hp hpΩ
  obtain ⟨γ, hγ, huniq⟩ := hp
  have hone : γ = 1 := (huniq 1 (by show (1 : Γ) • p ∈ Ω; rwa [one_smul])).symm
  subst hone
  rw [domainExtension_eq (toEuclidean_mem_upperHalf p) (γ := 1) fun δ => ?_, inv_one,
    Subgroup.coe_one,
    chartMap_one (toEuclidean_mem_upperHalf p), hR.map_one _ (toEuclidean_mem_upperHalf p),
    euclideanChart_symm_toEuclidean]
  rw [chartMap_toEuclidean, euclideanChart_symm_toEuclidean]
  exact ⟨fun hδ => huniq δ hδ, fun hδ => hδ ▸ hγ⟩

omit [FiniteDimensional ℝ E] in
include hR in
/-- The extension of a measurable field is measurable. -/
theorem aestronglyMeasurable_domainExtension [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {h : UpperHalfSpace3 → E}
    (hh : AEStronglyMeasurable h (hyperbolicMeasure.restrict Ω)) :
    AEStronglyMeasurable (domainExtension R Ω h) halfMeasure := by
  have := countable_of_properlyDiscontinuous Γ
  suffices hp : AEStronglyMeasurable (fun p => domainExtension R Ω h p.toEuclidean)
      hyperbolicMeasure by
    rw [← measurePreserving_toEuclidean.map_eq]
    exact (measurableEmbedding_toEuclidean.aestronglyMeasurable_map_iff).2 hp
  have hcov : hyperbolicMeasure = hyperbolicMeasure.restrict (⋃ γ : Γ, γ⁻¹ • Ω) := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [hΩ.ae_covers] with p ⟨γ, hγ⟩
    exact mem_iUnion.2 ⟨γ, mem_inv_smul_set_iff.2 hγ⟩
  rw [hcov, aestronglyMeasurable_iUnion_iff]
  intro γ
  have hm : MeasurePreserving (γ.1 : UpperHalfSpace3 → UpperHalfSpace3)
      (hyperbolicMeasure.restrict (γ⁻¹ • Ω)) (hyperbolicMeasure.restrict Ω) := by
    rw [show γ⁻¹ • Ω = (γ.1 : UpperHalfSpace3 → UpperHalfSpace3) ⁻¹' Ω from
      (preimage_smul γ Ω).symm]
    exact (measurePreserving_isometryEquiv γ.1).restrict_preimage_emb
      γ.1.toHomeomorph.measurableEmbedding Ω
  have hc : Continuous fun p : UpperHalfSpace3 => R γ⁻¹ (γ.1 p).toEuclidean :=
    (hR.contDiffOn γ⁻¹).continuousOn.comp_continuous
      (continuous_toEuclidean.comp γ.1.continuous) fun p => toEuclidean_mem_upperHalf _
  have hprod : AEStronglyMeasurable (fun p => R γ⁻¹ (γ.1 p).toEuclidean (h (γ.1 p)))
      (hyperbolicMeasure.restrict (γ⁻¹ • Ω)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk (hh.comp_measurePreserving hm))
  refine hprod.congr ?_
  filter_upwards [ae_restrict_of_ae (ae_existsUnique hΩ),
    ae_restrict_mem₀ (hΩ.nullMeasurableSet_smul γ⁻¹)] with p ⟨δ, hδ, huniq⟩ hp
  have hpγ : γ • p ∈ Ω := mem_inv_smul_set_iff.1 hp
  obtain rfl : γ = δ := huniq γ hpγ
  rw [domainExtension_eq (toEuclidean_mem_upperHalf p) (γ := γ) fun ε => ?_, chartMap_toEuclidean,
    euclideanChart_symm_toEuclidean]
  rw [chartMap_toEuclidean, euclideanChart_symm_toEuclidean]
  exact ⟨fun hε => huniq ε hε, fun hε => hε ▸ hpγ⟩

omit [FiniteDimensional ℝ E] in
include hR in
/-- An invariant field square integrable on the domain is square integrable on compact subsets. -/
theorem memLp_indicator [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {u : Space → E} (hu : IsInvariantField R u)
    (hm : AEStronglyMeasurable u halfMeasure)
    (hL : ∫⁻ p in Ω, ‖u p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure < ⊤) {K : Set Space}
    (hK : IsCompact K) (hKu : K ⊆ upperHalf) : MemLp (K.indicator u) 2 halfMeasure := by
  obtain ⟨N, hN⟩ := hR.lintegral_enorm_sq_indicator_le hΩ hK hKu
  refine ⟨hm.indicator hK.measurableSet, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero (by simp)]
  calc ∫⁻ v, ‖K.indicator u v‖ₑ ^ (2 : ENNReal).toReal ∂halfMeasure
      = ∫⁻ v in K, ‖u v‖ₑ ^ 2 ∂halfMeasure := by
        rw [← lintegral_indicator hK.measurableSet]
        exact lintegral_congr fun v => by by_cases h : v ∈ K <;> simp [h]
    _ ≤ _ := hN u hu hm
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hL

/-- A smooth field with compact support is square integrable. -/
theorem _root_.Canon.IsTest.memLp {ξ : Space → E} (hξ : IsTest ξ) : MemLp ξ 2 halfMeasure := by
  refine (memLp_two_iff_integrable_sq_norm hξ.contDiff.continuous.aestronglyMeasurable).2 ?_
  exact integrable_halfMeasure (hξ.contDiff.continuous.norm.pow 2).continuousOn
    ((closure_mono fun v (hv : ‖ξ v‖ ^ 2 ≠ 0) (h0 : ξ v = 0) => hv (by simp [h0])).trans
      hξ.tsupport_subset)
    (hξ.hasCompactSupport.comp_left (g := fun x => ‖x‖ ^ 2) (by simp))

include hR in
/-- The periodisation of a test field is square integrable on the domain. -/
theorem memLp_periodise [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {ξ : Space → E} (hξ : IsTest ξ) :
    MemLp (fun p => periodise R ξ p.toEuclidean) 2 (hyperbolicMeasure.restrict Ω) := by
  have h0 : ∀ v ∉ tsupport ξ, ξ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  obtain ⟨N, hN⟩ := hR.lintegral_periodise_le hΩ hξ.hasCompactSupport hξ.tsupport_subset
  refine ⟨((hR.contDiffOn_periodise hξ.hasCompactSupport hξ.tsupport_subset h0
      hξ.contDiff.contDiffOn).continuousOn.comp_continuous continuous_toEuclidean
      toEuclidean_mem_upperHalf).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero (by simp)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine (hN ξ h0 hξ.contDiff.continuous.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (by simp) ?_)
  have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero (by simp)).1 hξ.memLp.2
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using this

include hR in
/-- An invariant field paired with a test field is paired on the domain with its periodisation. -/
theorem inner_toLp_periodise [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {u : Space → E} (hu : IsInvariantField R u)
    (hm : AEStronglyMeasurable u halfMeasure)
    (hL : MemLp (fun p => u p.toEuclidean) 2 (hyperbolicMeasure.restrict Ω)) {ξ : Space → E}
    (hξ : IsTest ξ) :
    ⟪hL.toLp, (hR.memLp_periodise hΩ hξ).toLp⟫ = ∫ v, ⟪u v, ξ v⟫ ∂halfMeasure := by
  have hfin : ∫⁻ p in Ω, ‖u p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero (by simp)).1 hL.2
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using this
  have hk := hR.memLp_indicator hΩ hu hm hfin hξ.hasCompactSupport hξ.tsupport_subset
  have hint : Integrable (fun v => ⟪u v, ξ v⟫) halfMeasure := by
    refine (L2.integrable_inner (𝕜 := ℝ) hk.toLp hξ.memLp.toLp).congr ?_
    filter_upwards [hk.coeFn_toLp, hξ.memLp.coeFn_toLp] with v h1 h2
    rw [h1, h2]
    by_cases hv : v ∈ tsupport ξ
    · rw [indicator_of_mem hv]
    · simp [image_eq_zero_of_notMem_tsupport hv]
  rw [hR.integral_inner_periodise hΩ hu hξ.hasCompactSupport hξ.tsupport_subset
    (fun v hv => image_eq_zero_of_notMem_tsupport hv) hint, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hL.coeFn_toLp, (hR.memLp_periodise hΩ hξ).coeFn_toLp] with p h1 h2
  rw [h1, h2]

include hR in
/-- An invariant field that pairs to zero with every test field vanishes on the domain. -/
theorem ae_eq_zero_of_forall_integral_inner [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {u : Space → E} (hu : IsInvariantField R u)
    (hm : AEStronglyMeasurable u halfMeasure)
    (hL : ∫⁻ p in Ω, ‖u p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure < ⊤)
    (h : ∀ ξ : Space → E, IsTest ξ → ∫ v, ⟪u v, ξ v⟫ ∂halfMeasure = 0) :
    ∀ᵐ p ∂hyperbolicMeasure.restrict Ω, u p.toEuclidean = 0 := by
  borelize E
  have hloc : LocallyIntegrableOn u upperHalf halfMeasure := by
    refine (locallyIntegrableOn_iff isOpen_upperHalf.isLocallyClosed).2 fun K hKu hK => ?_
    have hk := (memLp_indicator_iff_restrict hK.measurableSet).1
      (hR.memLp_indicator hΩ hu hm hL hK hKu)
    have : IsFiniteMeasure (halfMeasure.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact halfMeasure_lt_top_of_isCompact hK hKu⟩
    exact hk.integrable one_le_two
  have h0 : ∀ᵐ v ∂halfMeasure, v ∈ upperHalf → u v = 0 := by
    refine isOpen_upperHalf.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun g hg hgc hgs => ext_inner_right ℝ fun e => ?_
    have hint : Integrable (fun v => g v • u v) halfMeasure := by
      have hKi := (hloc.integrableOn_compact_subset hgs hgc)
      have := hKi.continuousOn_smul hg.continuous.continuousOn hgc
      exact this.integrable_of_forall_notMem_eq_zero fun v hv => by
        simp [image_eq_zero_of_notMem_tsupport hv]
    have hge : IsTest fun v => g v • e := ⟨hg.smul contDiff_const, hgc.smul_right,
      (closure_mono (Function.support_smul_subset_left _ _)).trans hgs⟩
    rw [inner_zero_left, ← h _ hge, real_inner_comm, ← integral_inner hint e]
    exact integral_congr_ae (ae_of_all _ fun v => by
      simp [real_inner_smul_right, real_inner_comm e])
  refine ae_restrict_of_ae ?_
  rw [← measurePreserving_toEuclidean.map_eq] at h0
  filter_upwards [ae_of_ae_map continuous_toEuclidean.aemeasurable h0] with p hp
  exact hp (toEuclidean_mem_upperHalf p)

end IsTransport

end Canon

end
