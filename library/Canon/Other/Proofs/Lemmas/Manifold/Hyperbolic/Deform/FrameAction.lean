import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ChartMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameOperator
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure
import Mathlib.Algebra.Order.Chebyshev

/-!
# Periodisation of fields on the upper half-space

A properly discontinuous group of isometries acts on fields through a transport of the fibre that
keeps norms. Summing the translates of a field with compact support gives an invariant field, and
the pairing with it unfolds to a pairing over the whole half-space.

## Main results

* `Canon.EquivariantForm.integral_eq_setIntegral_tsum`
* `Canon.IsTransport.integral_inner_periodise`
* `Canon.IsTransport.lintegral_periodise_le`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Canon

open UpperHalfSpace3 EquivariantForm

namespace EquivariantForm

/-- The hyperbolic measure is `dx dy dt / t³` in coordinates. -/
theorem measurePreserving_toEuclidean :
    MeasurePreserving toEuclidean hyperbolicMeasure halfMeasure := by
  refine ⟨continuous_toEuclidean.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply continuous_toEuclidean.measurable hs,
    hyperbolicMeasure_apply (continuous_toEuclidean.measurable hs), image_preimage_eq_inter_range,
    halfMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs, range_toEuclidean]
  rfl

/-- An isometry preserves the measure in coordinates. -/
theorem lintegral_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (f : Space → ENNReal) :
    ∫⁻ v, f (chartMap γ v) ∂halfMeasure = ∫⁻ v, f v ∂halfMeasure := by
  have he := measurableEmbedding_toEuclidean
  rw [← measurePreserving_toEuclidean.lintegral_comp_emb he,
    ← measurePreserving_toEuclidean.lintegral_comp_emb he]
  simp only [chartMap_toEuclidean]
  exact (measurePreserving_isometryEquiv γ).lintegral_comp_emb
    γ.toHomeomorph.measurableEmbedding fun p => f p.toEuclidean

/-- A group of isometries acting properly discontinuously is countable. -/
theorem countable_of_properlyDiscontinuous (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] : Countable Γ := by
  have hc : ∀ n : ℕ, {γ : Γ | dist (γ • (default : UpperHalfSpace3)) default ≤ n}.Finite := fun n =>
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
      (isCompact_singleton (x := (default : UpperHalfSpace3)))
      (isCompact_closedBall (default : UpperHalfSpace3) n)).subset fun γ hγ =>
        ⟨γ • default, ⟨default, rfl, rfl⟩, hγ⟩
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n => (hc n).countable).mono ?_)
  exact fun γ _ => mem_iUnion.2 ⟨⌈dist (γ • (default : UpperHalfSpace3)) default⌉₊,
    show dist _ _ ≤ _ from Nat.le_ceil _⟩

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]

/-- Only finitely many elements carry one compact subset of the half-space to meet another. -/
theorem finite_chartMap_mem {C K : Set Space} (hC : IsCompact C) (hCu : C ⊆ upperHalf)
    (hK : IsCompact K) (hKu : K ⊆ upperHalf) :
    {γ : Γ | ∃ v ∈ C, chartMap γ.1 v ∈ K}.Finite := by
  have hp : ∀ L : Set Space, IsCompact L → L ⊆ upperHalf → IsCompact (toEuclidean ⁻¹' L) :=
    fun L hL hLu => isInducing_toEuclidean.isCompact_iff.2 (by
      rwa [image_preimage_eq_inter_range, inter_eq_left.2 (range_toEuclidean ▸ hLu)])
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (hp C hC hCu)
    (hp K hK hKu)).subset ?_
  rintro γ ⟨v, hv, hvK⟩
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq (hCu hv)
  rw [chartMap_toEuclidean] at hvK
  exact ⟨γ • p, ⟨p, hv, rfl⟩, hvK⟩

/-- A compact set meets each orbit boundedly often. -/
theorem exists_card_chartMap_mem_le {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) :
    ∃ N : ℕ, ∀ v ∈ upperHalf, ∃ s : Finset Γ, s.card ≤ N ∧ ∀ γ : Γ, chartMap γ.1 v ∈ K → γ ∈ s := by
  classical
  set t := (finite_chartMap_mem (Γ := Γ) hK hKu hK hKu).toFinset
  refine ⟨t.card, fun v hv => ?_⟩
  by_cases h : ∃ δ : Γ, chartMap δ.1 v ∈ K
  · obtain ⟨δ, hδ⟩ := h
    refine ⟨t.image (· * δ), Finset.card_image_le, fun γ hγ => ?_⟩
    refine Finset.mem_image.2 ⟨γ * δ⁻¹, (Set.Finite.mem_toFinset _).2 ⟨_, hδ, ?_⟩,
      inv_mul_cancel_right γ δ⟩
    rw [← chartMap_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
    exact hγ
  · exact ⟨∅, Nat.zero_le _, fun γ hγ => absurd ⟨γ, hγ⟩ h⟩

variable {Ω : Set UpperHalfSpace3}

/-- An integral over the half-space unfolds into integrals over a fundamental domain. -/
theorem lintegral_eq_setLIntegral_tsum (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    {f : Space → ENNReal} (hf : AEMeasurable f halfMeasure) :
    ∫⁻ v, f v ∂halfMeasure =
      ∫⁻ p in Ω, ∑' γ : Γ, f (chartMap γ.1 p.toEuclidean) ∂hyperbolicMeasure := by
  have := countable_of_properlyDiscontinuous Γ
  rw [← measurePreserving_toEuclidean.lintegral_comp_emb measurableEmbedding_toEuclidean,
    hΩ.lintegral_eq_tsum'', lintegral_tsum]
  · exact tsum_congr fun γ => lintegral_congr fun p => by
      rw [chartMap_toEuclidean]
      rfl
  · exact fun γ => ((hf.comp_quasiMeasurePreserving
      (measurePreserving_toEuclidean.comp
        (measurePreserving_isometryEquiv γ.1)).quasiMeasurePreserving).congr
      (ae_of_all _ fun p => by rw [Function.comp_apply, Function.comp_apply,
        chartMap_toEuclidean])).restrict

/-- The integral of an integrable function unfolds into integrals over a fundamental domain. -/
theorem integral_eq_setIntegral_tsum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {f : Space → G}
    (hf : Integrable f halfMeasure) :
    ∫ v, f v ∂halfMeasure =
      ∫ p in Ω, ∑' γ : Γ, f (chartMap γ.1 p.toEuclidean) ∂hyperbolicMeasure := by
  have := countable_of_properlyDiscontinuous Γ
  have hm : ∀ γ : Γ, MeasurePreserving (toEuclidean ∘ γ.1) hyperbolicMeasure halfMeasure :=
    fun γ => measurePreserving_toEuclidean.comp (measurePreserving_isometryEquiv γ.1)
  rw [← measurePreserving_toEuclidean.integral_comp measurableEmbedding_toEuclidean,
    hΩ.integral_eq_tsum'' (fun p => f p.toEuclidean)
      ((measurePreserving_toEuclidean.integrable_comp hf.1).2 hf),
    integral_tsum]
  · exact tsum_congr fun γ => integral_congr_ae (ae_of_all _ fun p => by
      simp only [chartMap_toEuclidean]
      rfl)
  · exact fun γ => (((hm γ).integrable_comp hf.1).2 hf).1.restrict.congr
      (ae_of_all _ fun p => by simp [chartMap_toEuclidean])
  · rw [← lintegral_tsum]
    · rw [← lintegral_eq_setLIntegral_tsum hΩ hf.1.enorm]
      exact hf.2.ne
    · exact fun γ => (((hm γ).integrable_comp hf.1).2 hf).1.restrict.enorm.congr
        (ae_of_all _ fun p => by simp [chartMap_toEuclidean])

end EquivariantForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- `R γ v` carries the fibre at `v` to the fibre at the image of `v` under `γ`: it keeps norms,
composes, and depends smoothly on the point. -/
structure IsTransport (R : Γ → Space → E →L[ℝ] E) : Prop where
  norm_map : ∀ γ, ∀ v ∈ upperHalf, ∀ x, ‖R γ v x‖ = ‖x‖
  map_mul : ∀ γ δ, ∀ v ∈ upperHalf, ∀ x, R (γ * δ) v x = R γ (chartMap δ.1 v) (R δ v x)
  map_one : ∀ v ∈ upperHalf, ∀ x, R 1 v x = x
  contDiffOn : ∀ γ, ContDiffOn ℝ ∞ (R γ) upperHalf

/-- A field is carried to itself by the transport. -/
def IsInvariantField (R : Γ → Space → E →L[ℝ] E) (f : Space → E) : Prop :=
  ∀ (γ : Γ), ∀ v ∈ upperHalf, f (chartMap γ.1 v) = R γ v (f v)

/-- The field `f` pulled back by `γ`. -/
def pullField (R : Γ → Space → E →L[ℝ] E) (γ : Γ) (f : Space → E) (v : Space) : E :=
  R γ⁻¹ (chartMap γ.1 v) (f (chartMap γ.1 v))

open Classical in
/-- The sum of all pullbacks of a field. -/
def periodise (R : Γ → Space → E →L[ℝ] E) (f : Space → E) (v : Space) : E :=
  if v ∈ upperHalf then ∑ᶠ γ, pullField R γ f v else 0

/-- The trivial transport of the real line. -/
theorem isTransport_id : IsTransport (fun (_ : Γ) (_ : Space) => ContinuousLinearMap.id ℝ ℝ) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => contDiffOn_const⟩

namespace IsTransport

variable {R : Γ → Space → E →L[ℝ] E} (hR : IsTransport R)

include hR

/-- The transport of the inverse undoes the transport. -/
theorem inv_apply (γ : Γ) {v : Space} (hv : v ∈ upperHalf) (x : E) :
    R γ⁻¹ (chartMap γ.1 v) (R γ v x) = x := by
  rw [← hR.map_mul γ⁻¹ γ v hv, inv_mul_cancel, hR.map_one v hv]

/-- The transport keeps inner products. -/
theorem inner_map (γ : Γ) {v : Space} (hv : v ∈ upperHalf) (x y : E) :
    ⟪R γ v x, R γ v y⟫ = ⟪x, y⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    hR.norm_map γ v hv, hR.norm_map γ v hv, hR.norm_map γ v hv,
    ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]

/-- The norm of a pullback. -/
theorem norm_pullField (γ : Γ) (f : Space → E) {v : Space} (hv : v ∈ upperHalf) :
    ‖pullField R γ f v‖ = ‖f (chartMap γ.1 v)‖ :=
  hR.norm_map _ _ (mapsTo_chartMap γ.1 hv) _

/-- An invariant field is its own pullback. -/
theorem pullField_of_isInvariantField (γ : Γ) {f : Space → E} (hf : IsInvariantField R f)
    {v : Space} (hv : v ∈ upperHalf) : pullField R γ f v = f v := by
  rw [pullField, hf γ v hv, hR.inv_apply γ hv]

/-- The pullback by a product. -/
theorem pullField_chartMap (γ δ : Γ) (f : Space → E) {v : Space} (hv : v ∈ upperHalf) :
    pullField R γ f (chartMap δ.1 v) = R δ v (pullField R (γ * δ) f v) := by
  have hw : chartMap (γ * δ).1 v ∈ upperHalf := mapsTo_chartMap _ hv
  rw [pullField, pullField, ← chartMap_mul, ← Subgroup.coe_mul]
  have h := hR.map_mul δ (γ * δ)⁻¹ _ hw (f (chartMap (γ * δ).1 v))
  rw [mul_inv_rev, mul_inv_cancel_left] at h
  rw [h, ← chartMap_mul, ← Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    inv_mul_cancel, Subgroup.coe_one, chartMap_one hv]

omit hR in
/-- Near a point only finitely many pullbacks of a field with compact support are not zero. -/
theorem eventually_periodise_eq [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {f : Space → E}
    {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) (hf : ∀ v ∉ K, f v = 0) {v : Space}
    (hv : v ∈ upperHalf) :
    ∃ s : Finset Γ, ∀ᶠ w in 𝓝 v, periodise R f w = ∑ γ ∈ s, pullField R γ f w := by
  obtain ⟨C, hC, hCv, hCu⟩ : ∃ C : Set Space, IsCompact C ∧ C ∈ 𝓝 v ∧ C ⊆ upperHalf := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_upperHalf v hv
    exact ⟨Metric.closedBall v (r / 2), isCompact_closedBall _ _,
      Metric.closedBall_mem_nhds _ (half_pos hr),
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  refine ⟨(finite_chartMap_mem (Γ := Γ) hC hCu hK hKu).toFinset, ?_⟩
  filter_upwards [hCv] with w hw
  rw [periodise, if_pos (hCu hw)]
  refine finsum_eq_sum_of_support_subset _ fun γ hγ => ?_
  simp only [Set.Finite.coe_toFinset, mem_ofPred_eq]
  refine ⟨w, hw, by_contra fun h => hγ ?_⟩
  simp [pullField, hf _ h]

omit hR in
/-- The periodisation of a field with compact support at a point is a finite sum. -/
theorem periodise_eq_sum [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {f : Space → E}
    {K : Set Space} (hf : ∀ v ∉ K, f v = 0) {v : Space} (hv : v ∈ upperHalf) {s : Finset Γ}
    (hs : ∀ γ : Γ, chartMap γ.1 v ∈ K → γ ∈ s) :
    periodise R f v = ∑ γ ∈ s, pullField R γ f v := by
  rw [periodise, if_pos hv]
  refine finsum_eq_sum_of_support_subset _ fun γ hγ => ?_
  exact hs γ (by_contra fun h => hγ (by simp [pullField, hf _ h]))

/-- A periodisation is invariant. -/
theorem isInvariantField_periodise [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {f : Space → E}
    {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) (hf : ∀ v ∉ K, f v = 0) :
    IsInvariantField R (periodise R f) := by
  intro δ v hv
  classical
  obtain ⟨s, hs⟩ := eventually_periodise_eq (R := R) hK hKu hf hv
  have hfin := finite_chartMap_mem (Γ := Γ) (isCompact_singleton (x := chartMap δ.1 v))
    (singleton_subset_iff.2 (mapsTo_chartMap δ.1 hv)) hK hKu
  set t := hfin.toFinset with ht
  have ht' : ∀ γ : Γ, chartMap γ.1 (chartMap δ.1 v) ∈ K → γ ∈ t := fun γ hγ =>
    hfin.mem_toFinset.2 ⟨_, rfl, hγ⟩
  rw [periodise_eq_sum hf (mapsTo_chartMap δ.1 hv) ht',
    periodise_eq_sum hf hv (s := t.image (· * δ)) fun γ hγ => Finset.mem_image.2
      ⟨γ * δ⁻¹, ht' _ (by rwa [← chartMap_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]),
        inv_mul_cancel_right γ δ⟩,
    map_sum, Finset.sum_image fun a _ b _ h => mul_right_cancel h]
  exact Finset.sum_congr rfl fun γ _ => hR.pullField_chartMap γ δ f hv

/-- A pullback of a field smooth on the half-space is smooth there. -/
theorem contDiffOn_pullField {n : WithTop ℕ∞} (hn : n ≤ ∞) (γ : Γ) {f : Space → E}
    (hf : ContDiffOn ℝ n f upperHalf) : ContDiffOn ℝ n (pullField R γ f) upperHalf :=
  (((hR.contDiffOn γ⁻¹).of_le hn).comp ((contDiffOn_chartMap γ.1).of_le hn)
    (mapsTo_chartMap γ.1)).clm_apply
      (hf.comp ((contDiffOn_chartMap γ.1).of_le hn) (mapsTo_chartMap γ.1))

/-- A periodisation of a smooth field is smooth. -/
theorem contDiffOn_periodise [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {f : Space → E}
    {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) (hf : ∀ v ∉ K, f v = 0)
    (hf' : ContDiffOn ℝ ∞ f upperHalf) : ContDiffOn ℝ ∞ (periodise R f) upperHalf := by
  intro v hv
  obtain ⟨s, hs⟩ := eventually_periodise_eq (R := R) hK hKu hf hv
  have h : ContDiffOn ℝ ∞ (fun w => ∑ γ ∈ s, pullField R γ f w) upperHalf :=
    ContDiffOn.sum fun γ _ => hR.contDiffOn_pullField le_rfl γ hf'
  exact ((h.contDiffAt (isOpen_upperHalf.mem_nhds hv)).congr_of_eventuallyEq hs).contDiffWithinAt

/-- An invariant field with norm squares summable on a fundamental domain has them summable on
each compact subset, with a bound for the number of translates. -/
theorem lintegral_enorm_sq_indicator_le [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    {Ω : Set UpperHalfSpace3} (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) :
    ∃ N : ℕ, ∀ u : Space → E, IsInvariantField R u →
      AEStronglyMeasurable u halfMeasure →
      ∫⁻ v in K, ‖u v‖ₑ ^ 2 ∂halfMeasure ≤
        N * ∫⁻ p in Ω, ‖u p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure := by
  obtain ⟨N, hN⟩ := exists_card_chartMap_mem_le (Γ := Γ) hK hKu
  refine ⟨N, fun u hu hm => ?_⟩
  rw [← lintegral_indicator hK.measurableSet, lintegral_eq_setLIntegral_tsum hΩ
    ((hm.enorm.pow_const 2).indicator hK.measurableSet), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun p => ?_
  obtain ⟨s, hs, hmem⟩ := hN _ (toEuclidean_mem_upperHalf p)
  rw [tsum_eq_sum (s := s) fun γ hγ => indicator_of_notMem (fun h => hγ (hmem γ h)) _]
  refine (Finset.sum_le_card_nsmul _ _ (‖u p.toEuclidean‖ₑ ^ 2) fun γ _ => ?_).trans ?_
  · refine (indicator_le_self _ _ _).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, hu γ _ (toEuclidean_mem_upperHalf p),
      hR.norm_map γ _ (toEuclidean_mem_upperHalf p)]
  · rw [nsmul_eq_mul]
    gcongr

/-- Periodising is bounded on fields supported in a fixed compact set. -/
theorem lintegral_periodise_le [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    {Ω : Set UpperHalfSpace3} (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) :
    ∃ N : ℕ, ∀ f : Space → E, (∀ v ∉ K, f v = 0) → AEStronglyMeasurable f halfMeasure →
      ∫⁻ p in Ω, ‖periodise R f p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
        N * ∫⁻ v, ‖f v‖ₑ ^ 2 ∂halfMeasure := by
  obtain ⟨N, hN⟩ := exists_card_chartMap_mem_le (Γ := Γ) hK hKu
  refine ⟨N, fun f hf hm => ?_⟩
  rw [lintegral_eq_setLIntegral_tsum hΩ (hm.enorm.pow_const 2),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun p => ?_
  have hv := toEuclidean_mem_upperHalf p
  obtain ⟨s, hs, hmem⟩ := hN _ hv
  rw [periodise_eq_sum hf hv hmem, tsum_eq_sum (s := s) fun γ hγ => by
    simp [hf _ fun h => hγ (hmem γ h)]]
  have h1 : ‖∑ γ ∈ s, pullField R γ f p.toEuclidean‖ ^ 2 ≤
      (N : ℝ) * ∑ γ ∈ s, ‖f (chartMap γ.1 p.toEuclidean)‖ ^ 2 :=
    calc _ ≤ (∑ γ ∈ s, ‖f (chartMap γ.1 p.toEuclidean)‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun γ _ => hR.norm_pullField γ f hv)
      _ ≤ s.card * ∑ γ ∈ s, ‖f (chartMap γ.1 p.toEuclidean)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by gcongr
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity] at h2
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h2

/-- Pairing with a periodisation unfolds. -/
theorem integral_inner_periodise [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    {Ω : Set UpperHalfSpace3} (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    {u f : Space → E} (hu : IsInvariantField R u) {K : Set Space} (hK : IsCompact K)
    (hKu : K ⊆ upperHalf) (hf : ∀ v ∉ K, f v = 0)
    (hint : Integrable (fun v => ⟪u v, f v⟫) halfMeasure) :
    ∫ v, ⟪u v, f v⟫ ∂halfMeasure =
      ∫ p in Ω, ⟪u p.toEuclidean, periodise R f p.toEuclidean⟫ ∂hyperbolicMeasure := by
  rw [integral_eq_setIntegral_tsum hΩ hint]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hv := toEuclidean_mem_upperHalf p
  have hfin := finite_chartMap_mem (Γ := Γ) (isCompact_singleton (x := p.toEuclidean))
    (singleton_subset_iff.2 hv) hK hKu
  have hmem : ∀ γ : Γ, chartMap γ.1 p.toEuclidean ∈ K → γ ∈ hfin.toFinset := fun γ hγ =>
    hfin.mem_toFinset.2 ⟨_, rfl, hγ⟩
  simp only
  rw [periodise_eq_sum hf hv hmem, inner_sum, tsum_eq_sum (s := hfin.toFinset) fun γ hγ => by
    simp [hf _ fun h => hγ (hmem γ h)]]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← hR.inner_map γ⁻¹ (mapsTo_chartMap γ.1 hv), hu γ _ hv, hR.inv_apply γ hv]
  rfl

end IsTransport

end Canon

end
