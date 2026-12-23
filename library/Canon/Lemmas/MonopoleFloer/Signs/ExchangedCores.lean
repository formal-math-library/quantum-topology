/-
Complex structures on the fields over two slices which exchange the fields in their cores.
-/
import Canon.Lemmas.MonopoleFloer.Signs.CarriedSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangeStructure
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldTerms

/-!
# Two slices whose cores are exchanged

Two slices contain the same finite set of cores, for example neighbourhoods of their vortices. The
fields in the cores of the first slice are mixed by an orthogonal matrix and carried to the cores of
the second one. Outside the cores there are complex structures on the fibres. Functions which are
one in the middle of the cores combine these to a complex structure on the fields over both slices.
The linearised monopole equations commute with it up to a term.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores`: the cores of two slices.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.coreTerm`: the map of the fields in the cores.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.coreDefect`: its commutator with the equations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.isExchange`: **the complex structure.**
* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.hasCommutator_coreTerm`,
  `FurtherProofs.MonopoleKnot.SliceDatum.hasCommutator_fieldTerm`: the commutators.
-/

open ContinuousLinearMap (adjoint)
open FarTopology.InstantonClosed (FrameFields)
open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open scoped ContDiff Manifold Matrix Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- Functions with supports in disjoint open sets. -/
private theorem contMDiff_indicator {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {ι : Type*} {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {U : ι → Set Y} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hs : tsupport f ⊆ ⋃ i, U i) (i : ι) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ((U i).indicator f) ∧ tsupport ((U i).indicator f) ⊆ U i := by
  have h1 (y : Y) (hy : y ∉ U i) : (U i).indicator f =ᶠ[𝓝 y] 0 := by
    by_cases h : y ∈ tsupport f
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hs h)
      filter_upwards [(hU j).mem_nhds hj] with z hz
      have h2 : j ≠ i := fun h => hy (h ▸ hj)
      exact indicator_of_notMem (disjoint_left.1 (hd h2) hz) f
    · filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with z hz
      exact indicator_apply_eq_zero.2 fun _ => image_eq_zero_of_notMem_tsupport hz
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · by_cases h : y ∈ U i
    · exact hf.contMDiffAt.congr_of_eventuallyEq
        (((hU i).eventually_mem h).mono fun z hz => indicator_of_mem hz f)
    · exact contMDiffAt_const.congr_of_eventuallyEq (h1 y h)
  · by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (h1 y h) hy

section Adjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem adjoint_eq_of_eq {S S' : E →L[ℝ] F} {T T' : F →L[ℝ] E} (hS : S = S') (hT : T = T')
    (h : adjoint S' = T') : adjoint S = T := hS ▸ hT ▸ h

/-- The adjoints of sums. -/
private theorem adjoint_sum_sum {ι : Type*} [Fintype ι] {S : ι → ι → E →L[ℝ] F}
    {T : ι → ι → F →L[ℝ] E} (h : ∀ k i, adjoint (S k i) = T i k) :
    adjoint (∑ k, ∑ i, S k i) = ∑ i, ∑ k, T i k := by
  simp only [map_sum, h]
  exact Finset.sum_comm

end Adjoint

section Commutators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {R : PathOperator E} {R' : PathOperator F} {β : E →L[ℝ] E}
  {β' : F →L[ℝ] F}

private theorem hasCommutator_of_eq {S S' T T' : E →L[ℝ] F} (hS : S = S') (hT : T = T')
    (h : HasCommutator R R' S' (T' + β' ∘L S' - S' ∘L β)) :
    HasCommutator R R' S (T + β' ∘L S - S ∘L β) := hS ▸ hT ▸ h

private theorem hasCommutator_zero : HasCommutator R R' 0 0 := fun f => by
  have h1 (f : SquarePaths E) : (0 : E →L[ℝ] F).compLpL 2 volume f = 0 := by
    simpa using add_compLpL_apply (0 : E →L[ℝ] F) 0 f
  simp [h1]

private theorem hasCommutator_of_eq_zero {S T : E →L[ℝ] F} (hS : S = 0) (hT : T = 0) :
    HasCommutator R R' S (T + β' ∘L S - S ∘L β) := by
  subst hS hT
  simpa using hasCommutator_zero

private theorem hasCommutator_sum {ι : Type*} (s : Finset ι) {S T : ι → E →L[ℝ] F}
    (h : ∀ i, HasCommutator R R' (S i) (T i)) :
    HasCommutator R R' (∑ i ∈ s, S i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCommutator_zero
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add hs

private theorem hasCommutator_sum_sum {ι : Type*} [Fintype ι] {S T : ι → ι → E →L[ℝ] F}
    (h : ∀ k i, HasCommutator R R' (S k i) (T k i + β' ∘L S k i - S k i ∘L β)) :
    HasCommutator R R' (∑ k, ∑ i, S k i)
      (∑ k, ∑ i, T k i + β' ∘L ∑ k, ∑ i, S k i - (∑ k, ∑ i, S k i) ∘L β) := by
  refine (congrArg (HasCommutator R R' _) ?_).mp
    (hasCommutator_sum Finset.univ fun k => hasCommutator_sum Finset.univ fun i => h k i)
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.finsetSum_comp]

end Commutators

variable {D D' : SliceDatum}

/-- Operators are determined by the smooth fields. -/
private theorem ext_sectionEquiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S T : Completion (SmoothSection D.pairs) →L[ℝ] G}
    (h : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, S (D.sectionEquiv v) =
      T (D.sectionEquiv v)) : S = T :=
  ContinuousLinearMap.ext fun x => Completion.induction_on x (isClosed_eq S.continuous T.continuous)
    fun s => by
      obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective s
      exact h v

/-- Fields of skew maps. -/
private theorem adjoint_fieldTerm {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hKs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hKa : ∀ x p q, ⟪K x p, q⟫ = -⟪p, K x q⟫) : adjoint (D.fieldTerm K) = -D.fieldTerm K := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w v => ?_).symm
  refine Completion.induction_on₂ w v (isClosed_eq (by fun_prop) (by fun_prop)) fun w v => ?_
  obtain ⟨w, rfl⟩ := D.sectionEquiv.surjective w
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  have h1 (v : FrameFields D.isLocalFrameOn SpinorPair) : D.fieldTerm K (D.sectionEquiv v) =
    (D.sectionEquiv (.mk D.isLocalFrameOn (fun x => K x (v x)) (hKs.clm_apply v.contMDiff)) :
      Completion (SmoothSection D.pairs)) := fieldTerm_coe fun _ => rfl
  rw [neg_apply, inner_neg_left, h1, h1, Completion.inner_coe, Completion.inner_coe,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, FrameFields.inner_def,
    FrameFields.inner_def, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => neg_eq_iff_eq_neg.2 (hKa x (w x) (v x)))

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]

/-- The cores `H i` of the slice of `D` and `H' h` of that of `D'` have the same coordinates. The
functions `χ` and `χ'` have their supports in the cores. Where the matrix `B` is not zero, the
frames and these functions agree in the coordinates. -/
structure AreCores (D D' : SliceDatum) (H : ι → OpenPartialHomeomorph X D.Slice)
    (H' : ι → OpenPartialHomeomorph X D'.Slice) (B : Matrix ι ι ℝ) (χ : D.Slice → ℝ)
    (χ' : D'.Slice → ℝ) : Prop where
  source_eq (h i : ι) : (H' h).source = (H i).source
  disjoint : Pairwise fun i j => Disjoint (H i).target (H j).target
  disjoint' : Pairwise fun i j => Disjoint (H' i).target (H' j).target
  isFrameIdentification {h i : ι} (hB : B h i ≠ 0) :
    IsFrameIdentification D'.frame D.frame ((H' h).symm.trans (H i))
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ
  contMDiff' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ'
  tsupport_subset : tsupport χ ⊆ ⋃ i, (H i).target
  tsupport_subset' : tsupport χ' ⊆ ⋃ h, (H' h).target
  apply_eq {h i : ι} (hB : B h i ≠ 0) {p : X} (hp : p ∈ (H i).source) : χ' (H' h p) = χ (H i p)

variable {H : ι → OpenPartialHomeomorph X D.Slice} {H' : ι → OpenPartialHomeomorph X D'.Slice}
  {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ}

namespace AreCores

omit [Fintype ι] in
private theorem symm_trans (H : ι → OpenPartialHomeomorph X D.Slice)
    (H' : ι → OpenPartialHomeomorph X D'.Slice) (h i : ι) :
    ((H' h).symm.trans (H i)).symm = (H i).symm.trans (H' h) := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

omit [Fintype ι] in
theorem symm (h : AreCores D D' H H' B χ χ') : AreCores D' D H' H Bᵀ χ' χ where
  source_eq i j := (h.source_eq j i).symm
  disjoint := h.disjoint'
  disjoint' := h.disjoint
  isFrameIdentification {i j} hB := symm_trans H H' j i ▸ (h.isFrameIdentification hB).symm
  contMDiff := h.contMDiff'
  contMDiff' := h.contMDiff
  tsupport_subset := h.tsupport_subset'
  tsupport_subset' := h.tsupport_subset
  apply_eq {i j} hB _ hp := (h.apply_eq hB (h.source_eq j i ▸ hp)).symm

/-- The part of the function `f` in the set `U`, times the number `b`. -/
def coreField {Y : Type*} (b : ℝ) (U : Set Y) (f : Y → ℝ) (y : Y) :
    SpinorPair →L[ℝ] SpinorPair := (b * U.indicator f y) • .id ℝ SpinorPair

omit [Fintype ι] in
theorem contMDiff_coreField (h : AreCores D D' H H' B χ χ') (b : ℝ) (k : ι) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (coreField b (H' k).target χ') :=
  (contMDiff_const.mul (contMDiff_indicator h.contMDiff' (fun i => (H' i).open_target) h.disjoint'
    h.tsupport_subset' k).1).smul contMDiff_const

omit [Fintype ι] in
theorem tsupport_coreField_subset (h : AreCores D D' H H' B χ χ') (b : ℝ) (k i : ι) :
    tsupport (coreField b (H' k).target χ') ⊆ ((H' k).symm.trans (H i)).source := by
  have h1 : ((H' k).symm.trans (H i)).source = (H' k).target := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ← h.source_eq k i]
    exact inter_eq_left.2 fun y hy => (H' k).map_target hy
  rw [h1]
  refine (closure_mono (Function.support_subset_iff'.2 fun y hy => ?_)).trans (contMDiff_indicator
    h.contMDiff' (fun i => (H' i).open_target) h.disjoint' h.tsupport_subset' k).2
  rw [coreField, Function.notMem_support.1 hy, mul_zero, zero_smul]

open Classical in
/-- The fields in the core `H i` are carried to the core `H' k`. -/
def coreEntry (h : AreCores D D' H H' B χ χ') (k i : ι) :
    Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs) :=
  if hB : B k i ≠ 0 then carryTerm (h.isFrameIdentification hB) (h.contMDiff_coreField (B k i) k)
    (h.tsupport_coreField_subset (B k i) k i) else 0

omit [Fintype ι] in
theorem coreEntry_of_ne (h : AreCores D D' H H' B χ χ') {k i : ι} (hB : B k i ≠ 0) :
    h.coreEntry k i = carryTerm (h.isFrameIdentification hB) (h.contMDiff_coreField (B k i) k)
      (h.tsupport_coreField_subset (B k i) k i) := dif_pos hB

omit [Fintype ι] in
theorem coreEntry_of_eq (h : AreCores D D' H H' B χ χ') {k i : ι} (hB : B k i = 0) :
    h.coreEntry k i = 0 := dif_neg (not_not.2 hB)

/-- **The fields in the cores** are mixed by the matrix `B` and multiplied by `χ'`. -/
def coreTerm (h : AreCores D D' H H' B χ χ') :
    Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs) :=
  ∑ k, ∑ i, h.coreEntry k i

omit [Fintype ι] in
private theorem exists_coreEntry_eq (h : AreCores D D' H H' B χ χ')
    (v : FrameFields D.isLocalFrameOn SpinorPair) (k i : ι) :
    ∃ u : FrameFields D'.isLocalFrameOn SpinorPair, h.coreEntry k i (D.sectionEquiv v) =
      (D'.sectionEquiv u : Completion (SmoothSection D'.pairs)) ∧
        ∀ y, u y = coreField (B k i) (H' k).target χ' y (v (H i ((H' k).symm y))) := by
  by_cases hB : B k i = 0
  · have h2 := congrArg (fun s : SmoothSection D'.pairs => (s : Completion (SmoothSection
      D'.pairs))) (map_zero D'.sectionEquiv)
    rw [h.coreEntry_of_eq hB]
    refine ⟨0, (h2.trans Completion.coe_zero).symm, fun y => ?_⟩
    rw [coreField, hB, zero_mul, zero_smul]
    rfl
  · rw [h.coreEntry_of_ne hB]
    exact ⟨_, carryTerm_coe _ _ _ v, fun y => rfl⟩

/-- The values on the smooth fields, as sums. -/
private theorem exists_coreTerm_eq (h : AreCores D D' H H' B χ χ')
    (v : FrameFields D.isLocalFrameOn SpinorPair) : ∃ w : FrameFields D'.isLocalFrameOn SpinorPair,
      h.coreTerm (D.sectionEquiv v) = (D'.sectionEquiv w : Completion (SmoothSection D'.pairs)) ∧
      ∀ y, w y = ∑ k, ∑ i, coreField (B k i) (H' k).target χ' y (v (H i ((H' k).symm y))) := by
  choose u hu hu' using h.exists_coreEntry_eq v
  let T : FrameFields D'.isLocalFrameOn SpinorPair →ₗ[ℝ] Completion (SmoothSection D'.pairs) :=
    Completion.toComplL.toLinearMap ∘ₗ D'.sectionEquiv.toLinearEquiv.toLinearMap
  have h2 : h.coreTerm (D.sectionEquiv v) = ∑ k, ∑ i, T (u k i) := by
    rw [coreTerm, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ => hu k i
  refine ⟨∑ k, ∑ i, u k i, h2.trans ?_, fun y => ?_⟩
  · simp only [← map_sum]
    rfl
  · let E : FrameFields D'.isLocalFrameOn SpinorPair →+ SpinorPair :=
      ⟨⟨fun u => u y, rfl⟩, fun _ _ => rfl⟩
    exact (map_sum E _ _).trans (Finset.sum_congr rfl fun k _ => (map_sum E _ _).trans
      (Finset.sum_congr rfl fun i _ => hu' k i y))

/-- The values in the cores. -/
private theorem sum_coreField (h : AreCores D D' H H' B χ χ') (v : D.Slice → SpinorPair) (k : ι)
    {p : X} (hp : p ∈ (H' k).source) :
    ∑ l, ∑ i, coreField (B l i) (H' l).target χ' (H' k p) (v (H i ((H' l).symm (H' k p)))) =
      χ' (H' k p) • ∑ i, B k i • v (H i p) := by
  have hk := (H' k).map_source hp
  rw [Finset.sum_eq_single k (fun l _ hl => Finset.sum_eq_zero fun i _ => ?_) (by simp),
    Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [coreField, indicator_of_mem hk, (H' k).left_inv hp, mul_comm, mul_smul]
    rfl
  · rw [coreField, indicator_of_notMem (disjoint_left.1 (h.disjoint' hl.symm) hk), mul_zero,
      zero_smul]
    rfl

omit [Fintype ι] in
/-- Points where `χ'` is not zero are in the cores. -/
private theorem exists_eq_of_ne (h : AreCores D D' H H' B χ χ') {y : D'.Slice} (hy : χ' y ≠ 0) :
    ∃ k, ∃ p ∈ (H' k).source, H' k p = y := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h.tsupport_subset' (subset_tsupport _ hy))
  exact ⟨k, (Set.ext_iff.1 (H' k).image_source_eq_target y).2 hk⟩

/-- The values on the smooth fields. -/
private theorem exists_coreTerm_coe (h : AreCores D D' H H' B χ χ')
    (v : FrameFields D.isLocalFrameOn SpinorPair) : ∃ w : FrameFields D'.isLocalFrameOn SpinorPair,
      h.coreTerm (D.sectionEquiv v) = (D'.sectionEquiv w : Completion (SmoothSection D'.pairs)) ∧
      (∀ k, ∀ p ∈ (H' k).source, w (H' k p) = χ' (H' k p) • ∑ i, B k i • v (H i p)) ∧
      ∀ y, χ' y = 0 → w y = 0 := by
  obtain ⟨w, hw, hw'⟩ := h.exists_coreTerm_eq v
  refine ⟨w, hw, fun k p hp => (hw' _).trans (h.sum_coreField v k hp), fun y hy => (hw' y).trans
    (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_)⟩
  rw [coreField, indicator_apply_eq_zero.2 fun _ => hy, mul_zero, zero_smul]
  rfl

/-- **The values on the smooth fields.** -/
theorem coreTerm_coe (h : AreCores D D' H H' B χ χ') {v : FrameFields D.isLocalFrameOn SpinorPair}
    {w : FrameFields D'.isLocalFrameOn SpinorPair}
    (hw : ∀ k, ∀ p ∈ (H' k).source, w (H' k p) = χ' (H' k p) • ∑ i, B k i • v (H i p))
    (hw0 : ∀ y, χ' y = 0 → w y = 0) :
    h.coreTerm (D.sectionEquiv v) = (D'.sectionEquiv w : Completion (SmoothSection D'.pairs)) := by
  obtain ⟨u, hu, hu', hu0⟩ := h.exists_coreTerm_coe v
  refine hu.trans (congrArg (fun u => (D'.sectionEquiv u : Completion (SmoothSection D'.pairs)))
    (FarTopology.InstantonClosed.FrameFields.ext' (funext fun y => ?_)))
  by_cases hy : χ' y = 0
  · rw [hw0 y hy, hu0 y hy]
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_eq_of_ne hy
    rw [hw k p hp, hu' k p hp]

omit [Fintype ι] in
private theorem inner_coreField (h : AreCores D D' H H' B χ χ') {k i : ι} (hB : B k i ≠ 0)
    {y : D'.Slice} (hy : y ∈ (H' k).target) (p q : SpinorPair) :
    ⟪coreField (B k i) (H' k).target χ' y p, q⟫ =
      ⟪p, coreField (B k i) (H i).target χ (H i ((H' k).symm y)) q⟫ := by
  have h2 := (H' k).map_target hy
  have h3 := h.apply_eq hB (h.source_eq k i ▸ h2)
  have h4 : H i ((H' k).symm y) ∈ (H i).target := (H i).map_source (h.source_eq k i ▸ h2)
  rw [(H' k).right_inv hy] at h3
  change ⟪(B k i * (H' k).target.indicator χ' y) • p, q⟫ =
    ⟪p, (B k i * (H i).target.indicator χ (H i ((H' k).symm y))) • q⟫
  rw [indicator_of_mem hy, indicator_of_mem h4, h3, real_inner_smul_left, real_inner_smul_right]

omit [Fintype ι] in
private theorem adjoint_coreEntry (h : AreCores D D' H H' B χ χ') (k i : ι) :
    adjoint (h.coreEntry k i) = h.symm.coreEntry i k := by
  by_cases hB : B k i = 0
  · exact adjoint_eq_of_eq (h.coreEntry_of_eq hB) (h.symm.coreEntry_of_eq hB) (map_zero _)
  · exact adjoint_eq_of_eq (h.coreEntry_of_ne hB) (h.symm.coreEntry_of_ne hB)
      (adjoint_carryTerm (h.isFrameIdentification hB) (h.contMDiff_coreField (B k i) k)
        (h.tsupport_coreField_subset (B k i) k i) (h.symm.isFrameIdentification hB)
        (symm_trans H H' k i).symm (h.symm.contMDiff_coreField (B k i) i)
        (h.symm.tsupport_coreField_subset (B k i) i k) fun _ hy => h.inner_coreField hB hy.1)

/-- **The adjoint** exchanges the two slices. -/
theorem adjoint_coreTerm (h : AreCores D D' H H' B χ χ') :
    adjoint h.coreTerm = h.symm.coreTerm := adjoint_sum_sum h.adjoint_coreEntry

variable {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
  {K' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}

/-- Where the structure `K` is not one, the fields are carried to the other slice and back. -/
private theorem comp_self_eq (h : AreCores D D' H H' B χ χ') [DecidableEq ι] (hB : Bᵀ * B = 1)
    (hKs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hK : ∀ x p, K x (K x p) = (χ x ^ 2 - 1) • p) :
    D.fieldTerm K ∘L D.fieldTerm K = h.symm.coreTerm ∘L h.coreTerm - .id ℝ _ := by
  refine ext_sectionEquiv fun v => ?_
  obtain ⟨w, hw, hw', -⟩ := h.exists_coreTerm_coe v
  let v₁ : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ (fun x => K x (v x)) (hKs.clm_apply v.contMDiff)
  let v₂ : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ (fun x => K x (v₁ x)) (hKs.clm_apply v₁.contMDiff)
  let u : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ (fun x => χ x ^ 2 • v x) ((h.contMDiff.pow 2).smul v.contMDiff)
  have h1 : D.fieldTerm K (D.sectionEquiv v) =
    (D.sectionEquiv v₁ : Completion (SmoothSection D.pairs)) := fieldTerm_coe fun _ => rfl
  have h2 : D.fieldTerm K (D.sectionEquiv v₁) =
    (D.sectionEquiv v₂ : Completion (SmoothSection D.pairs)) := fieldTerm_coe fun _ => rfl
  have h3 : h.symm.coreTerm (D'.sectionEquiv w) =
      (D.sectionEquiv u : Completion (SmoothSection D.pairs)) := by
    refine h.symm.coreTerm_coe (fun i p hp => ?_) fun x hx => ?_
    · have h4 (k : ι) : Bᵀ i k • w (H' k p) = χ (H i p) • ∑ l, (Bᵀ i k * B k l) • v (H l p) := by
        by_cases hB : B k i = 0
        · simp [hB]
        · rw [hw' k p (h.source_eq k i ▸ hp), h.apply_eq hB hp, smul_comm, Finset.smul_sum]
          simp only [smul_smul]
      simp only [h4]
      rw [← Finset.smul_sum, Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, hB, Matrix.one_apply]
      simp [u, sq, smul_smul]
    · simp [u, hx]
  have h4 : v₂ = u - v := FarTopology.InstantonClosed.FrameFields.ext' (funext fun x => by
    rw [FrameFields.coe_sub, Pi.sub_apply]
    exact (hK x (v x)).trans (by rw [sub_smul, one_smul]; rfl))
  have h5 : (D.sectionEquiv v₂ : Completion (SmoothSection D.pairs)) =
      D.sectionEquiv u - D.sectionEquiv v := by
    rw [h4, map_sub, Completion.coe_sub]
  exact (congrArg (D.fieldTerm K) h1).trans (h2.trans (h5.trans
    (congrArg (· - (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
      ((congrArg h.symm.coreTerm hw).trans h3).symm)))

/-- The structures `K` and `K'` correspond in the cores. -/
private theorem comp_fieldTerm (h : AreCores D D' H H' B χ χ')
    (hKs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hKs' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K')
    (hKK' : ∀ {k i}, B k i ≠ 0 → ∀ p ∈ (H i).source, χ (H i p) ≠ 0 → K' (H' k p) = -K (H i p)) :
    h.coreTerm ∘L D.fieldTerm K = -(D'.fieldTerm K' ∘L h.coreTerm) := by
  refine ext_sectionEquiv fun v => ?_
  obtain ⟨w, hw, hw', hw0⟩ := h.exists_coreTerm_coe v
  let v₁ : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ (fun x => K x (v x)) (hKs.clm_apply v.contMDiff)
  let w₁ : FrameFields D'.isLocalFrameOn SpinorPair :=
    .mk _ (fun y => K' y (w y)) (hKs'.clm_apply w.contMDiff)
  have h1 : D.fieldTerm K (D.sectionEquiv v) =
    (D.sectionEquiv v₁ : Completion (SmoothSection D.pairs)) := fieldTerm_coe fun _ => rfl
  have h2 : D'.fieldTerm K' (D'.sectionEquiv w) =
    (D'.sectionEquiv w₁ : Completion (SmoothSection D'.pairs)) := fieldTerm_coe fun _ => rfl
  have h3 : h.coreTerm (D.sectionEquiv v₁) =
      (D'.sectionEquiv (-w₁) : Completion (SmoothSection D'.pairs)) := by
    refine h.coreTerm_coe (fun k p hp => ?_) fun y hy => ?_
    · change -K' (H' k p) (w (H' k p)) = _
      rw [hw' k p hp, map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
      by_cases h0 : χ' (H' k p) = 0
      · rw [h0, zero_smul, zero_smul]
      · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        by_cases hB : B k i = 0
        · rw [hB, zero_smul, zero_smul, map_zero, neg_zero]
        · have hp' : p ∈ (H i).source := h.source_eq k i ▸ hp
          rw [hKK' hB p hp' (h.apply_eq hB hp' ▸ h0), map_smul, neg_apply, smul_neg, neg_neg]
          rfl
    · change -K' y (w y) = 0
      rw [hw0 y hy, map_zero, neg_zero]
  have h4 : (D'.sectionEquiv (-w₁) : Completion (SmoothSection D'.pairs)) =
      -(D'.sectionEquiv w₁ : Completion (SmoothSection D'.pairs)) := by
    rw [map_neg, Completion.coe_neg]
  exact (congrArg h.coreTerm h1).trans (h3.trans (h4.trans (congrArg Neg.neg
    ((congrArg (D'.fieldTerm K') hw).trans h2).symm)))

/-- **The structure on pairs.** -/
theorem isExchange (h : AreCores D D' H H' B χ χ') [DecidableEq ι]
    (hB : B ∈ Matrix.orthogonalGroup ι ℝ)
    (hKs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hKs' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K')
    (hK : ∀ x p, K x (K x p) = (χ x ^ 2 - 1) • p)
    (hK' : ∀ y p, K' y (K' y p) = (χ' y ^ 2 - 1) • p)
    (hKa : ∀ x p q, ⟪K x p, q⟫ = -⟪p, K x q⟫) (hKa' : ∀ y p q, ⟪K' y p, q⟫ = -⟪p, K' y q⟫)
    (hKK' : ∀ {k i}, B k i ≠ 0 → ∀ p ∈ (H i).source, χ (H i p) ≠ 0 → K' (H' k p) = -K (H i p)) :
    IsExchange (D.fieldTerm K) (D'.fieldTerm K') h.coreTerm where
  left_comp_self := by
    rw [h.adjoint_coreTerm]
    exact h.comp_self_eq ((Matrix.mem_orthogonalGroup_iff' ι ℝ).1 hB) hKs hK
  right_comp_self := by
    have h1 := h.symm.comp_self_eq ((Matrix.mem_orthogonalGroup_iff ι ℝ).1 hB) hKs' hK'
    rw [h.adjoint_coreTerm]
    exact h1
  comp_left := h.comp_fieldTerm hKs hKs' hKK'
  adjoint_left := adjoint_fieldTerm hKs hKa
  adjoint_right := adjoint_fieldTerm hKs' hKa'

open Classical in
/-- The commutator of the linearised equations with one of the entries. -/
def entryDefect (h : AreCores D D' H H' B χ χ') (k i : ι) :
    Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs) :=
  if hB : B k i ≠ 0 then carryTerm (h.isFrameIdentification hB)
    (contMDiff_carriedDefect (h.isFrameIdentification hB) (h.contMDiff_coreField (B k i) k)
      (h.tsupport_coreField_subset (B k i) k i)) (tsupport_carriedDefect_subset
        (h.tsupport_coreField_subset (B k i) k i)) else 0

omit [Fintype ι] in
theorem entryDefect_of_ne (h : AreCores D D' H H' B χ χ') {k i : ι} (hB : B k i ≠ 0) :
    h.entryDefect k i = carryTerm (h.isFrameIdentification hB)
      (contMDiff_carriedDefect (h.isFrameIdentification hB) (h.contMDiff_coreField (B k i) k)
        (h.tsupport_coreField_subset (B k i) k i)) (tsupport_carriedDefect_subset
          (h.tsupport_coreField_subset (B k i) k i)) := dif_pos hB

omit [Fintype ι] in
theorem entryDefect_of_eq (h : AreCores D D' H H' B χ χ') {k i : ι} (hB : B k i = 0) :
    h.entryDefect k i = 0 := dif_neg (not_not.2 hB)

/-- The commutator of the linearised equations with the fields in the cores. -/
def coreDefect (h : AreCores D D' H H' B χ χ') :
    Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs) :=
  ∑ k, ∑ i, h.entryDefect k i

omit [Fintype ι] in
private theorem hasCommutator_coreEntry (h : AreCores D D' H H' B χ χ') {β : D.ZeroTerm}
    {β' : D'.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hβ' : (D'.line (.const ℝ β')).IsInvertible) (k i : ι) :
    HasCommutator (D.green β) (D'.green β') (h.coreEntry k i)
      (h.entryDefect k i + β' ∘L h.coreEntry k i - h.coreEntry k i ∘L β) := by
  by_cases hB : B k i = 0
  · exact hasCommutator_of_eq_zero (h.coreEntry_of_eq hB) (h.entryDefect_of_eq hB)
  · exact hasCommutator_of_eq (h.coreEntry_of_ne hB) (h.entryDefect_of_ne hB)
      (hasCommutator_green (h.isFrameIdentification hB) (h.contMDiff_coreField (B k i) k)
        (h.tsupport_coreField_subset (B k i) k i) (fun j y p => (map_smul (sliceSymbol j) _ _).symm)
          hβ hβ')

/-- **The commutator** with the fields in the cores. -/
theorem hasCommutator_coreTerm (h : AreCores D D' H H' B χ χ') {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D'.line (.const ℝ β')).IsInvertible) :
    HasCommutator (D.green β) (D'.green β') h.coreTerm
      (h.coreDefect + β' ∘L h.coreTerm - h.coreTerm ∘L β) :=
  hasCommutator_sum_sum (h.hasCommutator_coreEntry hβ hβ')

end AreCores

private theorem isFrameIdentification_refl (D : SliceDatum) :
    IsFrameIdentification D.frame D.frame (.refl D.Slice) := by
  have h := IsFrameIdentification.ofSet (I := 𝓡 3) (e := D.frame) isOpen_univ
  rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h

private theorem carryTerm_refl {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K) :
    carryTerm D.isFrameIdentification_refl hK (subset_univ _) = D.fieldTerm K :=
  ext_sectionEquiv fun v => (carryTerm_coe _ _ _ v).trans (fieldTerm_coe fun _ => rfl).symm

/-- **The commutator** of the linearised equations with a field of linear maps. -/
theorem hasCommutator_fieldTerm {K K₀ : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hKσ : ∀ i y p, K y (sliceSymbol i p) = sliceSymbol i (K y p))
    (hK₀ : ∀ y, K₀ y = D.carriedDefect D (.refl D.Slice) K y) {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) :
    HasCommutator (D.green β) (D.green β) (D.fieldTerm K)
      (D.fieldTerm K₀ + β ∘L D.fieldTerm K - D.fieldTerm K ∘L β) := by
  have h0 : ⇑K₀ = D.carriedDefect D (.refl D.Slice) K := funext hK₀
  have h1 := contMDiff_carriedDefect D.isFrameIdentification_refl hK (subset_univ _)
  exact hasCommutator_of_eq (carryTerm_refl hK).symm
    ((carryTerm_refl (K := K₀) (h0 ▸ h1)).symm.trans (by simp only [h0]))
      (hasCommutator_green D.isFrameIdentification_refl hK (subset_univ _) hKσ hβ hβ)

end FurtherProofs.MonopoleKnot.SliceDatum
