import Canon.Lemmas.SingularHomology.ConvexUnionFinite
import Canon.Lemmas.SingularHomology.FiniteImage
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The homology of a compact manifold is of finite type

The integral singular homology of a compact Hausdorff space with an atlas of charts in a model
with corners, such as a compact manifold with boundary, is finitely generated in every degree
and zero from some degree on.  No smoothness is used.

A compact set inside the domain of one chart has arbitrarily small open neighbourhoods that the
chart identifies with finite unions of balls cut down to the range of the model, and these have
homology of finite type.  The space is a finite union of such compact sets, and the property of
having small neighbourhoods with finitely generated image in homology
(`SingularHomology.IsImageFinite`) passes to finite unions by the Mayer–Vietoris sequence.

## Main results

* `SingularHomology.isImageFinite_of_subset_chart_source`: a compact set in the domain of one
  chart is image finite.
* `SingularHomology.isImageFinite_biUnion`: a finite union of such sets is image finite.
* `AlgebraicTopology.exists_isHomologyFinite_of_compactSpace`: the homology of a compact
  Hausdorff charted space is of finite type.
-/

universe u

open Set Topology AlgebraicTopology

namespace SingularHomology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The extended chart at `x` identifies the part of its domain that it maps into a subset `T`
of its target with `T`. -/
noncomputable def extChartAtHomeomorph (I : ModelWithCorners ℝ E H) (x : M) {T : Set E}
    (hT : T ⊆ (extChartAt I x).target) :
    ↥((extChartAt I x).source ∩ extChartAt I x ⁻¹' T) ≃ₜ ↥T where
  toFun y := ⟨extChartAt I x y, y.2.2⟩
  invFun b := ⟨(extChartAt I x).symm b, (extChartAt I x).map_target (hT b.2), by
    rw [mem_preimage, (extChartAt I x).right_inv (hT b.2)]
    exact b.2⟩
  left_inv y := Subtype.ext ((extChartAt I x).left_inv y.2.1)
  right_inv b := Subtype.ext ((extChartAt I x).right_inv (hT b.2))
  continuous_toFun := ((continuousOn_extChartAt x).comp_continuous continuous_subtype_val
    fun y => y.2.1).subtype_mk _
  continuous_invFun := ((continuousOn_extChartAt_symm x).comp_continuous continuous_subtype_val
    fun b => hT b.2).subtype_mk _

/-- **The chart step.**  A compact set inside the domain of one chart is image finite: each of
its open neighbourhoods contains an open neighbourhood that the chart maps onto a finite union
of balls cut down to the range of the model, which has homology of finite type. -/
theorem isImageFinite_of_subset_chart_source (I : ModelWithCorners ℝ E H) (x : M) {K : Set M}
    (hK : IsCompact K) (hKx : K ⊆ (chartAt H x).source) : IsImageFinite K := by
  refine isImageFinite_of_forall_isHomologyFinite fun U hU hKU => ?_
  set e := extChartAt I x with he
  have hsrc : e.source = (chartAt H x).source := extChartAt_source I x
  set G : Set E := I.symm ⁻¹' ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' U) with hG
  have hGo : IsOpen G :=
    ((chartAt H x).isOpen_inter_preimage_symm hU).preimage I.continuous_symm
  have hGt : ∀ p ∈ G, p ∈ range I → p ∈ e.target ∧ e.symm p ∈ U := fun p hp hpI => by
    refine ⟨?_, ?_⟩
    · rw [he, extChartAt_target]
      exact ⟨hp.1, hpI⟩
    · rw [he, extChartAt_coe_symm]
      exact hp.2
  have hKG : e '' K ⊆ G := by
    rintro _ ⟨y, hy, rfl⟩
    have hys : y ∈ (chartAt H x).source := hKx hy
    refine ⟨?_, ?_⟩
    · rw [he, extChartAt_coe, Function.comp_apply, I.left_inv]
      exact (chartAt H x).map_source hys
    · rw [he, extChartAt_coe, Function.comp_apply, I.left_inv, mem_preimage,
        (chartAt H x).left_inv hys]
      exact hKU hy
  have hL : IsCompact (e '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x).mono (hsrc ▸ hKx))
  choose! r hr0 hrG using fun p (hp : p ∈ G) => Metric.isOpen_iff.1 hGo p hp
  obtain ⟨t, ht, hcover⟩ := hL.elim_nhds_subcover (fun p => Metric.ball p (r p))
    fun p hp => Metric.ball_mem_nhds p (hr0 p (hKG hp))
  set B : Set E := ⋃ i ∈ t, Metric.ball i (r i) ∩ range I with hB
  have hBG : ∀ p ∈ B, p ∈ G ∧ p ∈ range I := fun p hp => by
    obtain ⟨i, hi, hpi, hpI⟩ := mem_iUnion₂.1 hp
    exact ⟨hrG i (hKG (ht i hi)) hpi, hpI⟩
  have hBt : B ⊆ e.target := fun p hp => (hGt p (hBG p hp).1 (hBG p hp).2).1
  refine ⟨e.source ∩ e ⁻¹' B, ?_, ?_, ?_, t.card + 1,
    (isHomologyFinite_biUnion_ball_inter_range I t id r).of_homeomorph
      (extChartAtHomeomorph I x hBt).symm⟩
  · have hpre : e.source ∩ e ⁻¹' B = e.source ∩ e ⁻¹' (⋃ i ∈ t, Metric.ball i (r i)) := by
      ext y
      refine ⟨fun ⟨hy, hyB⟩ => ⟨hy, ?_⟩, fun ⟨hy, hyB⟩ => ⟨hy, ?_⟩⟩
      · obtain ⟨i, hi, hpi, -⟩ := mem_iUnion₂.1 hyB
        exact mem_iUnion₂.2 ⟨i, hi, hpi⟩
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hyB
        exact mem_iUnion₂.2 ⟨i, hi, hpi, extChartAt_target_subset_range x (e.map_source hy)⟩
    rw [hpre]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  · intro y hy
    have hys : y ∈ e.source := hsrc ▸ hKx hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcover (mem_image_of_mem e hy))
    exact ⟨hys, mem_iUnion₂.2 ⟨i, hi, hyi, extChartAt_target_subset_range x (e.map_source hys)⟩⟩
  · rintro y ⟨hys, hyB⟩
    have h := (hGt _ (hBG _ hyB).1 (hBG _ hyB).2).2
    rwa [e.left_inv hys] at h

/-- A finite union of compact sets, each inside the domain of one chart, is image finite. -/
theorem isImageFinite_biUnion [T2Space M] (I : ModelWithCorners ℝ E H) (K : M → Set M)
    (hK : ∀ x, IsCompact (K x)) (hKx : ∀ x, K x ⊆ (chartAt H x).source) (s : Finset M) :
    IsImageFinite (⋃ x ∈ s, K x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (⋃ x ∈ (∅ : Finset M), K x) = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 hy
      exact Finset.notMem_empty x hx
    rw [he]
    exact isImageFinite_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    have hs : IsCompact (⋃ x ∈ s, K x) := s.isCompact_biUnion fun x _ => hK x
    exact IsImageFinite.union (hK a) hs (isImageFinite_of_subset_chart_source I a (hK a) (hKx a))
      ih (isImageFinite_of_subset_chart_source I a ((hK a).inter_right hs.isClosed)
        (inter_subset_left.trans (hKx a)))

end SingularHomology

namespace AlgebraicTopology

/-- **The homology of a compact manifold is of finite type.**  Let `M` be a compact Hausdorff
space with an atlas of charts in a model with corners on a real normed space, for instance a
compact manifold with boundary.  Then the integral singular homology of `M` is finitely
generated in every degree and zero from some degree on. -/
theorem exists_isHomologyFinite_of_compactSpace {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] :
    ∃ n, IsHomologyFinite M n := by
  choose K hK hxK hKx using fun x : M =>
    exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun x => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxK x⟩
  have hcov : (⋃ x ∈ t, K x) = univ :=
    eq_univ_of_univ_subset (ht.trans (iUnion₂_mono fun x _ => interior_subset))
  refine SingularHomology.exists_isHomologyFinite_of_isImageFinite_univ ?_
  rw [← hcov]
  exact SingularHomology.isImageFinite_biUnion I K hK hKx t

end AlgebraicTopology
