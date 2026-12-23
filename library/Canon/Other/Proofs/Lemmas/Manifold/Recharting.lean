import Canon.Other.Proofs.Lemmas.Topology.LocalDimension
import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Topologically boundaryless manifolds with any model

A point of a manifold with a Euclidean neighbourhood is an interior point for every
finite-dimensional model. A manifold all of whose points are interior is diffeomorphic to one with
charts in its model vector space, hence in any isomorphic space, on any homeomorphic type.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- A point with a neighbourhood homeomorphic to an open subset of a Euclidean space is an interior
point: near a boundary point of the model the punctured neighbourhood would be contractible. -/
theorem isInteriorPoint_of_mem_manifoldInterior {n : ℕ} {x : M} (hx : x ∈ manifoldInterior n M) :
    I.IsInteriorPoint x := by
  obtain ⟨e, hxe⟩ := hx
  by_contra hni
  let g := extChartAt I x
  have hO : g.target ∩ g.symm ⁻¹' e.source ∈ 𝓝[range I] g x :=
    inter_mem (extChartAt_target_mem_nhdsWithin x) (nhdsWithin_le_nhds
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact e.open_source.mem_nhds hxe)))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hO
  let K : Set E := Metric.ball (g x) ε ∩ range I
  have hgx : g x ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨c, hcB, hcI⟩ : ∃ c, c ∈ Metric.ball (g x) ε ∧ c ∈ interior (range I) :=
    mem_closure_iff.1 (I.range_subset_closure_interior hgx) _ Metric.isOpen_ball
      (Metric.mem_ball_self hε)
  have hne : c ≠ g x := fun h => hni (show g x ∈ interior (range I) from h ▸ hcI)
  have hstar : StarConvex ℝ c (K \ {g x}) := by
    intro y hy a b ha hb hab
    refine ⟨⟨(convex_ball _ _) hcB hy.1.1 ha hb hab,
      I.convex_range (interior_subset hcI) hy.1.2 ha hb hab⟩, fun h => ?_⟩
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      simp only [zero_smul, zero_add, one_smul] at h
      exact hy.2 h
    · exact hni (show g x ∈ interior (range I) from
        (h : a • c + b • y = g x) ▸ I.convex_range.combo_interior_self_mem_interior hcI hy.1.2 ha'
          hb hab)
  have hcon : ContractibleSpace (K \ {g x} : Set E) :=
    hstar.contractibleSpace ⟨c, ⟨hcB, interior_subset hcI⟩, hne⟩
  let A : Set M := g.source ∩ g ⁻¹' Metric.ball (g x) ε
  have hA : A ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  have hAK : ∀ y ∈ A, g y ∈ K := fun y hy =>
    ⟨hy.2, extChartAt_target_subset_range x (g.map_source hy.1)⟩
  have hAs : A ⊆ e.source := fun y hy => by
    have := (hsub (hAK y hy)).2
    rwa [mem_preimage, g.left_inv hy.1] at this
  refine not_contractibleSpace_punctured e hA hAs ?_
  have hK : ∀ y : (K \ {g x} : Set E), g.symm y ∈ A ∧ g.symm y ≠ x := fun y => by
    have ht : (y : E) ∈ g.target := (hsub y.2.1).1
    refine ⟨⟨g.map_target ht, ?_⟩, fun h => y.2.2 ?_⟩
    · rw [mem_preimage, g.right_inv ht]; exact y.2.1.1
    · rw [mem_singleton_iff]
      have := congrArg g h
      rwa [g.right_inv ht] at this
  exact Homeomorph.contractibleSpace (Y := (K \ {g x} : Set E))
    { toFun := fun y => ⟨g y.1, hAK _ y.2.1, fun h =>
        y.2.2 (g.injOn y.2.1.1 (mem_extChartAt_source x) h)⟩
      invFun := fun y => ⟨g.symm y, hK y⟩
      left_inv := fun y => Subtype.ext (g.left_inv (show (y : M) ∈ g.source from y.2.1.1))
      right_inv := fun y => Subtype.ext (g.right_inv (hsub y.2.1).1)
      continuous_toFun := Continuous.subtype_mk ((continuousOn_extChartAt x).comp_continuous
        continuous_subtype_val fun y => y.2.1.1) _
      continuous_invFun := Continuous.subtype_mk ((continuousOn_extChartAt_symm x).comp_continuous
        continuous_subtype_val fun y => (hsub y.2.1).1) _ }

omit [FiniteDimensional ℝ E] in
/-- Charts at interior points have open targets in the model vector space. -/
theorem isOpen_extChartAt_target_inter (x : M) :
    IsOpen ((extChartAt I x).target ∩ interior (range I)) := by
  rw [extChartAt_target, inter_assoc, inter_eq_right.2 interior_subset]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).inter isOpen_interior

variable (I) in
/-- The chart at a point, restricted to what it sends into the interior of the model. -/
def interiorExtChart (x : M) : OpenPartialHomeomorph M E where
  toPartialEquiv :=
    { toFun := extChartAt I x
      invFun := (extChartAt I x).symm
      source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (range I)
      target := (extChartAt I x).target ∩ interior (range I)
      map_source' := fun _ hy => ⟨(extChartAt I x).map_source hy.1, hy.2⟩
      map_target' := fun z hz => ⟨(extChartAt I x).map_target hz.1, by
        rw [mem_preimage, (extChartAt I x).right_inv hz.1]; exact hz.2⟩
      left_inv' := fun _ hy => (extChartAt I x).left_inv hy.1
      right_inv' := fun _ hz => (extChartAt I x).right_inv hz.1 }
  open_source :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_interior
  open_target := isOpen_extChartAt_target_inter x
  continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x).mono inter_subset_left

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {X : Type*} [TopologicalSpace X]

/-- Charts in `E'` for a space `X` homeomorphic to a manifold without boundary points. -/
abbrev rechartedSpace (e : X ≃ₜ M) (h : ∀ x : M, I.IsInteriorPoint x) (L : E ≃L[ℝ] E') :
    ChartedSpace E' X where
  atlas := range fun x =>
    (e.toOpenPartialHomeomorph.trans (interiorExtChart I (e x))).trans
      L.toHomeomorph.toOpenPartialHomeomorph
  chartAt x :=
    (e.toOpenPartialHomeomorph.trans (interiorExtChart I (e x))).trans
      L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by
    refine ⟨⟨mem_univ _, mem_extChartAt_source (e x), h (e x)⟩, mem_univ _⟩
  chart_mem_atlas x := mem_range_self x

variable [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The recharted space is a smooth manifold. -/
theorem isManifold_rechartedSpace (e : X ≃ₜ M) (h : ∀ x : M, I.IsInteriorPoint x)
    (L : E ≃L[ℝ] E') :
    letI := rechartedSpace e h L
    IsManifold 𝓘(ℝ, E') ∞ X := by
  let := rechartedSpace e h L
  refine isManifold_of_contDiffOn 𝓘(ℝ, E') ∞ X ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  have hchange : ContDiffOn ℝ ∞ (extChartAt I (e y) ∘ (extChartAt I (e x)).symm)
      ((extChartAt I (e x)).symm ≫ extChartAt I (e y)).source :=
    contDiffOn_ext_coord_change (n := ∞) (e y) (e x)
  have hmaps : MapsTo (L.symm : E' → E)
      (L.symm ⁻¹' ((extChartAt I (e x)).symm ≫ extChartAt I (e y)).source)
      ((extChartAt I (e x)).symm ≫ extChartAt I (e y)).source := mapsTo_preimage _ _
  have hchange' := (hchange.comp L.symm.contDiff.contDiffOn hmaps).continuousLinearMap_comp
    (L : E →L[ℝ] E')
  refine (hchange'.congr fun z _ => ?_).mono fun z hz => ?_
  · simp [interiorExtChart, Function.comp_def]
  · simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
      inter_univ] at hz
    have h1 := hz.1
    have h2 := hz.2
    simp [interiorExtChart] at h1 h2
    simp
    tauto

omit [FiniteDimensional ℝ E] in
/-- The homeomorphism from the recharted space is smooth with smooth inverse. -/
theorem contMDiff_rechartedSpace (e : X ≃ₜ M) (h : ∀ x : M, I.IsInteriorPoint x)
    (L : E ≃L[ℝ] E') :
    letI := rechartedSpace e h L
    ContMDiff 𝓘(ℝ, E') I ∞ e ∧ ContMDiff I 𝓘(ℝ, E') ∞ e.symm := by
  let := rechartedSpace e h L
  have := isManifold_rechartedSpace e h L
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have hc : chartAt E' x = (e.toOpenPartialHomeomorph.trans (interiorExtChart I (e x))).trans
        L.toHomeomorph.toOpenPartialHomeomorph := rfl
    refine contMDiffAt_iff.2 ⟨e.continuous.continuousAt, ?_⟩
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    refine L.symm.contDiff.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
    simp [hc, interiorExtChart, extChartAt] at hz ⊢
    exact (extChartAt I (e x)).right_inv (x := L.symm z) (by simpa [extChartAt] using hz.1)
  · have hc : chartAt E' (e.symm y) = (e.toOpenPartialHomeomorph.trans
        (interiorExtChart I (e (e.symm y)))).trans L.toHomeomorph.toOpenPartialHomeomorph := rfl
    refine contMDiffAt_iff.2 ⟨e.symm.continuous.continuousAt, ?_⟩
    refine L.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin y] with z hz
      have hr := (extChartAt I y).right_inv hz
      simp [hc, interiorExtChart] at hr ⊢
      exact hr
    · simp [hc, interiorExtChart]

end Canon
