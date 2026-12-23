import Canon.Lemmas.Port.Topology.LocalDimension
import Canon.Lemmas.Port.Manifold.Topological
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

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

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

end Port
