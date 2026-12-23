/-
Surfaces with charts in the plane as surfaces with charts in the half-plane.
-/
import Canon.Lemmas.Manifold.ComposedCharts
import Canon.Manifold.IBundle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts of a surface in the half-plane

A surface without boundary has charts in the plane.  Followed by the embedding
`(x, y) ↦ (exp x, y)` of the plane as the open half-plane, they are charts in the closed half-plane,
the model of surfaces with boundary.  The two smooth structures are the same.

## Main definitions

* `Manifold.toHalfPlane`: the embedding of the plane.
* `Manifold.halfPlaneCharts`: the charts in the half-plane.

## Main results

* `Manifold.isManifold_halfPlaneCharts`: the charts in the half-plane form a smooth atlas.
* `Manifold.contMDiff_id_halfPlaneCharts`, `Manifold.contMDiff_halfPlaneCharts_id`: the identity is
  a diffeomorphism between the two structures.
* `Manifold.IsIBundleWithZeroSection.halfPlaneCharts`: a bundle of intervals over a surface is one
  for the charts in the half-plane.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The plane as the open half-plane: the map `(x, y) ↦ (exp x, y)`. -/
def toHalfPlane (v : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[Real.exp v.1, v.2], by simpa using (Real.exp_pos v.1).le⟩

/-- The inverse of the embedding of the plane as the open half-plane. -/
def ofHalfPlane (z : EuclideanHalfSpace 2) : ℝ × ℝ :=
  (Real.log (z.1 0), z.1 1)

/-- The inverse of the embedding of the plane, on the plane. -/
theorem ofHalfPlane_toHalfPlane (v : ℝ × ℝ) : ofHalfPlane (toHalfPlane v) = v := by
  simp [ofHalfPlane, toHalfPlane]

/-- The inverse of the embedding of the plane, on the open half-plane. -/
theorem toHalfPlane_ofHalfPlane {z : EuclideanHalfSpace 2} (hz : 0 < z.1 0) :
    toHalfPlane (ofHalfPlane z) = z := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [ofHalfPlane, toHalfPlane, Real.exp_log hz]

/-- The image of the plane is the open half-plane. -/
theorem range_toHalfPlane : range toHalfPlane = {z | 0 < z.1 0} := by
  ext z
  refine ⟨?_, fun hz => ⟨_, toHalfPlane_ofHalfPlane hz⟩⟩
  rintro ⟨v, rfl⟩
  simpa [toHalfPlane] using Real.exp_pos v.1

/-- The embedding of the plane as the open half-plane is smooth. -/
theorem contMDiff_toHalfPlane : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ toHalfPlane := by
  have h : ContDiff ℝ ∞ fun v : ℝ × ℝ => (!₂[Real.exp v.1, v.2] : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
  have hr (v : ℝ × ℝ) : !₂[Real.exp v.1, v.2] ∈ range (𝓡∂ 2) := ⟨toHalfPlane v, rfl⟩
  refine ((𝓡∂ 2).contMDiffOn_symm.comp_contMDiff h.contMDiff hr).congr fun v => ?_
  exact ((𝓡∂ 2).left_inv (toHalfPlane v)).symm

/-- The inverse of the embedding of the plane is smooth on the open half-plane. -/
theorem contMDiffOn_ofHalfPlane :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ ofHalfPlane {z | 0 < z.1 0} := by
  have h : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => (Real.log (x 0), x 1))
      {x | 0 < x 0} :=
    (ContDiffOn.log (by fun_prop) fun x hx => ne_of_gt hx).prodMk (by fun_prop)
  exact h.contMDiffOn.comp (𝓡∂ 2).contMDiff.contMDiffOn fun z hz => hz

/-- The plane is an open part of the half-plane. -/
theorem isOpenEmbedding_toHalfPlane : IsOpenEmbedding toHalfPlane := by
  refine .of_continuous_injective_isOpenMap contMDiff_toHalfPlane.continuous
    (Function.LeftInverse.injective ofHalfPlane_toHalfPlane) fun U hU => ?_
  have ho : IsOpen {z : EuclideanHalfSpace 2 | 0 < z.1 0} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  have h : toHalfPlane '' U = {z | 0 < z.1 0} ∩ ofHalfPlane ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨range_toHalfPlane.le ⟨v, rfl⟩, by rwa [mem_preimage, ofHalfPlane_toHalfPlane]⟩
    · exact fun ⟨hz, hzU⟩ => ⟨_, hzU, toHalfPlane_ofHalfPlane hz⟩
  rw [h]
  exact contMDiffOn_ofHalfPlane.continuousOn.isOpen_inter_preimage ho hU

/-! ### Surfaces -/

/-- The plane with its chart in the half-plane. -/
@[reducible] private def planeCharts : ChartedSpace (EuclideanHalfSpace 2) (ℝ × ℝ) :=
  isOpenEmbedding_toHalfPlane.singletonChartedSpace

section Plane

attribute [local instance] planeCharts

/-- The identity of the plane is smooth to the chart in the half-plane. -/
theorem contMDiff_id_plane : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (id : ℝ × ℝ → ℝ × ℝ) := by
  have h := (contMDiffOn_isOpenEmbedding_symm (I := 𝓡∂ 2) (n := ∞)
    isOpenEmbedding_toHalfPlane).comp_contMDiff contMDiff_toHalfPlane fun v => mem_range_self v
  exact h.congr fun v => ((isOpenEmbedding_toHalfPlane.toOpenPartialHomeomorph _).left_inv
    (mem_univ v)).symm

/-- The identity of the plane is smooth from the chart in the half-plane. -/
theorem contMDiff_plane_id : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (id : ℝ × ℝ → ℝ × ℝ) := by
  have h := contMDiffOn_ofHalfPlane.comp_contMDiff
    (contMDiff_isOpenEmbedding (I := 𝓡∂ 2) (n := ∞) isOpenEmbedding_toHalfPlane)
    fun v => range_toHalfPlane.le ⟨v, rfl⟩
  exact h.congr fun v => (ofHalfPlane_toHalfPlane v).symm

end Plane

variable (P : Type*) [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P]

/-- The charts of a surface in the half-plane: its charts in the plane, followed by the embedding
of the plane as the open half-plane. -/
@[reducible] def halfPlaneCharts : ChartedSpace (EuclideanHalfSpace 2) P :=
  letI := planeCharts
  ChartedSpace.comp (EuclideanHalfSpace 2) (ℝ × ℝ) P

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ P]

attribute [local instance] planeCharts in
/-- The changes of the charts in the plane are smooth. -/
private theorem contMDiffOn_change : ∀ e ∈ atlas (ℝ × ℝ) P, ∀ e' ∈ atlas (ℝ × ℝ) P,
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := fun e he e' he' => by
  have h := contMDiffOn_of_mem_contDiffGroupoid
    (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, ℝ × ℝ)) he he')
  exact contMDiff_id_plane.comp_contMDiffOn (h.comp contMDiff_plane_id.contMDiffOn fun _ hx => hx)

/-- The charts in the half-plane form a smooth atlas. -/
theorem isManifold_halfPlaneCharts : letI := halfPlaneCharts P; IsManifold (𝓡∂ 2) ∞ P :=
  let _ := planeCharts
  have : IsManifold (𝓡∂ 2) ∞ (ℝ × ℝ) := isOpenEmbedding_toHalfPlane.isManifold_singleton
  isManifold_comp (contMDiffOn_change P)

/-- The identity is smooth from the charts in the plane to those in the half-plane. -/
theorem contMDiff_id_halfPlaneCharts :
    letI := halfPlaneCharts P; ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (id : P → P) := by
  let _ := planeCharts
  have : IsManifold (𝓡∂ 2) ∞ (ℝ × ℝ) := isOpenEmbedding_toHalfPlane.isManifold_singleton
  let _ := halfPlaneCharts P
  intro x
  let e := chartAt (ℝ × ℝ) x
  have hx : x ∈ e.source := mem_chart_source (ℝ × ℝ) x
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ e x :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      (e.open_source.mem_nhds hx)
  have h2 := (contMDiffOn_symm_of_mem_atlas_comp (contMDiffOn_change P)
    (chart_mem_atlas (ℝ × ℝ) x)).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  refine (h2.comp x ((contMDiff_id_plane _).comp x h1)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy using (e.left_inv hy).symm

/-- The identity is smooth from the charts in the half-plane to those in the plane. -/
theorem contMDiff_halfPlaneCharts_id :
    letI := halfPlaneCharts P; ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (id : P → P) := by
  let _ := planeCharts
  have : IsManifold (𝓡∂ 2) ∞ (ℝ × ℝ) := isOpenEmbedding_toHalfPlane.isManifold_singleton
  let _ := halfPlaneCharts P
  intro x
  let e := chartAt (ℝ × ℝ) x
  have hx : x ∈ e.source := mem_chart_source (ℝ × ℝ) x
  have h1 := (contMDiffOn_of_mem_atlas_comp (contMDiffOn_change P)
    (chart_mem_atlas (ℝ × ℝ) x)).contMDiffAt (e.open_source.mem_nhds hx)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ e.symm (e x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  refine (h2.comp x ((contMDiff_plane_id _).comp x h1)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy using (e.left_inv hy).symm

variable {P}

/-- A bundle of intervals over a surface is one for the charts of the surface in the half-plane. -/
theorem IsIBundleWithZeroSection.halfPlaneCharts {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {p : M → P} {s : P → M}
    (h : IsIBundleWithZeroSection I 𝓘(ℝ, ℝ × ℝ) p s) :
    letI := Manifold.halfPlaneCharts P; IsIBundleWithZeroSection I (𝓡∂ 2) p s := by
  let _ := Manifold.halfPlaneCharts P
  intro b
  obtain ⟨e, hb, he, he', hs⟩ := h b
  refine ⟨e, hb, ?_, ?_, hs⟩
  · exact ((contMDiff_id_halfPlaneCharts P).prodMap contMDiff_id).comp_contMDiffOn he
  · exact he'.comp ((contMDiff_halfPlaneCharts_id P).prodMap contMDiff_id).contMDiffOn
      fun _ hx => hx

end Manifold
