/-
The orientation of the glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Smooth
import Canon.Manifold.Orientation

/-!
# The orientation of the glued space of ideal triangles

The charts of `Surface.IdealRealization side` differ by affine maps with linear part of positive
determinant, so the standard orientation of the plane, read in the charts, is an orientation of
the glued space: `Surface.IdealRealization.orientation`.  In it the sides `0, 1, 2` of every
triangle follow each other counterclockwise.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The standard orientation of the plane, in which `(1, 0), (0, 1)` is a positive basis. -/
def planeOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The change of coordinates from the preferred chart at `x` to the preferred chart at `x₀`,
for `x` in the source of the latter, has at the image of `x` a derivative of positive
determinant. -/
theorem exists_tangentCoordChange_eq [hs : Fact (SideLeTwo side)] {x x₀ : IdealRealization side}
    (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
        tangentCoordChange (𝓡∂ 2) x x₀ x = L := by
  have hxs := mem_chart_source (EuclideanHalfSpace 2) x
  have hv : (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) x x) ∈
      (𝓡∂ 2).symm ⁻¹' ((chartAt (EuclideanHalfSpace 2) x).symm ≫ₕ
        chartAt (EuclideanHalfSpace 2) x₀).source ∩ range (𝓡∂ 2) := by
    refine ⟨?_, mem_range_self _⟩
    rw [mem_preimage, (𝓡∂ 2).left_inv, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source]
    refine ⟨(chartAt (EuclideanHalfSpace 2) x).map_source hxs, ?_⟩
    rw [mem_preimage, (chartAt (EuclideanHalfSpace 2) x).left_inv hxs]
    exact hx
  obtain ⟨φ, hφ, hev⟩ := exists_isPosAffine_transition hs.out (chartAt_mem_atlasSet x)
    (chartAt_mem_atlasSet x₀) hv
  obtain ⟨L, hL, hd⟩ := hφ.hasFDerivAt
  refine ⟨L, hL, ?_⟩
  exact ((hd _).hasFDerivWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin hv.2)).fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hv.2)

/-- The orientation of the glued space of ideal triangles given by its charts: every tangent
space, read in the preferred chart, carries the standard orientation of the plane.  The sides
`0, 1, 2` of every triangle follow each other counterclockwise for it. -/
def orientation [Fact (SideLeTwo side)] :
    Manifold.Orientation (𝓡∂ 2) (IdealRealization side) where
  toFun _ := planeOrientation
  locally_const x₀ := by
    filter_upwards [(chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds
      (mem_chart_source (EuclideanHalfSpace 2) x₀)] with x hx
    obtain ⟨L, hL, hLeq⟩ := exists_tangentCoordChange_eq hx
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.equivOfDetNeZero
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
    have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
        planeOrientation = planeOrientation :=
      (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
    refine ⟨A, fun v => ?_, hA⟩
    rw [hLeq]
    rfl

/-- The orientation of the glued space is the standard orientation of the plane in every
tangent space. -/
theorem orientation_toFun [Fact (SideLeTwo side)] (x : IdealRealization side) :
    (orientation (side := side)).toFun x = planeOrientation :=
  rfl

end IdealRealization

end Surface
