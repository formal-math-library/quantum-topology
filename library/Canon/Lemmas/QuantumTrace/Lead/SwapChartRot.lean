/-
Two boundary points of a smooth triangle on one boundary component lie on the side `0` of a
rotated triangulation.
-/
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.Surface.IdealRealization.RotatedSmooth

/-!
# Rotating a triangle so that a boundary component is the side `0`

Let a smooth ideal triangulation of an oriented surface have one face, whose three sides lie on
three different edges, so that the surface is a triangle.  Its boundary components are the three
sides.  Two boundary points on one component therefore lie on one side, and after rotating the
triangulation this side is the side `0` of the face.

## Main statements

* `Skein.exists_isSmooth_mem_edgeSet_side_zero`: two boundary points of a smooth triangle on one
  boundary component lie on the side `0` of the face for a smooth triangulation of the same
  surface with the same face.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- Two boundary points of a smooth triangle on one boundary component lie on the side `0` of
the face for a smooth triangulation of the same surface with the same face: the triangulation
rotated so that the side through the two points becomes the side `0`. -/
theorem exists_isSmooth_mem_edgeSet_side_zero [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) {x y : S}
    (hx : x ∈ (𝓡∂ 2).boundary S)
    (hxy : connectedComponentIn ((𝓡∂ 2).boundary S) x =
      connectedComponentIn ((𝓡∂ 2).boundary S) y) :
    ∃ lam' : Surface.IdealTriangulation S F E, lam'.IsSmooth (𝓡∂ 2) o ∧
      Function.Injective (lam'.side f) ∧ x ∈ lam'.edgeSet (lam'.side f 0) ∧
      y ∈ lam'.edgeSet (lam'.side f 0) := by
  obtain ⟨e, -, hxe⟩ := (Surface.IdealTriangulation.mem_boundary_iff (T := lam)).1 hx
  obtain ⟨f', k, rfl⟩ := lam.side_surjective e
  obtain rfl := Subsingleton.elim f f'
  have hcomp := Surface.IdealTriangulation.connectedComponentIn_boundary_eq
    (lam.isBoundaryEdge_side_of_injective f hf k) hxe
  have hy : y ∈ (𝓡∂ 2).boundary S := by
    rw [← connectedComponentIn_nonempty_iff, ← hxy]
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hye : y ∈ lam.edgeSet (lam.side f k) := by
    rw [← hcomp, hxy]
    exact mem_connectedComponentIn hy
  have hrot : ∀ T : Surface.IdealTriangulation S F E, Function.Injective (T.side f) →
      Function.Injective (T.rotated.side f) := fun T hT a b hab => add_right_cancel (hT hab)
  fin_cases k
  · exact ⟨lam, hlam, hf, hxe, hye⟩
  · refine ⟨lam.rotated, hlam.rotated, hrot lam hf, ?_, ?_⟩
    · rw [Surface.IdealTriangulation.rotated_edgeSet]
      exact hxe
    · rw [Surface.IdealTriangulation.rotated_edgeSet]
      exact hye
  · refine ⟨lam.rotated.rotated, hlam.rotated.rotated, hrot _ (hrot lam hf), ?_, ?_⟩
    · rw [Surface.IdealTriangulation.rotated_edgeSet, Surface.IdealTriangulation.rotated_edgeSet]
      exact hxe
    · rw [Surface.IdealTriangulation.rotated_edgeSet, Surface.IdealTriangulation.rotated_edgeSet]
      exact hye

end Skein
