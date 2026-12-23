/-
Triangulations of a closed surface which restrict to a smooth ideal triangulation of the
complement of the vertices.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Surface.IdealTriangulation.Smooth
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth triangulations of a closed surface

A triangulation of a closed surface by closed triangles, with vertex set `V`
(`Surface.PuncturedIdealTriangulation`), restricts to an ideal triangulation of the complement of
the vertices.  On an oriented smooth surface the natural compatibility is that this restriction
is a smooth ideal triangulation for the restricted smooth structure and orientation.  This file
records the two triangulations together with the facts which tie them to one another.

## Main definitions

* `Surface.IsSmoothClosedTriangulation o T lam`: the ideal triangulation `lam` of the open subset
  `U` is the restriction of the triangulation `T` of the surface to the complement `U` of its
  vertices, and it is smooth for the restriction of the orientation `o`.
-/

open scoped Manifold ContDiff
open TopologicalSpace

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- A triangulation `T` of the surface `S` by closed triangles, with vertex set `V`, together
with an ideal triangulation `lam` of an open subset `U`, such that `U` is the complement of the
vertices, the two triangulations have the same labelling of the sides and the same
characteristic maps on the triangles without their corners, and `lam` is smooth for the
restriction to `U` of the orientation `o` of `S`. -/
structure IsSmoothClosedTriangulation (o : Manifold.Orientation (𝓡∂ 2) S) {V : Set S}
    (T : PuncturedIdealTriangulation S V F E) {U : Opens S} (lam : IdealTriangulation U F E) :
    Prop where
  /-- The open subset is the complement of the vertices. -/
  coe_eq : (U : Set S) = Vᶜ
  /-- The two triangulations label the sides of the triangles in the same way. -/
  side_eq : lam.side = T.side
  /-- The characteristic maps agree on the triangles without their corners. -/
  faceMap_eq : ∀ (f : F) (x : idealTriangle), (lam.faceMap f x : S) = T.faceMap f (toSimplex x)
  /-- The ideal triangulation is smooth for the restricted orientation. -/
  isSmooth : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)

end Surface
