/-
Triangulated compact 3-manifolds given by partial gluings.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Triangulations of compact 3-manifolds

An algorithm receives a triangulated compact 3-manifold, with or without boundary, as tetrahedra
some of whose faces are glued in pairs; the faces left free make up the boundary.  Not every such
gluing gives a manifold: an edge may be glued to itself reversed, or a vertex may have a link that
is neither a sphere nor a disc.

## Main definitions

* `NormalSurfaces.IsCompactManifoldTriangulation G`: the gluing triangulates a compact
  3-manifold.
-/

namespace NormalSurfaces

/-- The gluing `G` of tetrahedra along some of their faces is a triangulation of a compact
3-manifold, possibly with boundary: the glued space is compact, Hausdorff and has an atlas of
charts in the closed half-space, whose bounding plane holds the boundary points.  Every point then
has a neighbourhood homeomorphic to an open subset of the half-space, so free faces are allowed.

See more: standard textbooks
Convention: generalised triangulations: faces are glued by affine maps, two faces of one tetrahedron may be glued and faces may be left free; manifolds are topological and need not be connected or orientable. -/
def IsCompactManifoldTriangulation {n : ℕ} (G : PartialGluing n) : Prop :=
  CompactSpace G.space ∧ T2Space G.space ∧
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) G.space)

end NormalSurfaces
