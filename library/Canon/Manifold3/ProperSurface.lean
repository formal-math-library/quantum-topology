/-
Compact surfaces properly embedded in a 3-manifold.
-/
import Canon.TopManifold.Boundary
import Mathlib.Topology.Separation.Hausdorff

/-!
# Properly embedded surfaces

A compact surface `S` with boundary `∂S` in a `3`-manifold `M` with boundary `∂M` is properly
embedded when `S ∩ ∂M = ∂S`.  This is said here in the topological category.  The surface is a
subset `S` of the ambient space `X`; it is a compact surface with boundary when, with the
subspace topology, it is compact and Hausdorff and each of its points has a chart with values in
the closed half-plane.  The boundaries of `X` and of `S` are those of
`TopManifold.boundary`: the points that some chart with values in the closed half-space of
dimension `3`, respectively `2`, sends to the bounding hyperplane.

## Main definition

* `Manifold3.IsProperSurface S`: `S` is a compact surface properly embedded in `X`.
-/

namespace Manifold3

variable {X : Type*} [TopologicalSpace X]

/-- `S` is a compact surface properly embedded in the space `X`, thought of as a `3`-manifold
with boundary: with the subspace topology, the set `S` is compact and Hausdorff, and every point
of `S` has an open neighbourhood in `S` that is homeomorphic to an open subset of the closed
half-plane, so that `S` is a compact surface with boundary; and the points of `S` that lie on the
boundary of `X` are exactly the boundary points of `S`, that is, `S ∩ ∂X = ∂S`.  The surface need
not be connected or orientable, and it may be closed or empty.

See more: hass-lagarias-pippenger-complexity p.9
Convention: topological category, with no piecewise linear or local flatness condition; `∂X` and `∂S` are the boundaries of `X` and `S` as topological manifolds of dimensions 3 and 2; `X` may be any topological space, the source's `X` being a compact 3-manifold with boundary. -/
def IsProperSurface (S : Set X) : Prop :=
  IsCompact S ∧ T2Space ↥S ∧
    (∀ p : ↥S, ∃ φ : OpenPartialHomeomorph ↥S (EuclideanHalfSpace 2), p ∈ φ.source) ∧
    Subtype.val ⁻¹' TopManifold.boundary 3 X = TopManifold.boundary 2 ↥S

end Manifold3
