import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Punctured surfaces

A punctured surface is a compact oriented surface, possibly with boundary, together with a finite
set of its points, the punctures, such that every connected component of the boundary contains a
puncture.
-/

open scoped Manifold
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A punctured surface `(S, P)`: a compact oriented surface `S`, possibly with boundary, with a
finite set `P` of its points, the punctures, such that every connected component of the boundary
of `S` contains at least one puncture.  Punctures may lie in the interior of `S` (the inner
punctures) or on its boundary, and `P` may be empty when `S` is closed.

The surface is a compact Hausdorff manifold `S` modelled on `I`, of class `C¹`, whose model
vector space has dimension two (`finrank_eq`), with the orientation `orientation`; its boundary is
`I.boundary S`, and the connected component of a boundary point `x` in the boundary is
`connectedComponentIn (I.boundary S) x`.

See more: korinman-stated-skein-survey p.3
See more: korinman-unicity-reduced-stated p.1
See more: costantino-le-stated-skein p.10 -/
structure PuncturedSurface (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S] [T2Space S] where
  /-- The surface has dimension two. -/
  finrank_eq : finrank ℝ E = 2
  /-- The orientation of the surface. -/
  orientation : Orientation I S
  /-- The finite set `P` of punctures. -/
  punctures : Finset S
  /-- Every connected component of the boundary contains a puncture. -/
  exists_mem_connectedComponentIn : ∀ x ∈ I.boundary S,
    ∃ p ∈ punctures, p ∈ connectedComponentIn (I.boundary S) x

end Manifold
