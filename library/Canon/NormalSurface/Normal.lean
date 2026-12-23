/-
Normal surfaces of a triangulated space and the vector of their normal coordinates.
-/
import Canon.NormalSurface.Basic

/-!
# Normal surfaces and normal coordinates

Let `T` be a triangulation of a space `X`.  A subset `S` of `X` is a normal surface with respect
to `T` when `T.IsNormalSurface S` holds: `S` is a compact surface properly embedded in `X` that
meets every tetrahedron of `T` in finitely many elementary discs, which are curvilinear triangles
and quadrilaterals.  The normal coordinates of `S` record, for each tetrahedron and each of its
seven disc types, the number `T.normalCoord S` of the elementary discs of that type, as a vector
of integers.

## Main definitions

* `NormalSurface.IsNormal T S`: `S` is a normal surface with respect to `T`.
* `NormalSurface.coordinates T S`: the vector of the normal coordinates of `S`.
-/

namespace NormalSurface

variable {X : Type*} [TopologicalSpace X]

/-- The subset `S` of `X` is a normal surface with respect to the triangulation `T` of `X`, in
the sense of `TriangulationB.IsNormalSurface`: `S` is a compact surface properly embedded in `X`,
it lies in the union of the tetrahedra of `T`, and its intersection with each tetrahedron has
finitely many connected components, each of them an elementary disc of that tetrahedron, that is,
a curvilinear triangle or quadrilateral.  The surface is not asked to be connected or orientable,
and it may be empty.

See more: hass-lagarias-pippenger-complexity p.11
See more: hass-lagarias-pippenger-complexity p.11
Convention: topological category, for any space with a finite triangulation (the source has a compact 3-manifold with boundary); simplices and discs are closed; transversality lies in the shape of the elementary discs, images of flat sections under face-preserving homeomorphisms of a tetrahedron. -/
def IsNormal (T : TriangulationB X) (S : Set X) : Prop :=
  T.IsNormalSurface S

/-- The vector of the normal coordinates of the subset `S` with respect to the triangulation `T`:
its entry at a tetrahedron `s` of `T` and a disc type `k` is the integer `T.normalCoord S (s, k)`,
the number of the connected components of the intersection of `S` with `s` that are elementary
discs of type `k`.  No entry is negative.

See more: hass-lagarias-pippenger-complexity p.11
See more: hass-lagarias-pippenger-complexity p.11
Convention: for any subset `S`, an infinite count being 0 (never so for a normal surface); entries are indexed by a tetrahedron and `k < 7`: `k < 4` is the triangle at the vertex of rank `k` (ranks increasing), `k = 4, 5, 6` the quadrilateral separating ranks `0, 1`, `0, 2`, `0, 3` from the others. -/
noncomputable def coordinates (T : TriangulationB X) (S : Set X)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) : ℤ :=
  (T.normalCoord S i : ℤ)

end NormalSurface
