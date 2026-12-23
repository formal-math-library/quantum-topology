/-
Boundary-parallel surfaces in 3-manifolds.
-/
import Canon.TopManifold.Boundary
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.Basic

/-!
# Boundary-parallel surfaces

A surface in a 3-manifold `M` is a subset `S : Set M` of a topological space, and the boundary
of `M` is the set `TopManifold.boundary 3 M` of its boundary points.

## Main definitions

* `Manifold3.IsBoundaryParallelRel B S`: `S` is parallel into the subset `B`: there is an embedded
  product region `S × [0,1]` in `M` that starts at `S` and ends in `B`, and whose side over
  `S ∩ B` stays in `B`.
* `Manifold3.IsBoundaryParallel S`: `S` is parallel into the boundary of `M`.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A subset `S` of a space `M` is *parallel into* the subset `B` if there is a topological
embedding `h : S × [0,1] → M` of a product region with `h (s, 0) = s` for all `s`, whose far end
`h (S × {1})` lies in `B`, and whose side `h ((S ∩ B) × [0,1])` lies in `B` as well. -/
def IsBoundaryParallelRel (B S : Set M) : Prop :=
  ∃ h : S × unitInterval → M, Topology.IsEmbedding h ∧ (∀ s : S, h (s, 0) = s) ∧
    (∀ s : S, h (s, 1) ∈ B) ∧ ∀ s : S, (s : M) ∈ B → ∀ t, h (s, t) ∈ B

/-- A subset `S` of a space `M` (a surface in a 3-manifold) is *boundary-parallel* if it is
parallel into the boundary `∂M` of `M`: there is a topological embedding `h : S × [0,1] → M` of a
product region with `h (s, 0) = s` for all `s`, whose far end `h (S × {1})` lies in `∂M`, and
whose side `h ((S ∩ ∂M) × [0,1])` lies in `∂M` as well.  A properly embedded smooth compact surface
in a compact smooth 3-manifold is boundary-parallel if and only if it can be isotoped into the
boundary of `M`, by a smooth isotopy that keeps its boundary in `∂M`:
`Manifold3.isBoundaryParallel_range_iff_exists_isotopy`.

For a closed surface `S` in the interior this says that `S` and a part of `∂M` cobound an
embedded copy of `S × [0,1]`; for a properly embedded surface with boundary, such as a disc, the
region is swept by pushing `S` into `∂M` while its boundary slides inside `∂M`.

See more: purcell-hyperbolic-knot-theory p.163
Convention: "isotoped into the boundary" is read as an embedded product region leading from S into the boundary of M, in which the points of S on the boundary stay on it; surfaces are properly embedded as in the source; a subset of the boundary is parallel only if the boundary holds a product region over it. -/
def IsBoundaryParallel (S : Set M) : Prop :=
  IsBoundaryParallelRel (TopManifold.boundary 3 M) S

end Manifold3
