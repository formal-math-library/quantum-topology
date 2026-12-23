/-
Boundary-incompressible surfaces in 3-manifolds.
-/
import Canon.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Path

/-!
# Boundary-incompressible surfaces

A surface in a 3-manifold `M` is a subset `S : Set M` of a topological space.  The boundary of
`M` is the set `TopManifold.boundary 3 M` of its boundary points, and the boundary of `S` is the
set `TopManifold.boundary 2 S` of the boundary points of the space `S`.  An arc of `S` is a
topological embedding of the interval `[0,1]` into `S` whose two end points are boundary points
of `S`.

## Main definitions

* `Manifold3.IsBoundaryIncompressible S`: every arc of `S` that can be moved into `∂M` inside
  `M`, its end points staying in `∂M`, can be moved into `∂S` inside `S`, its end points staying
  in `∂S`.
* `Manifold3.IsBoundaryIncompressibleRel B S`: a form with fixed end points, for all paths of `S`
  with end points in `B`, with one subset `B` of `M` in place of both boundaries; for a properly
  embedded surface and `B = ∂M` it implies boundary-incompressibility.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A subset `S` of a space `M` is *incompressible relative to* the subset `B` if every path `α`
in `S` whose two end points lie in `B`, and which is homotopic in `M`, with fixed end points, to a
path lying in `B`, is homotopic in `S`, with fixed end points, to a path lying in `S ∩ B`. -/
def IsBoundaryIncompressibleRel (B S : Set M) : Prop :=
  ∀ (x y : S) (α : Path x y), (x : M) ∈ B → (y : M) ∈ B →
    (∃ β : Path (x : M) (y : M), Set.range β ⊆ B ∧
      (α.map continuous_subtype_val).Homotopic β) →
    ∃ β' : Path x y, (∀ t, (β' t : M) ∈ B) ∧ α.Homotopic β'

/-- A subset `S` of a space `M` (a surface in a 3-manifold) is *boundary-incompressible*
(`∂`-incompressible) if every simple arc `α` of `S` with both end points on the boundary `∂S` of
`S` that can be moved in `M` into the boundary `∂M` of `M`, by a homotopy during which its end
points stay in `∂M`, can be moved in `S` into `∂S`, by a homotopy during which its end points
stay in `∂S`.

In detail: `α` is a topological embedding of the interval `[0,1]` into `S` with `α 0` and `α 1`
in `∂S`; a homotopy of `α` in `M` is a continuous map `H` of the square `[0,1] × [0,1]` into `M`
with `H (t, 0) = α t`; it moves `α` into `∂M` if `H (t, 1)` lies in `∂M` for all `t`, and the end
points stay in `∂M` if `H (0, s)` and `H (1, s)` lie in `∂M` for all `s`.  The homotopy in `S` is
a continuous map of the square into `S`, read in the same way with `∂S` in place of `∂M`.

See more: thurston-gt3m-notes p.82; thurston-gt3m-notes p.82
Convention: an arc is a topological embedding of the unit interval in S with both end points on ∂S; its interior may meet ∂S, and it need not stay simple during or after a homotopy. Outside the source's domain: S is any subset of a space M, ∂S, ∂M are the boundary points as 2-, 3-manifolds, ∂S ⊂ ∂M not asked. -/
def IsBoundaryIncompressible (S : Set M) : Prop :=
  ∀ α : C(unitInterval, S), Topology.IsEmbedding α →
    α 0 ∈ TopManifold.boundary 2 S → α 1 ∈ TopManifold.boundary 2 S →
    (∃ H : C(unitInterval × unitInterval, M), (∀ t, H (t, 0) = α t) ∧
      (∀ t, H (t, 1) ∈ TopManifold.boundary 3 M) ∧
      ∀ s, H (0, s) ∈ TopManifold.boundary 3 M ∧ H (1, s) ∈ TopManifold.boundary 3 M) →
    ∃ H' : C(unitInterval × unitInterval, S), (∀ t, H' (t, 0) = α t) ∧
      (∀ t, H' (t, 1) ∈ TopManifold.boundary 2 S) ∧
      ∀ s, H' (0, s) ∈ TopManifold.boundary 2 S ∧ H' (1, s) ∈ TopManifold.boundary 2 S

end Manifold3
