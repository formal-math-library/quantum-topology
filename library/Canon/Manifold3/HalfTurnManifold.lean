/-
The orientable flat 3-manifold with holonomy group ℤ/2, as a property of a topological space.
-/
import Canon.Topology.MappingClassGroup.SignatureCocycle

/-!
# The half-turn manifold

The closed orientable flat 3-manifold with holonomy group `ℤ/2` is the mapping torus of the map
`-id` of the 2-torus.

## Main definition

* `Manifold3.IsHalfTurnManifold X`: the space `X` is this manifold.
-/

namespace Manifold3

/-- The topological space `X` is the **half-turn manifold**, the closed orientable flat 3-manifold
with holonomy group `ℤ/2`: the mapping torus of the map `-id` of the 2-torus.

See more: standard textbooks
Convention: the manifold is fixed up to homeomorphism, so this is a property of a topological space; the 2-torus is `S¹ × S¹`, on which `-id` is the inversion. -/
def IsHalfTurnManifold (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)))

end Manifold3
