/-
Atoroidal 3-manifolds, in the homotopy-theoretic sense.
-/
import Canon.TopManifold.Boundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# Atoroidal 3-manifolds

The torus is `Circle × Circle`.  The boundary of a space `X` is its intrinsic boundary as a
3-manifold, `TopManifold.boundary 3 X`.

## Main definition

* `Manifold3.IsAtoroidal X`: every torus mapped into `X` injectively on fundamental groups can be
  homotoped into the boundary of `X`.
-/

namespace Manifold3

/-- The space `X` is **atoroidal**: whenever a continuous map `f` from the torus to `X` induces
injective homomorphisms on fundamental groups, `f` is homotopic to some map all of whose values
lie in the boundary of `X` as a 3-manifold.

The map `f` is arbitrary: it need not be an embedding.  The homotopy is free, it need not fix a
base point.  A space whose fundamental groups contain no free abelian group of rank two is
atoroidal, and so is the product of a torus and a closed interval; the three-torus is not.

See more: afw-3-manifold-groups p.9
Convention: the homotopy-theoretic notion, for singular tori; stated for every topological space, the source's being 3-manifolds, with the intrinsic boundary `TopManifold.boundary 3 X`; injectivity is asked at every base point of the torus. -/
def IsAtoroidal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : C(Circle × Circle, X), (∀ p, Function.Injective (FundamentalGroup.map f p)) →
    ∃ g : C(Circle × Circle, X), f.Homotopic g ∧ ∀ p, g p ∈ TopManifold.boundary 3 X

end Manifold3
