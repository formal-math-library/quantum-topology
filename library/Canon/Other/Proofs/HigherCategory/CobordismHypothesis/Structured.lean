import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Universal spaces of topological groups

The space `EG` used to describe `G`-structures and homotopy fixed points.
-/

open CategoryTheory Limits Set

namespace Canon

/-- A space with an action of a topological group `G` is a universal `G`-space, a model
of `EG`, when it is weakly contractible and is the total space of a principal `G`-bundle over a CW
complex: each point has an invariant open neighbourhood equivariantly homeomorphic to `G × V`, with
`G` acting by left translation on the first factor, and the orbit space is a CW complex.


-/
structure IsUniversalSpace (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [MulAction G E] : Prop where
  /-- The total space is weakly contractible. -/
  weaklyContractible : IsWeakEquivalence (terminal.from (TopCat.toSSet.obj (TopCat.of E)))
  /-- The action is free and locally trivial. -/
  locallyTrivial : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
    ∃ (V : Type) (_ : TopologicalSpace V) (e : U ≃ₜ G × V),
      ∀ (g : G) (y : U) (hy : g • (y : E) ∈ U),
        e ⟨g • (y : E), hy⟩ = (g * (e y).1, (e y).2)
  /-- The orbit space is a CW complex. -/
  orbitSpace : T2Space (MulAction.orbitRel.Quotient G E) ∧
    Nonempty (Topology.CWComplex (univ : Set (MulAction.orbitRel.Quotient G E)))

end Canon
