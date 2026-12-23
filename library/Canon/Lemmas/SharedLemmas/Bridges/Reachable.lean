import Canon.Cluster.MutationSequence
import Canon.Lemmas.Cluster.Reordering

/-!
# Seeds reached by mutations

The lemmas on quantum seeds say `Cluster.QuantumSeed.Reachable S S'` when a finite chain of
mutations leads from the seed `S` to the seed `S'`. This is the official relation
`Cluster.QuantumSeed.MutationSequenceEquiv`: over every ground ring, in every skew field and for
all exchangeable indices the two are equal.
-/

namespace SharedLemmas

open Cluster

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- **The seeds reached from a quantum seed by mutations are those that a sequence of mutations
relates to it.** -/
theorem reachable_eq_mutationSequenceEquiv :
    @QuantumSeed.Reachable k _ v F _ _ ι _ _ ex = QuantumSeed.MutationSequenceEquiv :=
  rfl

end SharedLemmas
