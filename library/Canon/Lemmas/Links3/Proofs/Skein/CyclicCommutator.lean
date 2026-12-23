import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Triple
import Canon.Skein.Torus.CyclicCommutator

/-!
# The cyclic commutator relations among three elements

Some proofs say with `Canon.IsSkewCommTriple A a b c` that three elements of an algebra satisfy the
cyclic commutator relations. The official library has the set of these relations, each written as
the element that it sets to zero.
-/

namespace Published3.Links

/-- **The cyclic commutator relations.** Three elements `a`, `b`, `c` of an algebra satisfy
`Canon.IsSkewCommTriple A a b c` exactly when all elements of the official set of relations
`C(a, b, c)` are zero. -/
theorem isSkewCommTriple_iff {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {A : Rˣ}
    {a b c : B} :
    Canon.IsSkewCommTriple A a b c ↔ ∀ x ∈ Skein.cyclicCommutatorRelators A ![a, b, c], x = 0 := by
  rw [Skein.cyclicCommutatorRelators, Set.forall_mem_range, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h => ⟨h.ab_rel, h.bc_rel, h.ca_rel⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Published3.Links
