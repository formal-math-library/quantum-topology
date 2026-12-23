import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Invariants
import Canon.Published3.QuantumGroup.WeightRepInvariantHom

/-!
# Invariant vectors in the proofs and officially

The invariant vectors of a weight representation of the proofs are those of the official one with
the same module and operators, and each of them gives the same morphism out of the trivial
representation.

## Main results

* `invariants_ofCanon`, `mem_invariants_ofCanon_iff`: the invariant vectors.
* `invariantsEquivHom_ofCanon`: their morphisms.
-/

open CategoryTheory

universe u

namespace Published3.Links.WeightRepInvariants

open Published3.QuantumGroup WeightRep

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V : Canon.WeightRepresentation R q)

/-- **The invariant vectors** form the same submodule. -/
theorem invariants_ofCanon : (ofCanon V).invariants = V.invariants :=
  rfl

/-- **Being invariant** is being an element of the official submodule. -/
theorem mem_invariants_ofCanon_iff {x : V.space} :
    x ∈ (ofCanon V).invariants ↔ V.IsInvariant x :=
  WeightRep.mem_invariants

/-- **The morphism out of the trivial representation** of an invariant vector. -/
theorem invariantsEquivHom_ofCanon {x : V.space} (hx : V.IsInvariant x) :
    (ofCanon V).invariantsEquivHom ⟨x, (mem_invariants_ofCanon_iff V).2 hx⟩ =
      homEquiv (V.invariantHom hx) :=
  rfl

end Published3.Links.WeightRepInvariants
