import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Braided
import Canon.Published3.QuantumGroup.WeightRepAction

/-!
# The exchange of the generators on weight representations

The proofs on braidings of weight representations twist a weight representation by the exchange of
the generators `E_i` and `F_i`, `Canon.WeightRepresentation.exchanged`.  This is the official
twist.
-/

universe u

namespace Published3.Links.WeightRep

open RootDatum

/-- **Exchanged generators.** The weight representation with exchanged generators is the official
one. -/
theorem ofCanon_exchanged {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I}
    {R : Canon.RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}
    (V : Canon.WeightRepresentation R q) :
    ofCanon (Canon.WeightRepresentation.exchanged V) =
      Published3.QuantumGroup.WeightRep.exchange (ofCanon V) :=
  rfl

end Published3.Links.WeightRep
