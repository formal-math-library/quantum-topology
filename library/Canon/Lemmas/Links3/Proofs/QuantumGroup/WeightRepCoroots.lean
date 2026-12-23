import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Published3.QuantumGroup.WeightRepRestrict

/-!
# Weight representations with the values on the coroots as weights

`Canon.WeightRepresentation.toWeightLattice` turns a weight representation of any root datum into
one of the weight lattice.  It is the official restriction along the map that sends a weight to its
values on the simple coroots.

## Main result

* `Published3.Links.WeightRepCoroots.ofCanon_toWeightLattice`
-/

open QuantumGroup

universe u

namespace Published3.Links.WeightRepCoroots

open WeightRep RootDatum

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- **Weights by their values on the coroots.** -/
theorem ofCanon_toWeightLattice (V : Canon.WeightRepresentation R q) :
    ofCanon V.toWeightLattice =
      (ofCanon V).restrict (D' := coroot_root D.weightLattice)
        (Canon.WeightRepresentation.corootValues R).toAddMonoidHom
        Canon.WeightRepresentation.corootValues_root fun _ _ => rfl :=
  rfl

end Published3.Links.WeightRepCoroots
