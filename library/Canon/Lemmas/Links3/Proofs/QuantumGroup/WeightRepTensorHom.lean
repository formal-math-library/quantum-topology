import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Published3.QuantumGroup.WeightRepTensor

/-!
# Tensor products of morphisms of weight representations in the proofs and officially

The tensor product of two morphisms and the associativity isomorphisms of the weight
representations of the proofs are those of the official monoidal category: the same linear maps on
the same tensor products of modules.

## Main results

* `tensorHom_ofCanon`: the tensor product of two morphisms.
* `associator_ofCanon`: the associativity isomorphisms.
-/

open CategoryTheory

universe u

namespace Published3.Links.WeightRepTensorHom

open Published3.QuantumGroup Published3.Links.WeightRep

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- **The tensor product of two morphisms.** -/
theorem tensorHom_ofCanon {V V' W W' : Canon.WeightRepresentation R q} (f : V ⟶ V')
    (g : W ⟶ W') :
    (WeightRep.monoidalCategory.tensorHom (homEquiv f) (homEquiv g)).1 =
      (Canon.WeightRepresentation.tensorHom f g).toLinearMap :=
  rfl

/-- **The associativity isomorphisms.** -/
theorem associator_ofCanon (V W U : Canon.WeightRepresentation R q) :
    (WeightRep.monoidalCategory.associator (ofCanon V) (ofCanon W) (ofCanon U)).hom.1 =
        (V.associator W U).hom.toLinearMap ∧
      (WeightRep.monoidalCategory.associator (ofCanon V) (ofCanon W) (ofCanon U)).inv.1 =
        (V.associator W U).inv.toLinearMap :=
  ⟨rfl, rfl⟩

end Published3.Links.WeightRepTensorHom
