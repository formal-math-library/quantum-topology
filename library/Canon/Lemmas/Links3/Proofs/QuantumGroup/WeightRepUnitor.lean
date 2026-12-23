import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Published3.QuantumGroup.WeightRepTensor

/-!
# The trivial weight representation in the proofs and officially

The trivial representation of the proofs is the unit object `𝟙` of the official monoidal category.
The unit isomorphisms `𝟙 ⊗ V ≅ V` and `V ⊗ 𝟙 ≅ V` of a weight representation of the proofs are the
official ones: the linear maps `c ⊗ v ↦ c • v` and `v ⊗ c ↦ c • v`.

## Main results

* `ofCanon_unit`: the trivial representation.
* `leftUnitor_ofCanon`, `rightUnitor_ofCanon`: the unit isomorphisms.
-/

open CategoryTheory

universe u

namespace Published3.Links.WeightRepUnitor

open Published3.QuantumGroup WeightRep

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V : Canon.WeightRepresentation R q)

/-- **The trivial representation.** -/
theorem ofCanon_unit : ofCanon (Canon.WeightRepresentation.unit R q) =
    WeightRep.trivial (RootDatum.coroot_root R) S q :=
  rfl

/-- **The left unit isomorphism** `𝟙 ⊗ V ≅ V`. -/
theorem leftUnitor_ofCanon :
    (monoidalCategory.leftUnitor (ofCanon V)).hom.1 = V.leftUnitor.hom.toLinearMap ∧
      (monoidalCategory.leftUnitor (ofCanon V)).inv.1 = V.leftUnitor.inv.toLinearMap :=
  ⟨rfl, rfl⟩

/-- **The right unit isomorphism** `V ⊗ 𝟙 ≅ V`. -/
theorem rightUnitor_ofCanon :
    (monoidalCategory.rightUnitor (ofCanon V)).hom.1 = V.rightUnitor.hom.toLinearMap ∧
      (monoidalCategory.rightUnitor (ofCanon V)).inv.1 = V.rightUnitor.inv.toLinearMap :=
  ⟨rfl, rfl⟩

end Published3.Links.WeightRepUnitor
