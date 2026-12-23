/-
Extension of scalars of weight representations, in the proofs and officially.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BaseChange
import Canon.Published3.QuantumGroup.WeightRepBaseChange

/-!
# Extension of scalars of weight representations

The extension of scalars of a weight representation of the proofs is the official one, and so is the
extension of a morphism.

## Main results

* `Published3.Links.WeightRep.ofCanon_baseChange`
* `Published3.Links.WeightRep.homEquiv_mapBaseChange`
-/

universe u

namespace Published3.Links.WeightRep

open Published3.QuantumGroup RootDatum

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (T : Type u) [CommRing T] [Algebra S T]

/-- **Extension of scalars** of a weight representation. -/
theorem ofCanon_baseChange (V : Canon.WeightRepresentation R q) :
    ofCanon (V.baseChange T) = (ofCanon V).baseChange T :=
  rfl

/-- **Extension of scalars** of a morphism of weight representations. -/
theorem homEquiv_mapBaseChange {V W : Canon.WeightRepresentation R q} (f : V ⟶ W) :
    homEquiv (Canon.WeightRepresentation.mapBaseChange T f) =
      (WeightRep.extendScalars T).map (homEquiv f) :=
  rfl

end Published3.Links.WeightRep
