/-
Subrepresentations as weight representations, in the proofs and officially.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Subrepresentation
import Canon.Published3.QuantumGroup.SubWeightRep

/-!
# Subrepresentations as weight representations

A weight representation of the proofs is a free module of finite rank, and so they make a
subrepresentation into a weight representation over principal ideal domains.  There it is the
official one, and the inclusions are the same linear map.

## Main results

* `Published3.Links.WeightRep.ofCanon_toRepresentation`: the weight representations agree.
* `Published3.Links.WeightRep.homEquiv_incl`: the inclusions agree.
-/

open CategoryTheory

universe u

namespace Published3.Links.WeightRep

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] {q : Sˣ}
  {V : Canon.WeightRepresentation R q} (U : V.Subrepresentation)

/-- A subrepresentation over a principal ideal domain is officially the same weight
representation. -/
theorem ofCanon_toRepresentation : ofCanon U.toRepresentation = (ofCanonSub U).toWeightRep :=
  rfl

/-- The inclusion of a subrepresentation is officially the same linear map. -/
theorem homEquiv_incl : homEquiv U.incl = (ofCanonSub U).incl :=
  rfl

end Published3.Links.WeightRep
