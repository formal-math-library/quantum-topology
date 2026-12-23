import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepDual
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralBraiding.WeightPivotal
import Canon.Published3.QuantumGroup.WeightRepPivotal

/-!
# The pivotal structures of weight representations in the proofs and officially

A character of the weight lattice with the value `q_i ^ 2` on the simple roots gives isomorphisms
from the weight representations to their double duals, and a pivotal structure.  On the weight
representations of the proofs, whose modules are free of finite rank, they are the official ones.

## Main results

* `Published3.Links.WeightRepPivotal.bidualIso_ofCanon`: the isomorphisms.
* `Published3.Links.WeightRepPivotal.pivotalOfCharacter_ofCanon`: the pivotal structures.
-/

noncomputable section

universe u

open CategoryTheory

namespace Published3.Links.WeightRepPivotal

open RootDatum WeightRep Published3.QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- A weight representation of the proofs as an official one that is finitely generated and
projective. -/
def ofCanonFree (V : Canon.WeightRepresentation R q) : ProjectiveWeightRep (coroot_root R) S q :=
  ⟨ofCanon V, V.finite, haveI := V.free; inferInstanceAs (Module.Projective S V.space)⟩

/-- The required value at a simple root is `q_i ^ 2`. -/
theorem KValue_root_self (i : I) :
    Canon.WeightRepresentation.KValue R q i (R.root i) = q ^ (2 * (cartanDatum D).d i) := by
  rw [Canon.WeightRepresentation.KValue_root, D.a_self, mul_comm, pow_mul]
  rfl

variable {χ : AddChar X Sˣ}
  (hχ : ∀ i, χ (R.root i) = Canon.WeightRepresentation.KValue R q i (R.root i))

/-- **The isomorphisms with the double duals** are the same linear maps. -/
theorem bidualIso_ofCanon (V : Canon.WeightRepresentation R q) :
    (ProjectiveWeightRep.bidualIso χ (fun i => (hχ i).trans (KValue_root_self i))
      (ofCanonFree V)).hom.hom.1 =
      (Canon.WeightRepresentation.bidualIso χ.map_add_eq_mul hχ V).hom.toLinearMap := by
  refine V.ext_weight fun μ v hv => LinearMap.ext fun φ : Module.Dual S V.space => ?_
  refine Eq.trans ?_ (Canon.WeightRepresentation.bidualIso_apply χ.map_add_eq_mul hχ V hv φ).symm
  exact (congrArg φ ((ofCanon V).characterAction_apply χ hv)).trans (φ.map_smul _ v)

/-- **The pivotal structures** consist of the same linear maps. -/
theorem pivotalOfCharacter_ofCanon (V : Canon.WeightRepresentation R q) :
    ((ProjectiveWeightRep.pivotalOfCharacter χ (fun i => (hχ i).trans (KValue_root_self i))
      ).pivotalIso (ofCanonFree V)).hom.hom.1 =
      ((Canon.WeightRepresentation.pivotalOfCharacter R q χ.map_add_eq_mul hχ).pivotalIso
        V).hom.toLinearMap :=
  bidualIso_ofCanon hχ V

end Published3.Links.WeightRepPivotal
