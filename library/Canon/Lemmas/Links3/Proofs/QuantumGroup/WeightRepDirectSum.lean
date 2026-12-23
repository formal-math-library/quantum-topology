/-
Direct sums of weight representations, in the proofs and officially.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.DirectSum
import Canon.Published3.QuantumGroup.WeightRepDirectSum

/-!
# Direct sums of weight representations

The proofs take the direct sum of a finite family of weight representations on the product of the
modules.  It is isomorphic to the official direct sum by the map that takes a vector to the family
of its components, and under this isomorphism the inclusions of the summands and the projections to
them are the official ones.

## Main definitions

* `Published3.Links.WeightRepDirectSum.directSumIso`: the isomorphism.

## Main results

* `Published3.Links.WeightRepDirectSum.directSumIso_apply`: it keeps the components.
* `Published3.Links.WeightRepDirectSum.directSumIncl_comp`: the inclusions correspond.
* `Published3.Links.WeightRepDirectSum.comp_piProj`: the projections correspond.
-/

open CategoryTheory

universe u

noncomputable section

namespace Published3.Links.WeightRepDirectSum

open Published3.Links.WeightRep Published3.QuantumGroup.WeightRep

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} {ι : Type} [Finite ι]
  (P : ι → Canon.WeightRepresentation R q)

/-- The official direct sum of a finite family of weight representations is the direct sum of the
proofs. -/
def directSumIso : directSum (fun j => ofCanon (P j)) ≅
    ofCanon (Canon.WeightRepresentation.piRep P) :=
  letI := Fintype.ofFinite ι
  let e := DirectSum.linearEquivFunOnFintype S ι fun j => (P j).space
  { hom := ⟨e.toLinearMap, fun _ => rfl, fun _ => rfl, fun x v hv =>
      (Canon.WeightRepresentation.mem_piRep_weightSpace P).2 ((mem_weight_directSum _ x v).1 hv)⟩
    inv := ⟨e.symm.toLinearMap,
      fun i => LinearMap.ext fun v => e.symm_apply_eq.2
        (congrArg ((Canon.WeightRepresentation.piRep P).E i) (e.apply_symm_apply v)).symm,
      fun i => LinearMap.ext fun v => e.symm_apply_eq.2
        (congrArg ((Canon.WeightRepresentation.piRep P).F i) (e.apply_symm_apply v)).symm,
      fun x v hv => (mem_weight_directSum _ x _).2
        ((Canon.WeightRepresentation.mem_piRep_weightSpace P).1
          ((e.apply_symm_apply v).symm ▸ hv))⟩
    hom_inv_id := Subtype.ext (LinearMap.ext e.symm_apply_apply)
    inv_hom_id := Subtype.ext (LinearMap.ext e.apply_symm_apply) }

/-- **Direct sums.** The isomorphism keeps the components of a vector. -/
theorem directSumIso_apply (v : DirectSum ι fun j => (P j).space) (j : ι) :
    ((directSumIso P).hom.1 v : ∀ j, (P j).space) j = v j :=
  rfl

/-- **Inclusions of the summands.** The official ones are those of the proofs. -/
theorem directSumIncl_comp [DecidableEq ι] (j : ι) :
    directSumIncl (fun j => ofCanon (P j)) j ≫ (directSumIso P).hom =
      homEquiv (Canon.WeightRepresentation.piIncl P j) :=
  rfl

/-- **Projections to the summands.** The official ones are those of the proofs. -/
theorem comp_piProj (j : ι) :
    (directSumIso P).hom ≫ homEquiv (Canon.WeightRepresentation.piProj P j) =
      directSumProj (fun j => ofCanon (P j)) j :=
  rfl

end Published3.Links.WeightRepDirectSum
