import Canon.Lemmas.Links3.Proofs.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Parity
import Canon.Published3.QuantumGroup.CentralGrouplike

/-!
# The parity of the weights of a module of quantum `sl₂`

`Canon.LusztigSpecialisation.parityModuleIso` is the automorphism of a module of type 1 of quantum
`sl₂` that multiplies the vectors of weight `m` by `(-1) ^ m`. It is the action of the official
central group-like element of the character of the weights modulo the roots that is `-1` on the odd
weights.

## Main definitions and results

* `Published3.Links.WeightParity.parityCharacter`: the character.
* `Published3.Links.WeightParity.parityModuleIso_eq`: the comparison.
-/

noncomputable section

open QuantumGroup QuantumGroup.CartanDatum Canon.LusztigSpecialisation

namespace Published3.Links.WeightParity

variable (k : Type) [Field k]

/-- The character of the weights of `sl₂` modulo the roots that is `-1` on the odd weights. -/
def parityCharacter :
    AddChar ((Fin 1 → ℤ) ⧸ AddSubgroup.closure (Set.range (typeA 1).simpleRoot)) k :=
  AddChar.toAddMonoidHomEquiv.symm ((Units.coeHom k).toAdditive.comp (QuotientAddGroup.lift _
    ((zmultiplesHom (Additive kˣ) (Additive.ofMul (-1))).comp (Pi.evalAddMonoidHom _ 0))
    ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨i, rfl⟩
      obtain rfl := Subsingleton.elim i 0
      exact neg_one_sq (R := kˣ)))))

/-- The character is `(-1) ^ m` on the weight `m`. -/
theorem parityCharacter_mk (x : Fin 1 → ℤ) : parityCharacter k x = paritySign k x :=
  rfl

variable {k}

/-- A central group-like element multiplies the vectors of weight `x` by the value of the character
at `x`. -/
theorem centralGrouplike_apply {I : Type*} {C : CartanDatum I} {ζ : kˣ} {V : Type*} [AddCommGroup V]
    [Module k V] {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    (φ : AddChar ((I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) k)
    (h : RestrictedUq.IsTypeOne ρ) {x : I → ℤ} {v : V} (hv : v ∈ RestrictedUq.weightSpace ρ x) :
    centralGrouplike φ ρ v = φ x • v := by
  classical
  have hi : DirectSum.IsInternal (RestrictedUq.weightSpace ρ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (RestrictedUq.iSupIndep_weightSpace ρ) h
  have e := (LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hi)).2
    (DirectSum.coeLinearMap_lof (RestrictedUq.weightSpace ρ) x ⟨v, hv⟩).symm
  rw [centralGrouplike, dif_pos hi, LinearMap.comp_apply]
  exact (congrArg _ e).trans (DirectSum.toModule_lof k x _)

variable [CharZero k] {ζ : kˣ}
  {X : Canon.FinDimModule k (Canon.LusztigSpecialisation (typeA 1).toOther ζ)}

/-- **The parity of the weights** is the action of the central group-like element of the character
that is `-1` on the odd weights. -/
theorem parityModuleIso_eq (hX : IsTypeOne (typeA 1).toOther ζ X) :
    (parityModuleIso (X := X) hX).hom.hom.hom.hom =
      centralGrouplike (parityCharacter k) (RestrictedUq.otherRep (typeA 1) ζ X) :=
  ext_weight hX fun x _ hv => (weightScale_apply hX _ hv).trans
    (centralGrouplike_apply (parityCharacter k)
      ((SpecialisationWeights.isTypeOne_iff (typeA 1) ζ X).1 hX)
      (SpecialisationWeights.weightSpace_eq (typeA 1) ζ X x ▸ hv)).symm

end Published3.Links.WeightParity
