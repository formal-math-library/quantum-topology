import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.CoordinateSection

/-!
# Pairings of lines

The dual of a representation on a line is the line of the inverse character, and the evaluation of
the two is an isomorphism.

## Main result

* `MainEquivalence.nonempty_line_iso`: a line and its dual.
-/

universe u

open CategoryTheory MonoidalCategory FDComod HopfAlgebra SatakeTheory

namespace MainEquivalence

variable {k C : Type u} [Field k] [CommRing C] [HopfAlgebra k C]

/-- **A line and its dual** are the lines of a character and its inverse, and their pairing is an
isomorphism. -/
theorem nonempty_line_iso {D D' : FDComod.{u, u} k C} [ExactPairing D' D]
    (d : Module.Basis (Fin 1) k D) {a : C} (ha : IsGroupLikeElem k a) (hd : coeff D d 0 0 = a) :
    Nonempty (characterComodule a ha ≅ D) ∧ Nonempty (characterComodule _ ha.antipode ≅ D') ∧
      IsIso (ε_ D' D) := by
  obtain ⟨i⟩ : Nonempty (characterComodule a ha ≅ D) := by
    refine nonempty_iso_of_coactionMatrix (V := characterComodule a ha) (W := D)
      (Module.Basis.singleton (Fin 1) k) d (fun _ _ => a) (fun j => ?_) fun j => ?_
    · rw [Fin.sum_univ_one, Subsingleton.elim j 0]
      rfl
    · rw [coact_basis, Fin.sum_univ_one, Fin.sum_univ_one, Subsingleton.elim j 0, hd]
  obtain ⟨p⟩ := nonempty_exactPairing_character ha
  let p' := BraidedCategory.exactPairing_swap (characterComodule a ha)
    (characterComodule _ ha.antipode)
  let q : ExactPairing D' (characterComodule a ha) := exactPairingCongrRight i
  let j := leftDualIso p' q
  obtain ⟨l⟩ := nonempty_unit_iso_tensor_character ha ha.antipode ha.mul_antipode_cancel
  refine ⟨⟨i⟩, ⟨j⟩, ?_⟩
  have : Simple (D ⊗ D') := .of_iso ((i ⊗ᵢ j).symm ≪≫ l.symm)
  have : Simple D := simple_of_finrank_eq_one D (by simp [Module.finrank_eq_card_basis d])
  refine isIso_of_hom_simple fun h => id_nonzero D ?_
  have h₁ := ExactPairing.coevaluation_evaluation D' D
  rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.comp_zero] at h₁
  simpa using congrArg ((ρ_ D).inv ≫ · ≫ (λ_ D).hom) h₁.symm

end MainEquivalence
