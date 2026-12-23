import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Canon.Other.Proofs.Lemmas.Category.Semisimple

/-!
# Duals and direct summands in semisimple rigid categories

In a semisimple rigid category the two duals of a simple object are simple and isomorphic, duality
carries direct summands to direct summands, and, when the unit is simple, it is a direct summand
of the product of a simple object with its dual on either side.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon.SimpleDuals

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The dual of a direct summand is a direct summand of the dual. -/
noncomputable def retractRightDual {A B : C} (r : Retract A B) : Retract (Aᘁ : C) Bᘁ where
  i := r.rᘁ
  r := r.iᘁ
  retract := by rw [← comp_rightAdjointMate, r.retract, rightAdjointMate_id]

/-- The dual of the unit is the unit. -/
noncomputable def unitIso :
    (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit

/-- The dual of a product is the product of the duals in the other order. -/
noncomputable def tensorIso (A B : C) :
    (RightRigidCategory.rightDual (A ⊗ B)).rightDual ≅ (Bᘁ : C) ⊗ (Aᘁ : C) :=
  rightDualIso (RightRigidCategory.rightDual (A ⊗ B)).exact ExactPairing.tensor

/-- The left dual of a product is the product of the left duals in the other order. -/
noncomputable def leftTensorIso (A B : C) :
    (LeftRigidCategory.leftDual (A ⊗ B)).leftDual ≅ (ᘁB : C) ⊗ (ᘁA : C) :=
  leftDualIso (LeftRigidCategory.leftDual (A ⊗ B)).exact ExactPairing.tensor

/-- The left dual of the dual is the object. -/
noncomputable def leftDualRightDualIso (A : C) :
    (LeftRigidCategory.leftDual (Aᘁ : C)).leftDual ≅ A :=
  leftDualIso (LeftRigidCategory.leftDual (Aᘁ : C)).exact inferInstance

section Abelian

variable [Abelian C] [MonoidalPreadditive C] [IsSemisimpleCategory C]

/-- The dual of a simple object is simple. -/
theorem simple_rightDual (X : C) [Simple X] : Simple (Xᘁ : C) :=
  simple_of_idempotents (rightDual_id_ne_zero (id_nonzero X))
    (rightDual_idempotents fun e he => idempotent_of_simple X e he)

/-- The other dual of a simple object is simple. -/
theorem simple_leftDual (X : C) [Simple X] : Simple (ᘁX : C) := by
  refine simple_of_idempotents (fun h => id_nonzero X ?_) fun e he => ?_
  · have h1 : rightAdjointMate (𝟙 (ᘁX : C)) = 𝟙 X := rightAdjointMate_id
    rw [← h1, h, rightAdjointMate_zero]
  · have hid : rightAdjointMate e ≫ rightAdjointMate e = rightAdjointMate e := by
      rw [← comp_rightAdjointMate, he]
    rcases idempotent_of_simple X (rightAdjointMate e) hid with h | h
    · left
      rw [← untranspose_rightAdjointMate e, h, untranspose]
      simp
    · right
      rw [← untranspose_rightAdjointMate e, ← untranspose_rightAdjointMate (𝟙 (ᘁX : C))]
      exact congrArg untranspose (h.trans (rightAdjointMate_id (X := (ᘁX : C))).symm)

omit [RigidCategory C] [IsSemisimpleCategory C] in
/-- The coevaluation of a non-zero object is non-zero. -/
theorem coevaluation_ne_zero {X Y : C} [ExactPairing X Y] (h : 𝟙 X ≠ 0) : η_ X Y ≠ 0 := by
  intro e
  refine h ((cancel_epi (λ_ X).hom).1 ((cancel_mono (ρ_ X).inv).1 ?_))
  rw [Category.comp_id, ← evaluation_coevaluation X Y, e]
  simp

/-- The two duals of a simple object are isomorphic. -/
theorem nonempty_leftDual_iso [Simple (𝟙_ C)] (X : C) [Simple X] :
    Nonempty ((Xᘁ : C) ≅ ᘁX) := by
  have := simple_rightDual X
  have := simple_leftDual X
  have hη : η_ X (Xᘁ : C) ≠ 0 := coevaluation_ne_zero (id_nonzero X)
  have := mono_of_nonzero_from_simple hη
  obtain ⟨r, hr⟩ := exists_retraction_of_simple (η_ X (Xᘁ : C))
  have hr0 : r ≠ 0 := fun e => id_nonzero (𝟙_ C) (by rw [← hr, e, comp_zero])
  let E := tensorLeftHomEquiv (Xᘁ : C) (ᘁX) X (𝟙_ C)
  have hne : E r ≫ (ρ_ (ᘁX : C)).hom ≠ 0 := fun e => hr0 <| E.injective <| by
    rw [← cancel_mono (ρ_ (ᘁX : C)).hom, e]
    simp [E, tensorLeftHomEquiv]
  have := isIso_of_hom_simple hne
  exact ⟨asIso (E r ≫ (ρ_ (ᘁX : C)).hom)⟩

/-- A simple object is its own double dual, up to isomorphism. -/
theorem nonempty_doubleDual_iso [Simple (𝟙_ C)] (X : C) [Simple X] :
    Nonempty (((Xᘁ)ᘁ : C) ≅ X) := by
  have := simple_rightDual X
  obtain ⟨e⟩ := nonempty_leftDual_iso (Xᘁ : C)
  exact ⟨e ≪≫ leftDualRightDualIso X⟩

omit [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] in
/-- A simple object with a non-zero morphism to an object is a direct summand of it. -/
theorem nonempty_retract_of_ne_zero {X A : C} [Simple X] {f : X ⟶ A} (hf : f ≠ 0) :
    Nonempty (Retract X A) :=
  have := mono_of_nonzero_from_simple hf
  ⟨(exists_retract_of_mono f).choose⟩

/-- The unit is a direct summand of a simple object times its dual. -/
theorem nonempty_retract_unit [Simple (𝟙_ C)] (X : C) [Simple X] :
    Nonempty (Retract (𝟙_ C) (X ⊗ (Xᘁ : C))) :=
  nonempty_retract_of_ne_zero (coevaluation_ne_zero (id_nonzero X))

/-- The unit is a direct summand of the dual of a simple object times the object. -/
theorem nonempty_retract_unit' [Simple (𝟙_ C)] (X : C) [Simple X] :
    Nonempty (Retract (𝟙_ C) ((Xᘁ : C) ⊗ X)) := by
  have := simple_rightDual X
  obtain ⟨r⟩ := nonempty_retract_unit (Xᘁ : C)
  obtain ⟨e⟩ := nonempty_doubleDual_iso X
  exact ⟨r.trans (Retract.ofIso (whiskerLeftIso _ e))⟩

/-- If a simple object `W` is such that the simple object `Q` occurs in `X ⊗ W`, then `W` is a
direct summand of `Xᘁ ⊗ Q`. -/
theorem nonempty_retract_of_retract_tensor {X W Q : C} [Simple W] [Simple Q]
    (r : Retract Q (X ⊗ W)) : Nonempty (Retract W ((Xᘁ : C) ⊗ Q)) := by
  let E := tensorLeftHomEquiv Q X (Xᘁ : C) W
  have hne : E.symm r.i ≠ 0 := fun e => id_nonzero Q <| by
    have h : r.i = E 0 := (E.symm_apply_eq).1 e
    rw [← r.retract, h]
    simp [E, tensorLeftHomEquiv]
  have := epi_of_nonzero_to_simple hne
  exact ⟨(exists_retract_of_epi (E.symm r.i)).choose⟩

end Abelian

end Canon.SimpleDuals
