import Canon.Lemmas.Pivotal.Curl
import Canon.Lemmas.Pivotal.FullTwist
import Canon.Lemmas.Pivotal.Ribbon

/-!
# A twist that is the curl of a strand is compatible with the duals

Let `θ` be a twist of a braided monoidal category and let `A` be an object with a two-sided dual
`B`. If `θ_A` is the right curl of `A`, the partial trace of the braiding of `A` with itself, and
its inverse is the curl of the inverse braiding, then the mate of `θ_A` is `θ_B` and the mate of
`θ_B` is `θ_A`. The objects `X` for which the mate of `θ_X` is the twist of the dual contain the
unit object and are closed under tensor products, and the condition does not depend on the dual.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Let `B` be a two-sided dual of `A`, and `a` an automorphism of `A` that is the right curl of
`A`, with inverse the curl of the inverse braiding. If the evaluation of `A` absorbs the double
braiding followed by `b ⊗ a`, then `b` on the dual slides through the evaluation to `a`. -/
theorem whiskerRight_comp_evaluation_of_curl (A B : C) [ExactPairing A B] [ExactPairing B A]
    (a : A ≅ A) (b : B ⟶ B) (h₁ : rightPartialTrace A B (β_ A A).hom = a.hom)
    (h₂ : rightPartialTrace A B (β_ A A).inv = a.inv)
    (hb : monodromy B A ≫ (b ⊗ₘ a.hom) ≫ ε_ A B = ε_ A B) :
    b ▷ A ≫ ε_ A B = B ◁ a.hom ≫ ε_ A B := by
  have c₁ := rightPartialTrace_braiding_hom_comp_evaluation A B
  have c₂ := rightPartialTrace_braiding_inv_comp_evaluation A B
  rw [h₁] at c₁
  rw [h₂] at c₂
  have e1 : ∀ {Z : C} (g : B ⊗ A ⟶ Z),
      b ▷ A ≫ monodromy B A ≫ g = monodromy B A ≫ b ▷ A ≫ g := by
    intro Z g
    rw [← Category.assoc, monodromy_naturality_left, Category.assoc]
  have e2 : ∀ {Z : C} (g : B ⊗ A ⟶ Z),
      B ◁ a.hom ≫ monodromy B A ≫ g = monodromy B A ≫ B ◁ a.hom ≫ g := by
    intro Z g
    rw [← Category.assoc, monodromy_naturality_right, Category.assoc]
  have h1 : B ◁ (a.hom ≫ a.hom) ≫ monodromy B A ≫ ε_ A B = ε_ A B := by
    have h := c₁.trans c₂.symm
    have h' := congrArg (fun f => (β_ B A).hom ≫ a.hom ▷ B ≫ f) h
    simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      Iso.hom_inv_id_assoc] at h'
    rw [monodromy, Category.assoc, braiding_naturality_right_assoc]
    exact h'
  have h2 : b ▷ A ≫ B ◁ a.hom ≫ monodromy B A ≫ ε_ A B = ε_ A B := by
    have h := hb
    rw [tensorHom_def, Category.assoc] at h
    rw [e2, e1]
    exact h
  have h3 : B ◁ a.hom ≫ b ▷ A ≫ monodromy B A ≫ ε_ A B =
      B ◁ a.hom ≫ B ◁ a.hom ≫ monodromy B A ≫ ε_ A B := by
    rw [whisker_exchange_assoc, h2, ← MonoidalCategory.whiskerLeft_comp_assoc, h1]
  rw [cancel_epi, e1, e2] at h3
  have : Epi (monodromy B A) := by
    unfold monodromy
    infer_instance
  exact (cancel_epi _).1 h3

/-- Let `B` be a two-sided dual of `A`, and `a` an endomorphism of `A` that is the right curl of
`A`. If `b` on the dual slides through the evaluation of `A` to `a`, then `a` slides through the
evaluation of `B` to `b`. -/
theorem whiskerRight_comp_evaluation_dual_of_curl (A B : C) [ExactPairing A B]
    [ExactPairing B A] (a : A ⟶ A) (b : B ⟶ B)
    (h₁ : rightPartialTrace A B (β_ A A).hom = a)
    (s : b ▷ A ≫ ε_ A B = B ◁ a ≫ ε_ A B) :
    a ▷ B ≫ ε_ B A = A ◁ b ≫ ε_ B A := by
  have c₁ := rightPartialTrace_braiding_hom_comp_evaluation A B
  rw [h₁] at c₁
  rw [← c₁]
  symm
  calc A ◁ b ≫ a ▷ B ≫ (β_ A B).hom ≫ ε_ A B
      = a ▷ B ≫ (β_ A B).hom ≫ b ▷ A ≫ ε_ A B := by
        rw [whisker_exchange_assoc, braiding_naturality_right_assoc]
    _ = a ▷ B ≫ (β_ A B).hom ≫ B ◁ a ≫ ε_ A B := by rw [s]
    _ = a ▷ B ≫ a ▷ B ≫ (β_ A B).hom ≫ ε_ A B := by
        rw [← braiding_naturality_left_assoc]

end Pivotal

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- An evaluation absorbs the double braiding followed by the twists of its two ends. -/
theorem IsTwist.monodromy_comp_evaluation (hθ : IsTwist θ) (A B : C) [ExactPairing A B] :
    Pivotal.monodromy B A ≫ (θ.hom.app B ⊗ₘ θ.hom.app A) ≫ ε_ A B = ε_ A B := by
  have n := θ.hom.naturality (ε_ A B)
  rw [hθ.app_unit, hθ B A] at n
  simpa [Pivotal.monodromy] using n.symm

/-- If the twist of `A` is the right curl of `A` and its inverse is the curl of the inverse
braiding, then the mate of the twist of `A` is the twist of its dual `B`. -/
theorem IsTwist.rightMate_app_of_curl (hθ : IsTwist θ) (A B : C)
    [ExactPairing A B] [ExactPairing B A]
    (h₁ : Pivotal.rightPartialTrace A B (β_ A A).hom = θ.hom.app A)
    (h₂ : Pivotal.rightPartialTrace A B (β_ A A).inv = θ.inv.app A) :
    Pivotal.rightMate A B A B (θ.hom.app A) = θ.hom.app B := by
  apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := A) (X' := B)
  rw [Pivotal.rightMate_evaluation A B A B (θ.hom.app A)]
  exact (Pivotal.whiskerRight_comp_evaluation_of_curl A B (θ.app A) (θ.hom.app B) h₁ h₂
    (hθ.monodromy_comp_evaluation A B)).symm

/-- If the twist of `A` is the right curl of `A` and its inverse is the curl of the inverse
braiding, then the mate of the twist of the dual `B` of `A`, for the pairing that makes `A` a
dual of `B`, is the twist of `A`. -/
theorem IsTwist.rightMate_app_dual_of_curl (hθ : IsTwist θ) (A B : C)
    [ExactPairing A B] [ExactPairing B A]
    (h₁ : Pivotal.rightPartialTrace A B (β_ A A).hom = θ.hom.app A)
    (h₂ : Pivotal.rightPartialTrace A B (β_ A A).inv = θ.inv.app A) :
    Pivotal.rightMate B A B A (θ.hom.app B) = θ.hom.app A := by
  apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := B) (X' := A)
  rw [Pivotal.rightMate_evaluation B A B A (θ.hom.app B)]
  exact (Pivotal.whiskerRight_comp_evaluation_dual_of_curl A B (θ.hom.app A) (θ.hom.app B) h₁
    (Pivotal.whiskerRight_comp_evaluation_of_curl A B (θ.app A) (θ.hom.app B) h₁ h₂
      (hθ.monodromy_comp_evaluation A B))).symm

omit [BraidedCategory C] in
/-- That the mate of the twist of `X` is the twist of the dual does not depend on the dual. -/
theorem rightMate_twist_of_rightMate_twist (X X' X'' : C) [ExactPairing X X']
    [ExactPairing X X'']
    (h : Pivotal.rightMate X X' X X' (θ.hom.app X) = θ.hom.app X') :
    Pivotal.rightMate X X'' X X'' (θ.hom.app X) = θ.hom.app X'' :=
  Pivotal.rightMate_eq_of_comm X X' X'' _ _ _ h
    (θ.hom.naturality (Pivotal.rightMate X X' X X'' (𝟙 X))).symm

/-- If the mates of the twists of `X` and of `Y` are the twists of their duals, then so is the
mate of the twist of `X ⊗ Y`, for the tensor pairing. -/
theorem IsTwist.rightMate_app_tensor (hθ : IsTwist θ) (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] (hX : Pivotal.rightMate X X' X X' (θ.hom.app X) = θ.hom.app X')
    (hY : Pivotal.rightMate Y Y' Y Y' (θ.hom.app Y) = θ.hom.app Y') :
    Pivotal.rightMate (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') (θ.hom.app (X ⊗ Y)) =
      θ.hom.app (Y' ⊗ X') := by
  have h := Pivotal.rightMate_monodromy_comp_tensorHom X X' Y Y' (θ.hom.app X) (θ.hom.app Y)
  rw [hX, hY] at h
  rw [hθ X Y, hθ Y' X']
  simpa [Pivotal.monodromy] using h

/-- The mate of the twist of the unit object is the twist of its dual, for every dual `U` of the
unit object. -/
theorem IsTwist.rightMate_app_unit (hθ : IsTwist θ) (U : C) [ExactPairing (𝟙_ C) U] :
    Pivotal.rightMate (𝟙_ C) U (𝟙_ C) U (θ.hom.app (𝟙_ C)) = θ.hom.app U := by
  have h : Pivotal.rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) (θ.hom.app (𝟙_ C)) =
      θ.hom.app (𝟙_ C) := by
    rw [hθ.app_unit]
    exact CenterInduction.rightMate_id _ _
  exact rightMate_twist_of_rightMate_twist (𝟙_ C) (𝟙_ C) U h

variable [RightRigidCategory C]

/-- If the mates of the twists of `X` and of `Y` are the twists of their duals, then so is the
mate of the twist of `X ⊗ Y`. -/
theorem IsTwist.rightMate_app_tensor_rightDual (hθ : IsTwist θ) {X Y : C}
    (hX : Pivotal.rightMate X Xᘁ X Xᘁ (θ.hom.app X) = θ.hom.app Xᘁ)
    (hY : Pivotal.rightMate Y Yᘁ Y Yᘁ (θ.hom.app Y) = θ.hom.app Yᘁ) :
    Pivotal.rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ) (X ⊗ Y) ((X ⊗ Y)ᘁ) (θ.hom.app (X ⊗ Y)) =
      θ.hom.app (X ⊗ Y)ᘁ :=
  rightMate_twist_of_rightMate_twist (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ((X ⊗ Y)ᘁ)
    (hθ.rightMate_app_tensor X Xᘁ Y Yᘁ hX hY)

end TensorCat
