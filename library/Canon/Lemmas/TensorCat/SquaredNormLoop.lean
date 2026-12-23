/-
The scalar `d₊ d₋` of an isomorphism with the double dual as a product of two loops of one kind.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.TensorCat.GlobalDim

/-!
# The squared norm as a product of two quantum traces of one kind

For an isomorphism `ψ : X ≅ Xᘁᘁ` of a simple object of a fusion category, the scalar `d₊ d₋`
of `TensorCat.squaredNormOf` is the product of the scalar of the loop
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` made with the inverse of `ψ`, and of the scalar of the same loop
for the object `Xᘁ` and the isomorphism `Xᘁ ≅ Xᘁᘁᘁ` that is the inverse of the dual of `ψ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The loop `𝟙 ⟶ Xᘁᘁ ⊗ Xᘁᘁᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` made with the dual of `ψ : X ≅ Xᘁᘁ`, the
inverse of the isomorphism `Xᘁ ≅ Xᘁᘁᘁ` induced by `ψ`, is the loop
`𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` made with `ψ`. -/
theorem coevaluation_whiskerLeft_rightMateIso_inv_evaluation {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫ ((Xᘁ : C)ᘁ : C) ◁
        (ExactPairing.rightMateIso ψ : (Xᘁ : C) ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C)).inv ≫
        ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      η_ X (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [ExactPairing.rightMateIso_inv, ExactPairing.coevaluation_comp_whiskerLeft_rightMate_assoc]

/-- The scalar `d₊ d₋` computed with `ψ : X ≅ Xᘁᘁ` is the product of the scalar of the loop
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` made with `ψ⁻¹` and of the scalar of the same loop for the
object `Xᘁ` and the isomorphism `Xᘁ ≅ Xᘁᘁᘁ` induced by `ψ`. -/
theorem squaredNormOf_eq_loop_mul_loop (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]
    {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    squaredNormOf k ψ =
      endScalar k (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv ≫ ε_ X (Xᘁ : C)) *
        endScalar k (η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫ ((Xᘁ : C)ᘁ : C) ◁
          (ExactPairing.rightMateIso ψ : (Xᘁ : C) ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C)).inv ≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
  rw [coevaluation_whiskerLeft_rightMateIso_inv_evaluation, mul_comm]
  rfl

end TensorCat
