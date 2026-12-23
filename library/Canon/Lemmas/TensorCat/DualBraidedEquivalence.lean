/-
The opposite of a rigid braided category is braided equivalent to the category.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.Functor

/-!
# The duality functor of a braided category is braided

In a braided category with right duals the transpose of the braiding is the braiding of the
duals, once `(X ⊗ Y)ᘁ` is identified with `Yᘁ ⊗ Xᘁ`
(`TensorCat.rightDualTensorIso_inv_comp_rightAdjointMate_braiding`). So the duality functor
`Cᵒᵖ ⥤ Cᴹᵒᵖ` is braided, and followed by the braided identity functor `Cᴹᵒᵖ ⥤ C` it shows that
`Cᵒᵖ` and `C` are braided equivalent (`TensorCat.isBraidedEquivalent_op`).
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The braiding `c_{Y,X}` followed by the evaluation of `X` is the inverse of `c_{Y,Xᘁ}`
followed by it. -/
theorem whiskerLeft_braiding_comp_rightEvaluation (X Y : C) :
    (Xᘁ : C) ◁ (β_ Y X).hom ≫ (α_ (Xᘁ : C) X Y).inv ≫ ε_ X (Xᘁ) ▷ Y =
      (α_ (Xᘁ : C) Y X).inv ≫ (β_ Y (Xᘁ)).inv ▷ X ≫ (α_ Y (Xᘁ : C) X).hom ≫
        Y ◁ ε_ X (Xᘁ) ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have n := BraidedCategory.braiding_naturality_right Y (ε_ X (Xᘁ : C))
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
  simp only [Category.assoc] at n
  rw [n]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- The braiding `c_{Yᘁ,Xᘁ}` followed by the evaluation of `Y` is the inverse of `c_{Y,Xᘁ}`
followed by it. -/
theorem braiding_whiskerRight_comp_rightEvaluation (X Y : C) :
    (β_ (Yᘁ : C) (Xᘁ)).hom ▷ Y ≫ (α_ (Xᘁ : C) (Yᘁ) Y).hom ≫ (Xᘁ : C) ◁ ε_ Y (Yᘁ) =
      (α_ (Yᘁ : C) (Xᘁ) Y).hom ≫ (Yᘁ : C) ◁ (β_ Y (Xᘁ)).inv ≫ (α_ (Yᘁ : C) Y (Xᘁ)).inv ≫
        ε_ Y (Yᘁ) ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv := by
  have n := BraidedCategory.braiding_naturality_left (ε_ Y (Yᘁ : C)) (Xᘁ)
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
  simp only [Category.assoc] at n
  rw [n]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]

/-- The two pairings of `Yᘁ ⊗ Xᘁ` with `Y ⊗ X` agree: cross `Y` and `X`, or cross their duals,
and apply the nested evaluations. -/
theorem whiskerLeft_braiding_comp_rightEvaluation_tensor (X Y : C) :
    ((Yᘁ : C) ⊗ (Xᘁ : C)) ◁ (β_ Y X).hom ≫
        (𝟙 _ ⊗≫ (Yᘁ : C) ◁ (ε_ X (Xᘁ) ▷ Y) ⊗≫ ε_ Y (Yᘁ)) =
      (β_ (Yᘁ : C) (Xᘁ)).hom ▷ (Y ⊗ X) ≫
        (𝟙 _ ⊗≫ (Xᘁ : C) ◁ (ε_ Y (Yᘁ) ▷ X) ⊗≫ ε_ X (Xᘁ)) := by
  calc _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((Xᘁ : C) ◁ (β_ Y X).hom ≫ (α_ (Xᘁ : C) X Y).inv ≫
          ε_ X (Xᘁ) ▷ Y) ⊗≫ ε_ Y (Yᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((α_ (Xᘁ : C) Y X).inv ≫ (β_ Y (Xᘁ)).inv ▷ X ≫
          (α_ Y (Xᘁ : C) X).hom ≫ Y ◁ ε_ X (Xᘁ) ≫ (ρ_ Y).hom ≫ (λ_ Y).inv) ⊗≫
          ε_ Y (Yᘁ : C) := by rw [whiskerLeft_braiding_comp_rightEvaluation]
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((β_ Y (Xᘁ : C)).inv ▷ X) ⊗≫
          (((Yᘁ : C) ⊗ Y) ◁ ε_ X (Xᘁ) ≫ ε_ Y (Yᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((β_ Y (Xᘁ : C)).inv ▷ X) ⊗≫
          (ε_ Y (Yᘁ : C) ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((α_ (Yᘁ : C) (Xᘁ) Y).hom ≫ (Yᘁ : C) ◁ (β_ Y (Xᘁ)).inv ≫
          (α_ (Yᘁ : C) Y (Xᘁ)).inv ≫ ε_ Y (Yᘁ) ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom ≫
          (ρ_ (Xᘁ : C)).inv) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (Yᘁ : C) (Xᘁ)).hom ▷ Y ≫ (α_ (Xᘁ : C) (Yᘁ) Y).hom ≫
          (Xᘁ : C) ◁ ε_ Y (Yᘁ)) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
          rw [braiding_whiskerRight_comp_rightEvaluation]
    _ = _ := by monoidal

/-- The transpose `(c_{Y,X})ᘁ : (X ⊗ Y)ᘁ ⟶ (Y ⊗ X)ᘁ` of the braiding is the braiding
`c_{Yᘁ,Xᘁ}` of the duals, read through `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem rightDualTensorIso_inv_comp_rightAdjointMate_braiding (X Y : C) :
    (rightDualTensorIso X Y).inv ≫ (β_ Y X).homᘁ =
      (β_ (Yᘁ : C) (Xᘁ)).hom ≫ (rightDualTensorIso Y X).inv := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := Y ⊗ X)
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation, comp_whiskerRight,
    Category.assoc, rightDualTensorIso_inv_whiskerRight_evaluation]
  exact whiskerLeft_braiding_comp_rightEvaluation_tensor X Y

variable (C) in
/-- The duality functor of a braided category is braided. -/
instance rightDualOpFunctorBraided : (rightDualOpFunctor C).Braided where
  braided X Y := Quiver.Hom.unmop_inj
    (rightDualTensorIso_inv_comp_rightAdjointMate_braiding X.unop Y.unop)

variable (k : Type w) [Field k] (C) [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The opposite of a braided category with right duals is braided equivalent to the category:
an object goes to its dual. -/
theorem isBraidedEquivalent_op :
    letI := Linear.opLinear k C
    IsBraidedEquivalent k Cᵒᵖ C := by
  let _ := Linear.opLinear k C
  have := rightDualOpFunctor_comp_unmopFunctor_linear (C := C) k
  have : (unmopFunctor C).IsEquivalence := {}
  exact ⟨rightDualOpFunctor C ⋙ unmopFunctor C, inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end TensorCat
