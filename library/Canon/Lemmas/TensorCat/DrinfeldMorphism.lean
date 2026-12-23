/-
The Drinfeld morphism of a braided monoidal category with duals is a natural isomorphism.
-/
import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# The Drinfeld morphism is a natural isomorphism

In a braided monoidal category with right duals, an object `X` is a right dual of `Xᘁ` through
the braiding, and so is `Xᘁᘁ` by choice. The comparison of these two right duals of `Xᘁ` is the
Drinfeld morphism `TensorCat.drinfeldMorphism X : X ⟶ Xᘁᘁ`, which is therefore an isomorphism
(`TensorCat.isIso_drinfeldMorphism`); no semisimplicity is needed. It is natural in `X`
(`TensorCat.drinfeldMorphism_naturality`).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The Drinfeld morphism of `X` is the comparison isomorphism between the two right duals
`X` and `Xᘁᘁ` of `Xᘁ`, the first one by the pairing obtained from the braiding. -/
theorem drinfeldMorphism_eq_isoOfLeftDualPairing_hom (X : C) :
    drinfeldMorphism X = (PivotalCategoryB.isoOfLeftDualPairing
      (BraidedCategory.exactPairing_swap X (Xᘁ : C))).hom := by
  symm
  change (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ X ◁ (𝟙 (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C)) ≫
    (α_ _ _ _).inv ≫ ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ _).hom = _
  simp [drinfeldMorphism]

/-- The Drinfeld morphism `X ⟶ Xᘁᘁ` of a braided monoidal category with right duals is an
isomorphism. -/
instance isIso_drinfeldMorphism (X : C) : IsIso (drinfeldMorphism X) := by
  rw [drinfeldMorphism_eq_isoOfLeftDualPairing_hom]
  infer_instance

/-- The Drinfeld morphism is natural: `u_Y ∘ f = f** ∘ u_X` for every morphism `f : X ⟶ Y`,
where `f**` is the double dual of `f`. -/
theorem drinfeldMorphism_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ drinfeldMorphism Y = drinfeldMorphism X ≫ rightAdjointMate (rightAdjointMate f) := by
  rw [drinfeldMorphism_eq_isoOfLeftDualPairing_hom, drinfeldMorphism_eq_isoOfLeftDualPairing_hom]
  refine PivotalCategoryB.isoOfLeftDualPairing_naturality
    (fun X => BraidedCategory.exactPairing_swap X (Xᘁ : C)) ?_ f
  intro X Y f
  change f ▷ (Yᘁ : C) ≫ (β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C) =
    X ◁ fᘁ ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)
  rw [BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, rightAdjointMate_comp_evaluation]

/-- The inverse of the Drinfeld morphism is natural. -/
theorem rightAdjointMate_rightAdjointMate_comp_inv_drinfeldMorphism {X Y : C} (f : X ⟶ Y) :
    rightAdjointMate (rightAdjointMate f) ≫ inv (drinfeldMorphism Y) =
      inv (drinfeldMorphism X) ≫ f := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← drinfeldMorphism_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

end TensorCat
