import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Ribbon

/-!
# The balancing of a pivotal braided category

In a braided category a pivotal structure, followed by the inverse of the Drinfeld morphism, is a
natural automorphism of the identity functor that satisfies the balancing equation.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategory C]

open PivotalCategory (pivotalIso)

/-- The pivotal isomorphism followed by the inverse of the Drinfeld morphism. -/
noncomputable def pivotalBalancing (X : C) : X ≅ X :=
  pivotalIso X ≪≫ (asIso (drinfeldMorphism X)).symm

theorem pivotalBalancing_comp_drinfeldMorphism (X : C) :
    (pivotalBalancing X).hom ≫ drinfeldMorphism X = (pivotalIso X).hom := by
  simp [pivotalBalancing]

theorem pivotalBalancing_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (pivotalBalancing Y).hom = (pivotalBalancing X).hom ≫ f := by
  rw [← cancel_mono (drinfeldMorphism Y), Category.assoc, Category.assoc,
    pivotalBalancing_comp_drinfeldMorphism, drinfeldMorphism_naturality,
    ← Category.assoc, pivotalBalancing_comp_drinfeldMorphism,
    PivotalCategory.pivotalIso_naturality]

theorem pivotalBalancing_tensor (X Y : C) :
    (pivotalBalancing (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((pivotalBalancing X).hom ⊗ₘ (pivotalBalancing Y).hom) := by
  have hd : (doubleDualTensorIso X Y).hom =
      (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom := rfl
  rw [← cancel_mono (drinfeldMorphism (X ⊗ Y) ≫ (doubleDualTensorIso X Y).hom),
    ← Category.assoc (pivotalBalancing (X ⊗ Y)).hom, pivotalBalancing_comp_drinfeldMorphism,
    PivotalCategory.pivotalIso_tensor, ← pivotalBalancing_comp_drinfeldMorphism X,
    ← pivotalBalancing_comp_drinfeldMorphism Y, ← tensorHom_comp_tensorHom,
    drinfeldMorphism_tensor, ← hd]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc]

end Canon
