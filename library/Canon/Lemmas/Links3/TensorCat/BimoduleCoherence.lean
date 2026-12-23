import Canon.TensorCat.Bimodule

/-!
# Coherence of bimodule categories

The laws of the two actions and of the middle associator of a bimodule category in the form in which
a bicategory asks for them.
-/

namespace Links3.BimoduleCoherence

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open TensorCat.BimoduleCategory

universe v u

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]

/-- The middle associator is natural in the object of the category that acts on the right. -/
theorem actionObj_actionHomRight (x : C) (m : M) {y z : D} (η : y ⟶ z) : (x ⊙ₗ m) ⊴ᵣ η =
    (middleAssocIso x m y).hom ≫ x ⊴ₗ (m ⊴ᵣ η) ≫ (middleAssocIso x m z).inv := by
  have h := middleAssocIso_hom_naturality (𝟙 x) (𝟙 m) η
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id] at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The middle associator is natural in the object of the category that acts on the left. -/
theorem actionHomLeft_actionObj {x y : C} (η : x ⟶ y) (m : M) (d : D) : η ⊵ₗ (m ⊙ᵣ d) =
    (middleAssocIso x m d).inv ≫ (η ⊵ₗ m) ⊵ᵣ d ≫ (middleAssocIso y m d).hom := by
  have h := middleAssocIso_hom_naturality η (𝟙 m) (𝟙 d)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at h
  rw [h, Iso.inv_hom_id_assoc]

/-- The middle associator is natural in the middle variable. -/
theorem actionHomRight_actionHomLeft (x : C) {m n : M} (η : m ⟶ n) (d : D) : (x ⊴ₗ η) ⊵ᵣ d =
    (middleAssocIso x m d).hom ≫ x ⊴ₗ (η ⊵ᵣ d) ≫ (middleAssocIso x n d).inv := by
  have h := middleAssocIso_hom_naturality (𝟙 x) η (𝟙 d)
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The associator of a right action is natural in the middle variable. -/
theorem actionHomRight_actionHomLeft_tensor (m : M) {x y : D} (η : x ⟶ y) (d : D) : (m ⊴ᵣ η) ⊵ᵣ d =
    (αᵣ m x d).inv ≫ m ⊴ᵣ (η ▷ d) ≫ (αᵣ m y d).hom := by
  simp

/-- The pentagon of a bimodule category with two objects on the right, for inverse associators. -/
theorem pentagon_inv (x : C) (m : M) (d e : D) : (middleAssocIso x m d).hom ⊵ᵣ e ≫
    (middleAssocIso x (m ⊙ᵣ d) e).hom ≫ x ⊴ₗ (αᵣ m d e).inv =
      (αᵣ (x ⊙ₗ m) d e).inv ≫ (middleAssocIso x m (d ⊗ e)).hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, ← cancel_mono (x ⊴ₗ (αᵣ m d e).hom)]
  simp [pentagon_right]

/-- The pentagon of a right action, for the inverse associators. -/
theorem actionHom_associator_inv (m : M) (x y z : D) : (αᵣ m x y).inv ⊵ᵣ z ≫ (αᵣ m (x ⊗ y) z).inv ≫
    m ⊴ᵣ (α_ x y z).hom = (αᵣ (m ⊙ᵣ x) y z).inv ≫ (αᵣ m x (y ⊗ z)).inv := by
  have h : m ⊴ᵣ (α_ x y z).hom = (αᵣ m (x ⊗ y) z).hom ≫ (αᵣ m x y).hom ⊵ᵣ z ≫
      (αᵣ (m ⊙ᵣ x) y z).inv ≫ (αᵣ m x (y ⊗ z)).inv := by
    rw [← Category.assoc, ← MonoidalRightAction.actionHom_associator, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]

/-- The triangle of a right action, for the inverse associator. -/
theorem triangle_inv (m : M) (x : D) : (αᵣ m (𝟙_ D) x).inv ≫ m ⊴ᵣ (λ_ x).hom = (ρᵣ m).hom ⊵ᵣ x := by
  rw [Iso.inv_comp_eq, MonoidalRightAction.actionHom_leftUnitor]

end Links3.BimoduleCoherence
