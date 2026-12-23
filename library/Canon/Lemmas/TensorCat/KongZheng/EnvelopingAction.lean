/-
The action of a product of two monoidal categories on a bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor

/-!
# The two actions of a bimodule category as one action

Let `M` be a `C`–`D`-bimodule category. The product `C × Dᴹᵒᵖ` acts on `M` from the left by
`(c, d) ⊙ₗ m = c ⊙ₗ (m ⊙ᵣ d)`; its associator is made of those of the two actions and of the
middle associator.

* `TensorCat.BimoduleCategory.prodAction`: this action.
-/

namespace TensorCat.BimoduleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction MonoidalRightAction

universe v u

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]

/-- The middle associator is natural in the object of the left category. -/
@[reassoc]
theorem middle_natural_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (middleAssocIso c' m d).hom =
      (middleAssocIso c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa [-MonoidalRightAction.action_actionHomRight, -MonoidalLeftAction.actionHomLeft_action]
    using middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)

/-- The middle associator is natural in the object acted on. -/
@[reassoc]
theorem middle_natural (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    (c ⊴ₗ g) ⊵ᵣ d ≫ (middleAssocIso c m' d).hom =
      (middleAssocIso c m d).hom ≫ c ⊴ₗ g ⊵ᵣ d := by
  simpa using middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)

/-- The middle associator is natural in the object of the right category. -/
@[reassoc]
theorem middle_natural_right (c : C) (m : M) {d d' : D} (h : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (middleAssocIso c m d').hom =
      (middleAssocIso c m d).hom ≫ c ⊴ₗ m ⊴ᵣ h := by
  simpa [-MonoidalRightAction.action_actionHomRight] using
    middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h

/-- The inverse middle associator is natural in the object of the left category. -/
@[reassoc]
theorem middle_inv_natural_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    f ⊵ₗ (m ⊙ᵣ d) ≫ (middleAssocIso c' m d).inv =
      (middleAssocIso c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, middle_natural_left, Iso.inv_hom_id_assoc]

/-- The inverse middle associator is natural in the object acted on. -/
@[reassoc]
theorem middle_inv_natural (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    c ⊴ₗ g ⊵ᵣ d ≫ (middleAssocIso c m' d).inv =
      (middleAssocIso c m d).inv ≫ (c ⊴ₗ g) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, middle_natural, Iso.inv_hom_id_assoc]

/-- The inverse middle associator is natural in the object of the right category. -/
@[reassoc]
theorem middle_inv_natural_right (c : C) (m : M) {d d' : D} (h : d ⟶ d') :
    c ⊴ₗ m ⊴ᵣ h ≫ (middleAssocIso c m d').inv =
      (middleAssocIso c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ h := by
  rw [Iso.comp_inv_eq, Category.assoc, middle_natural_right, Iso.inv_hom_id_assoc]

/-- The first pentagon for the inverse middle associator. -/
@[reassoc]
theorem pentagon_left_inv (c c' : C) (m : M) (d : D) :
    c ⊴ₗ (middleAssocIso c' m d).inv ≫ (middleAssocIso c (c' ⊙ₗ m) d).inv ≫
        (αₗ c c' m).inv ⊵ᵣ d =
      (αₗ c c' (m ⊙ᵣ d)).inv ≫ (middleAssocIso (c ⊗ c') m d).inv := by
  have h := pentagon_left c c' m d
  rw [← cancel_epi (αₗ c c' (m ⊙ᵣ d)).hom, ← cancel_epi (middleAssocIso (c ⊗ c') m d).hom,
    reassoc_of% h.symm]
  simp

/-- The second pentagon for the inverse middle associator. -/
@[reassoc]
theorem pentagon_right_inv (c : C) (m : M) (d d' : D) :
    c ⊴ₗ (αᵣ m d d').hom ≫ (middleAssocIso c (m ⊙ᵣ d) d').inv ≫
        (middleAssocIso c m d).inv ⊵ᵣ d' =
      (middleAssocIso c m (d ⊗ d')).inv ≫ (αᵣ (c ⊙ₗ m) d d').hom := by
  have h := pentagon_right c m d d'
  rw [← cancel_epi (middleAssocIso c m (d ⊗ d')).hom, reassoc_of% h]
  simp

/-- The associator of the action of `C × Dᴹᵒᵖ`. -/
@[simps]
def prodAssocIso (c c' : C) (m : M) (d d' : D) :
    (c ⊗ c') ⊙ₗ (m ⊙ᵣ (d' ⊗ d)) ≅ c ⊙ₗ ((c' ⊙ₗ (m ⊙ᵣ d')) ⊙ᵣ d) where
  hom := (αₗ c c' (m ⊙ᵣ (d' ⊗ d))).hom ≫ c ⊴ₗ c' ⊴ₗ (αᵣ m d' d).hom ≫
    c ⊴ₗ (middleAssocIso c' (m ⊙ᵣ d') d).inv
  inv := c ⊴ₗ (middleAssocIso c' (m ⊙ᵣ d') d).hom ≫ c ⊴ₗ c' ⊴ₗ (αᵣ m d' d).inv ≫
    (αₗ c c' (m ⊙ᵣ (d' ⊗ d))).inv
  hom_inv_id := by
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc, ← MonoidalLeftAction.actionHomRight_comp]
  inv_hom_id := by
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc, ← MonoidalLeftAction.actionHomRight_comp]

variable (C D M) in
/-- The left action of `C × Dᴹᵒᵖ` on a bimodule category: `(c, d) ⊙ₗ m = c ⊙ₗ (m ⊙ᵣ d)`. -/
@[reducible]
def prodAction : MonoidalLeftAction (C × Dᴹᵒᵖ) M where
  actionObj x m := x.1 ⊙ₗ (m ⊙ᵣ x.2.unmop)
  actionHomLeft {x y} f m := f.1 ⊵ₗ (m ⊙ᵣ x.2.unmop) ≫ y.1 ⊴ₗ m ⊴ᵣ f.2.unmop
  actionHomRight x _ _ g := x.1 ⊴ₗ g ⊵ᵣ x.2.unmop
  actionAssocIso x y m := prodAssocIso x.1 y.1 m x.2.unmop y.2.unmop
  actionUnitIso m := λₗ (m ⊙ᵣ 𝟙_ D) ≪≫ ρᵣ m
  actionHom_comp {x y z m m' m''} f₁ f₂ g₁ g₂ := by
    dsimp
    simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]
    rw [MonoidalLeftAction.action_exchange_assoc f₂.1 (g₁ ⊵ᵣ y.2.unmop),
      MonoidalLeftAction.action_exchange_assoc f₂.1 (m ⊴ᵣ f₁.2.unmop),
      ← MonoidalLeftAction.actionHomRight_comp_assoc z.1 (g₁ ⊵ᵣ y.2.unmop),
      ← MonoidalRightAction.action_exchange g₁ f₂.2.unmop,
      MonoidalLeftAction.actionHomRight_comp_assoc]
  actionAssocIso_hom_naturality {x₁ x₂ x₃ x₄ m₁ m₂} f g h := by
    dsimp
    simp only [prodAssocIso_hom, MonoidalCategory.tensorHom_def,
      MonoidalLeftAction.whiskerLeft_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.tensor_actionHomRight, MonoidalRightAction.actionHomRight_whiskerRight,
      MonoidalRightAction.whiskerRight_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomLeft_tensor,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.action_exchange_assoc]
    simp only [← MonoidalLeftAction.actionHomRight_comp x₂.1]
    rw [← middle_inv_natural_right_assoc, ← middle_inv_natural_left_assoc,
      ← middle_inv_natural_assoc, ← middle_inv_natural,
      MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.action_exchange_assoc]
    simp only [← MonoidalLeftAction.actionHomRight_comp_assoc x₄.1, Iso.inv_hom_id,
      Iso.inv_hom_id_assoc, Category.comp_id]
    rw [MonoidalRightAction.action_exchange_assoc]
  whiskerLeft_actionHomLeft x {y y'} f m := by
    dsimp
    simp only [MonoidalLeftAction.whiskerLeft_actionHomLeft,
      MonoidalLeftAction.tensor_actionHomRight, MonoidalRightAction.actionHomRight_whiskerRight,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      prodAssocIso_hom, prodAssocIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
    simp only [← MonoidalLeftAction.actionHomRight_comp_assoc x.1]
    rw [middle_natural_assoc, ← middle_inv_natural_left_assoc, Iso.inv_hom_id_assoc,
      MonoidalLeftAction.action_exchange_assoc]
  whiskerRight_actionHomLeft {x x'} y f m := by
    dsimp
    simp only [MonoidalLeftAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.tensor_actionHomRight, MonoidalRightAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, prodAssocIso_hom, prodAssocIso_inv, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.action_exchange_assoc]
    simp only [← MonoidalLeftAction.actionHomRight_comp_assoc x'.1]
    rw [← middle_inv_natural_right_assoc, Iso.inv_hom_id_assoc]
  associator_actionHom x y z m := by
    dsimp
    change ((α_ x.1 y.1 z.1).hom ⊵ₗ _ ≫
        (x.1 ⊗ y.1 ⊗ z.1) ⊴ₗ m ⊴ᵣ (α_ z.2.unmop y.2.unmop x.2.unmop).inv) ≫ _ = _
    simp only [prodAssocIso_hom, MonoidalLeftAction.tensor_actionHomRight,
      MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
    rw [MonoidalLeftAction.associator_actionHom_assoc,
      MonoidalLeftAction.actionHomRight_inv_hom_assoc]
    congr 2
    simp only [← MonoidalLeftAction.actionHomRight_comp x.1]
    congr 1
    rw [← pentagon_left_inv_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc,
      ← middle_inv_natural_assoc, ← middle_inv_natural]
    simp only [← MonoidalLeftAction.actionHomRight_comp_assoc y.1]
    rw [← middle_inv_natural_assoc, ← pentagon_right_inv]
    simp only [← MonoidalLeftAction.actionHomRight_comp_assoc z.1,
      ← MonoidalRightAction.actionHom_associator, MonoidalRightAction.actionHomRight_inv_hom_assoc]
  leftUnitor_actionHom x m := by
    dsimp
    change (λ_ x.1).hom ⊵ₗ (m ⊙ᵣ (x.2.unmop ⊗ 𝟙_ D)) ≫
        x.1 ⊴ₗ m ⊴ᵣ (ρ_ x.2.unmop).hom = _
    simp only [prodAssocIso_hom, MonoidalLeftAction.leftUnitor_actionHom,
      MonoidalRightAction.actionHom_rightUnitor, MonoidalLeftAction.actionHomRight_comp,
      MonoidalLeftAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← triangle_right x.1 (m ⊙ᵣ x.2.unmop), Iso.inv_hom_id_assoc]
  rightUnitor_actionHom x m := by
    dsimp
    change (ρ_ x.1).hom ⊵ₗ (m ⊙ᵣ (𝟙_ D ⊗ x.2.unmop)) ≫
        x.1 ⊴ₗ m ⊴ᵣ (λ_ x.2.unmop).hom = _
    simp only [prodAssocIso_hom, MonoidalLeftAction.rightUnitor_actionHom,
      MonoidalRightAction.actionHom_leftUnitor, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.unit_actionHomRight,
      Category.assoc]
    rw [← triangle_left (C := C) (m ⊙ᵣ 𝟙_ D) x.2.unmop]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      MonoidalLeftAction.actionHomRight_inv_hom_assoc]

end TensorCat.BimoduleCategory
