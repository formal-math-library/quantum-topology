import Canon.Other.Proofs.Category.BalancedBraided
import Canon.Other.Proofs.Category.Ribbon

/-!
# Balancings

A ribbon structure is a balancing, the identity is a balancing of a symmetric category, and the
twist of the unit is the identity.
-/

open CategoryTheory MonoidalCategory

namespace Canon.BalancedBraided

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The balancing of a ribbon category. -/
@[implicit_reducible]
def ofRibbon [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] : BalancedBraided C where
  twist := RibbonCategory.twist
  twist_naturality f := RibbonCategory.twist_naturality f
  twist_tensor X Y := RibbonCategory.twist_tensor X Y

/-- The identity balancing of a symmetric category. -/
@[implicit_reducible]
def ofSymmetric [SymmetricCategory C] : BalancedBraided C where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp

variable {C} [BraidedCategory C] [BalancedBraided C]

/-- The twist of the tensor unit is the identity. -/
theorem twist_tensorUnit : twist (𝟙_ C) = Iso.refl _ := by
  ext
  have h := twist_tensor (𝟙_ C) (𝟙_ C)
  have n := twist_naturality (λ_ (𝟙_ C)).hom
  rw [h] at n
  have e : (twist (𝟙_ C)).hom = (twist (𝟙_ C)).hom ≫ (twist (𝟙_ C)).hom := by
    simpa [tensorHom_def, ← unitors_equal, ← unitors_inv_equal] using n
  exact ((cancel_epi (twist (𝟙_ C)).hom).1 (e.symm.trans (Category.comp_id _).symm))

/-- The twist of a product in the other order: the twists first, then the double braiding. -/
theorem twist_tensor' (X Y : C) :
    (twist (X ⊗ Y)).hom =
      ((twist X).hom ⊗ₘ (twist Y).hom) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  rw [twist_tensor, BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]

end Canon.BalancedBraided
