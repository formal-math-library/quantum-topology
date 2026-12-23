/-
The partial trace over the right factor.
-/
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The partial trace over the right factor

The partial trace over the right factor in a ribbon category, closed by the pairing twisted by the
twist.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace QuiverSeries.RibbonSkein

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The partial trace over the right factor, closed by the pairing twisted by `θ`. -/
def ribbonPartialTrace (θ : 𝟭 C ≅ 𝟭 C) (X : C) {V W : C} (h : V ⊗ X ⟶ W ⊗ X) : V ⟶ W :=
  @Pivotal.rightPartialTrace C _ _ X Xᘁ _ (TensorCat.twistedPairing θ X) V W h

/-- The partial trace over two factors is taken over the last one first. -/
theorem ribbonPartialTrace_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {X Y V W : C}
    (h : V ⊗ (X ⊗ Y) ⟶ W ⊗ (X ⊗ Y)) :
    ribbonPartialTrace θ (X ⊗ Y) h = ribbonPartialTrace θ X
      (ribbonPartialTrace θ Y ((α_ V X Y).hom ≫ h ≫ (α_ W X Y).inv)) := by
  let _ := TensorCat.twistedPairing θ X
  let _ := TensorCat.twistedPairing θ Y
  exact (@Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ (X ⊗ Y) (X ⊗ Y)ᘁ (Yᘁ ⊗ Xᘁ) _
    (TensorCat.twistedPairing θ (X ⊗ Y)) _ _
    (TensorCat.matesAgree_twistedPairing_tensor hθ X Y) _ _ h).trans
    (Pivotal.rightPartialTrace_tensor X Xᘁ Y Yᘁ h)

end QuiverSeries.RibbonSkein
