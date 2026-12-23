/-
The first factor of a morphism out of the unit bent to the source.
-/
import Canon.Lemmas.Semisimple.Fusion

/-!
# Bending the outgoing colour

A piece with one outgoing letter of colour `y` has as its values morphisms from the unit to
`y ⊗ B`, where `B` is the product of the colours of the incoming letters.  Bending `y` to the
source gives morphisms from the dual of `y` to `B`, linearly, so that morphisms after the second
factor act by composition: contracting `yᘁ` with the first factor of a value gives the bent
value, so a contraction of glued values is a composite of bent ones.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.bendEquiv`: the bending.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.bendEquiv_apply`: it is the contraction.
* `ShortProofs.TuraevViroExtended.Pieces.bendEquiv_comp_whiskerLeft`: it commutes with morphisms
  after the second factor.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

variable (k) in
/-- The morphisms from the unit to `y ⊗ B` as morphisms from the dual of `y` to `B`. -/
def bendEquiv (y B : C) : (𝟙_ C ⟶ y ⊗ B) ≃ₗ[k] ((HasRightDual.rightDual y : C) ⟶ B) :=
  (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) y (HasRightDual.rightDual y) B).symm ≪≫ₗ
    Linear.homCongr k (ρ_ (HasRightDual.rightDual y : C)) (Iso.refl B)

/-- The bent morphism is the contraction with the evaluation. -/
theorem bendEquiv_apply {y B : C} (v : 𝟙_ C ⟶ y ⊗ B) :
    bendEquiv k y B v = (ρ_ _).inv ≫ (HasRightDual.rightDual y : C) ◁ v ≫ (α_ _ _ _).inv ≫
      ε_ y (HasRightDual.rightDual y) ▷ B ≫ (λ_ B).hom := by
  show (Linear.homCongr k (ρ_ (HasRightDual.rightDual y : C)) (Iso.refl B))
    ((tensorLeftHomEquiv (𝟙_ C) y (HasRightDual.rightDual y) B).symm v) = _
  simp [tensorLeftHomEquiv, Linear.homCongr_apply]

/-- Bending commutes with morphisms after the second factor. -/
theorem bendEquiv_comp_whiskerLeft {y B B' : C} (v : 𝟙_ C ⟶ y ⊗ B) (f : B ⟶ B') :
    bendEquiv k y B' (v ≫ y ◁ f) = bendEquiv k y B v ≫ f := by
  simp only [bendEquiv_apply, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

end ShortProofs.TuraevViroExtended.Pieces

end
