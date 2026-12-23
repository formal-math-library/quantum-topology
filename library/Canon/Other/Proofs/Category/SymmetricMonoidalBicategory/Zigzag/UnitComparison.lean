import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The unitors at the unit object

In a symmetric monoidal bicategory the right unitor of the unit object is inverse to its left
unitor, by the left and middle unit cells.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-morphism followed by an equivalence determines it up to a canonical 2-cell. -/
abbrev cancelEquivalence {a b c : B} {f g : a ⟶ b} (e : b ≌ c) (p : f ≫ e.hom ≅ g ≫ e.hom) :
    f ≅ g :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f e.unit ≪≫ (α_ f e.hom e.inv).symm ≪≫
    whiskerRightIso p e.inv ≪≫ α_ g e.hom e.inv ≪≫ whiskerLeftIso g e.unit.symm ≪≫ ρ_ g

variable [SymmetricMonoidalBicategoryData B]

/-- `ℓ` at the unit, tensored on the left, is `ℓ` at the square of the unit. -/
abbrev tensorLeftUnitorIso :
    tensorHom (𝟙 (unit : B)) (leftUnitor (unit : B)).hom ≅
      (leftUnitor (tensorObj (unit : B) unit)).hom :=
  cancelEquivalence (leftUnitor (unit : B)) (leftUnitorNat (leftUnitor (unit : B)).hom)

/-- The two unitors at the unit object are inverse. -/
abbrev unitorsInverseIso :
    (rightUnitor (unit : B)).hom ≫ (leftUnitor (unit : B)).hom ≅ 𝟙 unit :=
  cancelEquivalence (rightUnitor (unit : B))
    (rightUnitorNat _ ≪≫
      whiskerLeftIso _
        ((compTensorRight (rightUnitor (unit : B)).hom (leftUnitor (unit : B)).hom unit).symm ≪≫
          whiskerLeftIso _ (leftUnit unit unit ≪≫ whiskerLeftIso _ tensorLeftUnitorIso.symm) ≪≫
          middleUnit unit unit) ≪≫
      ρ_ _ ≪≫ (λ_ _).symm)

/-- The right unitor at the unit is the inverse of the left one, by the left and middle unit cells.
In a symmetric monoidal bicategory every pasting of structure cells with this boundary, for
instance one through the right unit cell, gives the same cell. -/
abbrev rightUnitorUnitIso :
    (rightUnitor (unit : B)).hom ≅ (leftUnitor (unit : B)).inv :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (leftUnitor (unit : B)).unit ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso unitorsInverseIso _ ≪≫ λ_ _

end Canon.SymmetricMonoidalBicategoryData
