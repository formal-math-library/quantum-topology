/-
The monoidal category with one object whose morphisms are the signs.
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The category of signs

`Published5.RibbonIsotopyWitness.Sign` has one object, with the units `1` and `-1` of the integers
as its endomorphisms. So a coupon without ribbons has two colours.
-/

open CategoryTheory MonoidalCategory

namespace Published5.RibbonIsotopyWitness

/-- The one object. -/
inductive Sign : Type
  | pt

namespace Sign

instance category : Category Sign where
  Hom _ _ := ℤˣ
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

/-- Morphisms are composed as signs. -/
theorem comp_eq {X Y Z : Sign} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = (show ℤˣ from f) * (show ℤˣ from g) :=
  rfl

/-- The identity is the sign `1`. -/
theorem id_eq (X : Sign) : (𝟙 X : X ⟶ X) = (1 : ℤˣ) :=
  rfl

instance monoidalCategory : MonoidalCategory Sign where
  tensorObj _ _ := pt
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (show ℤˣ from f) * (show ℤˣ from g)
  tensorUnit := pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl pt
  rightUnitor _ := Iso.refl pt
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : ℤˣ)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    mul_mul_mul_comm (show ℤˣ from f₁) (show ℤˣ from f₂) (show ℤˣ from g₁) (show ℤˣ from g₂)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    simp only [Iso.refl_hom, id_eq, comp_eq, one_mul, mul_one]
    exact mul_assoc (show ℤˣ from f₁) f₂ f₃
  leftUnitor_naturality f := by simp only [Iso.refl_hom, id_eq, comp_eq, one_mul, mul_one]
  rightUnitor_naturality f := by simp only [Iso.refl_hom, id_eq, comp_eq, one_mul, mul_one]
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance rightRigidCategory : RightRigidCategory Sign where
  rightDual _ :=
    { rightDual := pt
      exact :=
        { coevaluation' := (1 : ℤˣ)
          evaluation' := (1 : ℤˣ)
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }

end Sign

end Published5.RibbonIsotopyWitness
