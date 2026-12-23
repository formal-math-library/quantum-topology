import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.DefsSanity

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The delooping of `Perm Bool`. -/
def Deloop : Type := Unit

/-- Its object. -/
def pt : Deloop := ()

instance : Bicategory.{0, 0} Deloop where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The invertible 2-cell with value `p`. -/
def isoOf {a b : Deloop} {x y : a ⟶ b} (p : Equiv.Perm Bool) : x ≅ y :=
  ⟨p, (show Equiv.Perm Bool from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The value in `Perm Bool` of a 2-cell of `Deloop`. -/
def v {a b : Deloop} {x y : a ⟶ b} (η : x ⟶ y) : Equiv.Perm Bool := η

end CategoryTheory.Bicategory.DefsSanity
