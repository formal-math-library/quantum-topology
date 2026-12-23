import Canon.Lemmas.TensorCat.DoubleDualUnit
import Canon.Lemmas.TensorCat.HomSystemPivotal

/-!
# The double dual in the category of a system of morphism spaces

In the category `H.Cat` of a system of morphism spaces indexed by a group, every structure
morphism has the value `1`.  This file records it for the comparison of the double dual of the
unit object with the unit object (`TensorCat.doubleDualUnitIso`) and for the inverse of the
comparison of the double dual of a tensor product (`CategoryTheory.doubleDualTensorHom`), the
two comparisons that make the double dual a monoidal functor.
-/

namespace TensorCat

namespace HomSystem

open CategoryTheory MonoidalCategory

universe u₁ u₂ u₃

variable {k : Type u₁} [CommRing k] {S : Type u₂} [CommRing S] [Algebra k S]
  {A : Type u₃} [AddGroup A] {H : HomSystem k S A}

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The evaluation of the unit object, paired with itself, has the value `1`. -/
theorem evaluation_unit_val : (ε_ (𝟙_ H.Cat) (𝟙_ H.Cat)).1 = 1 :=
  rfl

/-- The coevaluation of the unit object, paired with itself, has the value `1`. -/
theorem coevaluation_unit_val : (η_ (𝟙_ H.Cat) (𝟙_ H.Cat)).1 = 1 :=
  rfl

/-- The comparison of the unit object with its chosen dual has the value `1`. -/
theorem unitIsoRightDual_hom_val : (unitIsoRightDual (C := H.Cat)).hom.1 = 1 := by
  simp [unitIsoRightDual, rightDualIso, rightAdjointMate, evaluation_unit_val]

/-- The inverse of the comparison of the unit object with its chosen dual has the value `1`. -/
theorem unitIsoRightDual_inv_val : (unitIsoRightDual (C := H.Cat)).inv.1 = 1 := by
  simp [unitIsoRightDual, rightDualIso, rightAdjointMate, coevaluation_unit_val]

/-- The comparison of the double dual of the unit object with the unit object has the value
`1`. -/
@[simp] theorem doubleDualUnitIso_hom_val : (doubleDualUnitIso H.Cat).hom.1 = 1 := by
  simp [doubleDualUnitIso, unitIsoRightDual_hom_val, unitIsoRightDual_inv_val]

/-- The inverse of the comparison of the double dual of the unit object with the unit object
has the value `1`. -/
@[simp] theorem doubleDualUnitIso_inv_val : (doubleDualUnitIso H.Cat).inv.1 = 1 := by
  simp [doubleDualUnitIso, unitIsoRightDual_hom_val, unitIsoRightDual_inv_val]

/-- The inverse of the comparison of the double dual of a tensor product has the value `1`. -/
@[simp] theorem inv_doubleDualTensorHom_val (X Y : H.Cat) :
    (inv (doubleDualTensorHom X Y)).1 = 1 := by
  have h := congrArg Subtype.val (IsIso.inv_hom_id (doubleDualTensorHom X Y))
  rw [comp_val, doubleDualTensorHom_val, mul_one] at h
  exact h

end HomSystem

end TensorCat
