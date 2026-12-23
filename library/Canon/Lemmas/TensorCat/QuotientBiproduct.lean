/-
Direct sums in the quotient of a linear monoidal category by a tensor ideal.
-/
import Canon.TensorCat.QuotientMonoidal
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct sums in the quotient by a tensor ideal

The quotient functor of a tensor ideal is additive and surjective on objects, so it takes the
direct sum of two objects to a direct sum of their classes: the quotient has binary biproducts
when the category has.

* `CategoryTheory.TensorIdeal.Quotient.hasBinaryBiproducts`: the quotient by a tensor ideal of a
  category with binary biproducts has binary biproducts.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-- The image in the quotient of the direct sum of two objects is a direct sum of their
classes. -/
noncomputable def Quotient.isBilimitMapBinaryBicone (X Y : C) [HasBinaryBiproduct X Y] :
    (I.quotientFunctor.mapBinaryBicone (BinaryBiproduct.bicone X Y)).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    have h := congrArg I.quotientFunctor.map (biprod.total (X := X) (Y := Y))
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h)

/-- The quotient by a tensor ideal of a category with binary biproducts has binary
biproducts. -/
theorem Quotient.hasBinaryBiproducts [HasBinaryBiproducts C] : HasBinaryBiproducts I.Quotient :=
  ⟨fun A B => by
    obtain ⟨X, rfl⟩ := I.quotientFunctor_obj_surjective A
    obtain ⟨Y, rfl⟩ := I.quotientFunctor_obj_surjective B
    exact HasBinaryBiproduct.mk ⟨_, Quotient.isBilimitMapBinaryBicone I X Y⟩⟩

end TensorIdeal

end CategoryTheory
