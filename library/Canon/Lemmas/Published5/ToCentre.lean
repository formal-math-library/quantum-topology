/-
Algebras of a braided category as algebras of its Drinfeld centre.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Algebras of a braided category as algebras of its Drinfeld centre

An object `X` of a braided monoidal category `C` is an object of the Drinfeld centre of `C`, with
the half-braiding `c_{X,-}`.  If `X` is a commutative algebra of `C`, it is one of the centre.

## Main definitions

* `Published5.toCentre X`: the object `X` of `C` in the Drinfeld centre.
* `Published5.bimodToCentre M`: a bimodule over an algebra `A` as a bimodule over the algebra of `C`
  underlying `toCentre A`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object `X` of a braided category as an object of the Drinfeld centre, with the half-braiding
`c_{X,-}`. -/
def toCentre (X : C) : DrinfeldCenter C :=
  (Center.ofBraided C).obj X

/-- An algebra of a braided category as an algebra of the Drinfeld centre. -/
noncomputable instance toCentreMonObj (A : C) [MonObj A] : MonObj (toCentre A) where
  one := homMk (X := 𝟙_ (DrinfeldCenter C)) (Y := toCentre A) η[A] fun U => by
    have h : η[A] ▷ U ≫ (β_ A U).hom = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η[A] := by
      rw [braiding_naturality_left, braiding_tensorUnit_left]
    exact h
  mul := homMk (X := toCentre A ⊗ toCentre A) (Y := toCentre A) μ[A] fun U => by
    have h : μ[A] ▷ U ≫ (β_ A U).hom = ((α_ A A U).hom ≫ A ◁ (β_ A U).hom ≫ (α_ A U A).inv ≫
        (β_ A U).hom ▷ A ≫ (α_ U A A).hom) ≫ U ◁ μ[A] := by
      rw [braiding_naturality_left, braiding_tensor_left_hom]
    exact h
  one_mul := hom_ext (MonObj.one_mul A)
  mul_one := hom_ext (MonObj.mul_one A)
  mul_assoc := hom_ext (MonObj.mul_assoc A)

instance toCentre_isCommMonObj (A : C) [MonObj A] [IsCommMonObj A] :
    IsCommMonObj (toCentre A) where
  mul_comm := hom_ext (IsCommMonObj.mul_comm A)

/-- A bimodule over an algebra `A` of a braided category as a bimodule over the algebra underlying
`toCentre A`, which is `A`. -/
noncomputable def bimodToCentre {A : C} [MonObj A] (M : Bimod (Mon.mk A) (Mon.mk A)) :
    Bimod (Mon.mk ((forget C).obj (toCentre A))) (Mon.mk ((forget C).obj (toCentre A))) where
  X := M.X
  actLeft := M.actLeft
  one_actLeft := (congrArg (fun f : 𝟙_ C ⟶ A => f ▷ M.X ≫ M.actLeft)
    (Category.id_comp η[A])).trans M.one_actLeft
  left_assoc := (congrArg (fun f : A ⊗ A ⟶ A => f ▷ M.X ≫ M.actLeft)
    (Category.id_comp μ[A])).trans M.left_assoc
  actRight := M.actRight
  actRight_one := (congrArg (fun f : 𝟙_ C ⟶ A => M.X ◁ f ≫ M.actRight)
    (Category.id_comp η[A])).trans M.actRight_one
  right_assoc := (congrArg (fun f : A ⊗ A ⟶ A => M.X ◁ f ≫ M.actRight)
    (Category.id_comp μ[A])).trans M.right_assoc
  middle_assoc := M.middle_assoc

end Published5
