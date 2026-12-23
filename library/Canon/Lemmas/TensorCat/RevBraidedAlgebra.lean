/-
Algebras of a braided category, for the reverse braiding.
-/
import Canon.Lemmas.TensorCat.RevBraided
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Algebras for the reverse braiding

An object `X` of a braided category is an object `RevBraided.of X` of the category with the
reverse braiding; an algebra stays an algebra, commutative if it was, and coequalizers and their
preservation by the tensor product are inherited.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C]

namespace RevBraided

/-- An object of `C` as an object of `C` with the reverse braiding. -/
abbrev of (X : C) : RevBraided C := X

/-- The reversed category has coequalizers. -/
instance hasCoequalizers_rev [HasCoequalizers C] : HasCoequalizers (RevBraided C) :=
  inferInstanceAs (HasCoequalizers C)

variable [MonoidalCategory C]

/-- Tensoring on the left preserves colimits in the reversed category. -/
instance preservesColimits_tensorLeft_rev
    [h : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] (X : RevBraided C) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  h X

/-- Tensoring on the right preserves colimits in the reversed category. -/
instance preservesColimits_tensorRight_rev
    [h : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (X : RevBraided C) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  h X

/-- A monoid stays one in the reversed category. -/
instance monObj_of (A : C) [h : MonObj A] : MonObj (of A) where
  one := h.one
  mul := h.mul
  one_mul := h.one_mul
  mul_one := h.mul_one
  mul_assoc := h.mul_assoc

variable [BraidedCategory C]

/-- A commutative monoid stays commutative for the reversed braiding. -/
instance isCommMonObj_of (A : C) [MonObj A] [IsCommMonObj A] : IsCommMonObj (of A) where
  mul_comm := by
    change (BraidedCategory.braiding (C := C) A A).inv ≫ μ[A] = μ[A]
    rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]

end RevBraided

end TensorCat
