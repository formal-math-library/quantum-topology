import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Trivial bimodules

* `CategoryTheory.BimoduleStructure.ofUnit`: any object as a bimodule over two unit objects.
* `CategoryTheory.BimoduleStructure.ofIsZero`: a zero object as a bimodule over any monoid objects.
-/

universe v u

namespace CategoryTheory.BimoduleStructure

open MonoidalCategory MonObj Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object with the trivial actions of the unit. -/
def ofUnit (M : C) : BimoduleStructure (𝟙_ C) (𝟙_ C) M where
  actLeft := (λ_ M).hom
  actRight := (ρ_ M).hom
  one_actLeft := by simp
  mul_actLeft := by rw [MonObj.mul_def]; monoidal
  actRight_one := by simp
  actRight_mul := by rw [MonObj.mul_def]; monoidal
  actLeft_actRight := by monoidal

/-- A zero object with the only possible actions. -/
noncomputable def ofIsZero {Z : C} (hZ : IsZero Z) (A B : C) [MonObj A] [MonObj B] :
    BimoduleStructure A B Z where
  actLeft := hZ.from_ _
  actRight := hZ.from_ _
  one_actLeft := hZ.eq_of_tgt _ _
  mul_actLeft := hZ.eq_of_tgt _ _
  actRight_one := hZ.eq_of_tgt _ _
  actRight_mul := hZ.eq_of_tgt _ _
  actLeft_actRight := hZ.eq_of_tgt _ _

end CategoryTheory.BimoduleStructure
