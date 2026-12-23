/-
Subobjects of the unit object are determined by their underlying objects.
-/
import Canon.Lemmas.CategoryTheory.MonoidBimodules
import Canon.Lemmas.TensorCat.UnitPairing
import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Subobjects of the unit object with isomorphic underlying objects

The endomorphisms of the unit object of a monoidal category commute.  Hence a direct summand of
the unit object occurs in it only once: a subobject `S` of the unit object whose inclusion has
a retraction contains every subobject whose underlying object is a quotient of that of `S`
(`TensorCat.unitSubobject_le_of_retraction`).  When the unit object is semisimple, two simple
subobjects of the unit object with isomorphic underlying objects are therefore equal
(`TensorCat.unitSubobject_eq_of_iso`).
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A subobject `S` of the unit object whose inclusion has a retraction contains every
subobject `S'` of the unit object that receives an epimorphism from `S`. -/
theorem unitSubobject_le_of_retraction (S S' : Subobject (𝟙_ C)) (r : 𝟙_ C ⟶ (S : C))
    (hr : S.arrow ≫ r = 𝟙 (S : C)) (φ : (S : C) ⟶ (S' : C)) [Epi φ] : S' ≤ S := by
  have h := MonoidBimodules.unit_end_comm (r ≫ S.arrow) (r ≫ φ ≫ S'.arrow)
  have h' : φ ≫ S'.arrow = φ ≫ (S'.arrow ≫ r) ≫ S.arrow := by
    have h1 := congrArg (fun t => S.arrow ≫ t) h
    simp only [Category.assoc, reassoc_of% hr] at h1
    rw [Category.assoc]
    exact h1
  exact Subobject.le_of_comm (S'.arrow ≫ r) ((cancel_epi φ).1 h').symm

end Monoidal

section Semisimple

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C] [MonoidalCategory C]

/-- When the unit object is a direct sum of finitely many simple objects, two simple subobjects
of the unit object whose underlying objects are isomorphic are equal. -/
theorem unitSubobject_eq_of_iso
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (S S' : Subobject (𝟙_ C))
    [Simple (S : C)] [Simple (S' : C)] (e : (S : C) ≅ (S' : C)) : S = S' := by
  have hS : S.arrow ≠ 0 := fun h0 => id_nonzero (S : C) (by
    rw [← cancel_mono S.arrow, Category.id_comp, zero_comp, h0])
  have hS' : S'.arrow ≠ 0 := fun h0 => id_nonzero (S' : C) (by
    rw [← cancel_mono S'.arrow, Category.id_comp, zero_comp, h0])
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id h hS
  obtain ⟨r', hr'⟩ := IsSemisimpleObject.exists_comp_eq_id h hS'
  exact le_antisymm (unitSubobject_le_of_retraction S' S r' hr' e.inv)
    (unitSubobject_le_of_retraction S S' r hr e.hom)

end Semisimple

end TensorCat
