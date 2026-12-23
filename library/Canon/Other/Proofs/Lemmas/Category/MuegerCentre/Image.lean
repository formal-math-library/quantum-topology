import Canon.Other.Proofs.Category.MuegerCentre
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Double braidings under braided functors

A braided functor carries double braidings to double braidings, so it preserves centralizing
pairs, and a faithful one reflects them.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

/-- The image of a double braiding is the double braiding of the images. -/
theorem μ_comp_map_monodromy (X Y : C) :
    μ F X Y ≫ F.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫ μ F X Y := by
  simp only [F.map_comp, Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided,
    Category.assoc]

/-- A braided functor preserves centralizing pairs. -/
theorem Centralizes.map {X Y : C} (h : Centralizes X Y) : Centralizes (F.obj X) (F.obj Y) := by
  have h' := μ_comp_map_monodromy F X Y
  rw [h, F.map_id, Category.comp_id] at h'
  unfold Centralizes
  rw [← cancel_mono (μ F X Y), Category.id_comp]
  exact h'.symm

/-- A faithful braided functor reflects centralizing pairs. -/
theorem Centralizes.of_map [F.Faithful] {X Y : C} (h : Centralizes (F.obj X) (F.obj Y)) :
    Centralizes X Y := by
  have h' := μ_comp_map_monodromy F X Y
  rw [h, Category.id_comp] at h'
  apply F.map_injective
  rw [← cancel_epi (μ F X Y), h']
  simp

end Canon
