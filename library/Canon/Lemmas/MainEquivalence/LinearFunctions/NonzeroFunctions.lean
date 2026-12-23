import Canon.Lemmas.MainEquivalence.LinearFunctions.Coordinates
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Functions that are not zero

Coordinates are not zero.  Linear functions are sections of the dual, so they are determined by an
inverse image if the sections are.

## Main results

* `MainEquivalence.HasCoordinates.ne_zero`: coordinates are not zero.
* `MainEquivalence.injective_map_of_sections`: linear functions as sections.
-/

open CategoryTheory MonoidalCategory Limits

namespace MainEquivalence

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal]

/-- **Coordinates are not zero.** -/
theorem HasCoordinates.ne_zero [HasZeroMorphisms C] [HasZeroMorphisms D]
    [F.PreservesZeroMorphisms] {J : Type*} {x : J → End (𝟙_ D)} (h : HasCoordinates F x)
    (h₁ : 𝟙 (𝟙_ C) ≠ 0) (j : J) : x j ≠ (0 : 𝟙_ D ⟶ 𝟙_ D) := by
  obtain ⟨b, β, t, hβ, ⟨hc⟩, ht⟩ := h
  intro hx
  have h₂ : t ([j] : List J) = 0 := by
    refine (hβ _).1 ?_
    have h₃ := ht [j]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hx,
      comp_zero] at h₃
    simpa using h₃
  let d : b ⟶ 𝟙_ C := hc.desc (Cofan.mk _ fun _ => 𝟙 _)
  have h₃ : t ([j] : List J) ≫ d = 𝟙 _ := hc.fac _ ⟨([j] : List J)⟩
  rw [h₂, zero_comp] at h₃
  exact h₁ h₃.symm

/-- **Linear functions as sections**: they are determined by their images if the sections of the
dual are. -/
theorem injective_map_of_sections {X X' : C} [ExactPairing X X']
    (h : Function.Injective (F.map : (𝟙_ C ⟶ X') → _)) :
    Function.Injective (F.map : (X ⟶ 𝟙_ C) → _) := by
  intro a a' ha
  have h₁ : η_ X X' ≫ a ▷ X' ≫ (λ_ X').hom = η_ X X' ≫ a' ▷ X' ≫ (λ_ X').hom :=
    h (by simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, ha])
  have h₂ : η_ X X' ≫ a ▷ X' = η_ X X' ≫ a' ▷ X' :=
    (cancel_mono (λ_ X').hom).1 (by simpa only [Category.assoc] using h₁)
  refine (cancel_epi (λ_ X).hom).1 ((tensorRightHomEquiv (𝟙_ C) X X' (𝟙_ C)).injective ?_)
  have h₃ (a : X ⟶ 𝟙_ C) : tensorRightHomEquiv (𝟙_ C) X X' (𝟙_ C) ((λ_ X).hom ≫ a) =
      η_ X X' ≫ a ▷ X' := by
    simp [tensorRightHomEquiv, unitors_equal]
  rw [h₃, h₃, h₂]

end MainEquivalence
