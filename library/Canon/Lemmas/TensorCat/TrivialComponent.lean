/-
The trivial component of a grading is a tensor subcategory.
-/
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.Lemmas.TensorCat.GradingSerreClass
import Canon.TensorCat.TrivialComponent

/-!
# The trivial component of a grading is a tensor subcategory

## Main result

* `TensorCat.Grading.isTensorSubcategory_trivialComponent`
-/

open CategoryTheory MonoidalCategory

namespace TensorCat.Grading

/-- **The trivial component of a grading is a tensor subcategory**: it contains the unit object and
is closed under tensor products, subobjects, quotients and duals on both sides. -/
theorem isTensorSubcategory_trivialComponent {G : Type*} [Group G] {C : Type*} [Category C]
    [Preadditive C] [MonoidalCategory C] (γ : Grading G C) :
    γ.trivialComponent.IsMonoidal ∧
      (∀ {X Y : C} (f : X ⟶ Y), Mono f → γ.trivialComponent Y → γ.trivialComponent X) ∧
      (∀ {X Y : C} (f : X ⟶ Y), Epi f → γ.trivialComponent X → γ.trivialComponent Y) ∧
      ∀ X Y : C, Nonempty (ExactPairing X Y) → (γ.trivialComponent X ↔ γ.trivialComponent Y) := by
  have := γ.monoidalPreadditive
  refine ⟨γ.isMonoidal_component_one, fun f _ h => γ.of_mono f h, fun f _ h => γ.of_epi f h,
    fun X Y ⟨_⟩ => ?_⟩
  have hX := γ.of_exactPairing_left (g := 1) X Y
  have hY := γ.of_exactPairing_right (g := 1) X Y
  rw [inv_one] at hX hY
  exact ⟨hY, hX⟩

end TensorCat.Grading
