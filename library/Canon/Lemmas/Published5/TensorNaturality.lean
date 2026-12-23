/-
Naturality of the associator and of tensorators, written with whiskerings.
-/
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Naturality, written with whiskerings

* `Published5.associator_naturality_whisker`: naturality of the associator in its three objects.
* `Published5.ε_whisker_ε`: the isomorphism of the units respects their multiplications.
-/

namespace Published5

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type*} [Category* A] [MonoidalCategory A]

/-- The associator is natural in its three objects. -/
theorem associator_naturality_whisker {x x' y y' z z' : A} (f : x ⟶ x') (g : y ⟶ y')
    (h : z ⟶ z') :
    (f ▷ y ≫ x' ◁ g) ▷ z ≫ (x' ⊗ y') ◁ h ≫ (α_ x' y' z').hom =
      (α_ x y z).hom ≫ f ▷ (y ⊗ z) ≫ x' ◁ (g ▷ z ≫ y' ◁ h) := by
  simp

variable {B : Type*} [Category* B] [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]

/-- The isomorphism of the units respects their multiplications. -/
theorem ε_whisker_ε :
    ε F ▷ 𝟙_ B ≫ F.obj (𝟙_ A) ◁ ε F ≫ η F ▷ F.obj (𝟙_ A) ≫ (λ_ (F.obj (𝟙_ A))).hom =
      (λ_ (𝟙_ B)).hom ≫ ε F := by
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η,
    id_whiskerRight, Category.id_comp, leftUnitor_naturality]

end Published5
