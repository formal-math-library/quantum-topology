import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Lifting monoidal functors to full monoidal subcategories

A strong monoidal functor with values in a monoidal property of objects lifts to a strong monoidal
functor to its full subcategory, and the forgetful comparison is monoidal.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) [F.Monoidal]
  (hF : ∀ X, P (F.obj X))

/-- The monoidal structure of the lift of a monoidal functor to a full monoidal subcategory. -/
@[instance_reducible]
noncomputable def liftMonoidal : (P.lift F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso X Y := P.isoMk (Functor.Monoidal.μIso F X Y)
      μIso_hom_natural_left f X' := by ext; exact μ_natural_left F f X'
      μIso_hom_natural_right X' f := by ext; exact μ_natural_right F X' f
      associativity X Y Z := by ext; exact associativity F X Y Z
      left_unitality X := by ext; exact left_unitality F X
      right_unitality X := by ext; exact right_unitality F X }

/-- The braided structure of the lift of a braided functor to a full monoidal subcategory. -/
@[instance_reducible]
noncomputable def liftBraided {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (P : ObjectProperty D)
    [P.IsMonoidal] (F : C ⥤ D) [F.Braided] (hF : ∀ X, P (F.obj X)) : (P.lift F hF).Braided :=
  { liftMonoidal P F hF with
    braided := fun X Y ↦ by ext; exact Functor.LaxBraided.braided (F := F) X Y }

end Canon
