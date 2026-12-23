import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Indecomposable summands of the unit object and their component subcategories

Two indecomposable direct summands `𝟙_i`, `𝟙_j` of the unit object of a monoidal category cut out
the class of the objects fixed by tensoring with `𝟙_i` on the left and with `𝟙_j` on the right,
the objects of the component subcategory `C_ij`.
-/

universe v u

namespace Canon

open CategoryTheory Limits MonoidalCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- An indecomposable direct summand of the unit object, given with its inclusion: the image
`𝟙_i` of a primitive idempotent endomorphism of the unit object.


-/
structure UnitComponent where
  /-- The object `𝟙_i`. -/
  obj : C
  /-- Its inclusion into the unit object. -/
  ι : obj ⟶ 𝟙_ C
  /-- The object is indecomposable. -/
  indecomposable : Indecomposable obj
  /-- The inclusion is that of a direct summand. -/
  split : IsSplitMono ι

variable {C}

namespace UnitComponent

variable (U : UnitComponent C)

instance : IsSplitMono U.ι := U.split

/-- The component subcategory `C_ij = 𝟙_i ⊗ C ⊗ 𝟙_j` of two summands of the unit: the full
subcategory of the objects `X` for which the inclusions induce isomorphisms
`𝟙_i ⊗ X ≅ X ≅ X ⊗ 𝟙_j`.


-/
def component (V : UnitComponent C) : ObjectProperty C :=
  fun X => IsIso (U.ι ▷ X) ∧ IsIso (X ◁ V.ι)

/-- The diagonal component subcategory `C_ii`, a monoidal category with unit object `𝟙_i`. -/
abbrev prop : ObjectProperty C := U.component U

/-- A retraction of the inclusion of the summand. -/
noncomputable def retraction : 𝟙_ C ⟶ U.obj :=
  CategoryTheory.retraction U.ι

theorem ι_retraction : U.ι ≫ U.retraction = 𝟙 U.obj :=
  IsSplitMono.id U.ι

/-- An object lies in `C_ij` exactly when the idempotents of `𝟙_i` and `𝟙_j` act on it as the
identity from the left and from the right. -/
theorem component_iff (V : UnitComponent C) (X : C) : U.component V X ↔
    (U.retraction ≫ U.ι) ▷ X = 𝟙 _ ∧ X ◁ (V.retraction ≫ V.ι) = 𝟙 _ := by
  have h₁ : U.ι ▷ X ≫ U.retraction ▷ X = 𝟙 _ := by simp [← comp_whiskerRight, U.ι_retraction]
  have h₂ : X ◁ V.ι ≫ X ◁ V.retraction = 𝟙 _ := by simp [← whiskerLeft_comp, V.ι_retraction]
  refine ⟨fun ⟨i₁, i₂⟩ => ⟨?_, ?_⟩, fun ⟨e₁, e₂⟩ => ⟨⟨U.retraction ▷ X, h₁, ?_⟩,
    ⟨X ◁ V.retraction, h₂, ?_⟩⟩⟩
  · rw [← cancel_epi (U.ι ▷ X), comp_whiskerRight, reassoc_of% h₁, Category.comp_id]
  · rw [← cancel_epi (X ◁ V.ι), whiskerLeft_comp, reassoc_of% h₂, Category.comp_id]
  · rw [← comp_whiskerRight, e₁]
  · rw [← whiskerLeft_comp, e₂]

/-- Membership in the diagonal component `C_ii`. -/
theorem prop_iff (X : C) : U.prop X ↔
    (U.retraction ≫ U.ι) ▷ X = 𝟙 _ ∧ X ◁ (U.retraction ≫ U.ι) = 𝟙 _ :=
  U.component_iff U X

end UnitComponent

end Canon
