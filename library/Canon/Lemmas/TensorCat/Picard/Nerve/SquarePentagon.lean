/-
Four commutative associativity squares on five vertices force the fifth.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Groupoid

/-!
# The five associativity squares on five vertices

Let morphisms `t a b c : X a b ⊗ X b c ⟶ X a c` of a monoidal groupoid be given on five vertices.
If four of the five associativity squares commute and tensoring with each object is faithful, then
the fifth commutes.

* `CategoryTheory.MonoidalCategory.square_of_squares₀` and the four other cases.
-/

namespace CategoryTheory.MonoidalCategory

variable {P : Type*} [Category P] [MonoidalCategory P] [IsGroupoid P]
  {X₀₁ X₀₂ X₀₃ X₀₄ X₁₂ X₁₃ X₁₄ X₂₃ X₂₄ X₃₄ : P}
  {a : X₀₁ ⊗ X₁₂ ⟶ X₀₂} {b : X₀₁ ⊗ X₁₃ ⟶ X₀₃} {c : X₀₁ ⊗ X₁₄ ⟶ X₀₄} {d : X₀₂ ⊗ X₂₃ ⟶ X₀₃}
  {e : X₀₂ ⊗ X₂₄ ⟶ X₀₄} {f : X₀₃ ⊗ X₃₄ ⟶ X₀₄} {g : X₁₂ ⊗ X₂₃ ⟶ X₁₃} {h : X₁₂ ⊗ X₂₄ ⟶ X₁₄}
  {l : X₁₃ ⊗ X₃₄ ⟶ X₁₄} {m : X₂₃ ⊗ X₃₄ ⟶ X₂₄}

omit [IsGroupoid P] in
private theorem route_left (s₀ : g ▷ X₃₄ ≫ l = (α_ _ _ _).hom ≫ X₁₂ ◁ m ≫ h)
    (s₂ : b ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₁ ◁ l ≫ c) :
    ((α_ X₀₁ X₁₂ X₂₃).hom ≫ X₀₁ ◁ g ≫ b) ▷ X₃₄ ≫ f =
      (α_ (X₀₁ ⊗ X₁₂) X₂₃ X₃₄).hom ≫ (X₀₁ ⊗ X₁₂) ◁ m ≫
        (α_ X₀₁ X₁₂ X₂₄).hom ≫ X₀₁ ◁ h ≫ c := by
  simp only [comp_whiskerRight, Category.assoc, s₂, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, s₀]
  simp

omit [IsGroupoid P] in
private theorem route_right (s₁ : d ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₂ ◁ m ≫ e) :
    (a ▷ X₂₃ ≫ d) ▷ X₃₄ ≫ f =
      (α_ (X₀₁ ⊗ X₁₂) X₂₃ X₃₄).hom ≫ (X₀₁ ⊗ X₁₂) ◁ m ≫ a ▷ X₂₄ ≫ e := by
  rw [comp_whiskerRight, Category.assoc, s₁, whisker_exchange_assoc,
    associator_naturality_left_assoc]

/-- The square without the last vertex. -/
theorem square_of_squares₄ [(tensorRight X₃₄).Faithful]
    (s₀ : g ▷ X₃₄ ≫ l = (α_ _ _ _).hom ≫ X₁₂ ◁ m ≫ h)
    (s₁ : d ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₂ ◁ m ≫ e)
    (s₂ : b ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₁ ◁ l ≫ c)
    (s₃ : a ▷ X₂₄ ≫ e = (α_ _ _ _).hom ≫ X₀₁ ◁ h ≫ c) :
    a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b := by
  refine (tensorRight X₃₄).map_injective ((cancel_mono f).1 ?_)
  change (a ▷ X₂₃ ≫ d) ▷ X₃₄ ≫ f = ((α_ X₀₁ X₁₂ X₂₃).hom ≫ X₀₁ ◁ g ≫ b) ▷ X₃₄ ≫ f
  rw [route_left s₀ s₂, route_right s₁, s₃]

/-- The square without the fourth vertex. -/
theorem square_of_squares₃
    (s₀ : g ▷ X₃₄ ≫ l = (α_ _ _ _).hom ≫ X₁₂ ◁ m ≫ h)
    (s₁ : d ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₂ ◁ m ≫ e)
    (s₂ : b ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₁ ◁ l ≫ c)
    (s₄ : a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b) :
    a ▷ X₂₄ ≫ e = (α_ _ _ _).hom ≫ X₀₁ ◁ h ≫ c := by
  refine (cancel_epi ((X₀₁ ⊗ X₁₂) ◁ m)).1 ((cancel_epi (α_ (X₀₁ ⊗ X₁₂) X₂₃ X₃₄).hom).1 ?_)
  rw [← route_left s₀ s₂, ← route_right s₁, s₄]

/-- The square without the second vertex. -/
theorem square_of_squares₁
    (s₀ : g ▷ X₃₄ ≫ l = (α_ _ _ _).hom ≫ X₁₂ ◁ m ≫ h)
    (s₂ : b ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₁ ◁ l ≫ c)
    (s₃ : a ▷ X₂₄ ≫ e = (α_ _ _ _).hom ≫ X₀₁ ◁ h ≫ c)
    (s₄ : a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b) :
    d ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₂ ◁ m ≫ e := by
  refine (cancel_epi ((a ▷ X₂₃) ▷ X₃₄)).1 ?_
  rw [← comp_whiskerRight_assoc, s₄, route_left s₀ s₂, ← s₃, associator_naturality_left_assoc,
    whisker_exchange_assoc]

/-- The square without the third vertex. -/
theorem square_of_squares₂
    (s₀ : g ▷ X₃₄ ≫ l = (α_ _ _ _).hom ≫ X₁₂ ◁ m ≫ h)
    (s₁ : d ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₂ ◁ m ≫ e)
    (s₃ : a ▷ X₂₄ ≫ e = (α_ _ _ _).hom ≫ X₀₁ ◁ h ≫ c)
    (s₄ : a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b) :
    b ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₁ ◁ l ≫ c := by
  refine (cancel_epi (((α_ X₀₁ X₁₂ X₂₃).hom ≫ X₀₁ ◁ g) ▷ X₃₄)).1 ?_
  have e₁ := route_right (a := a) s₁
  rw [s₄, s₃] at e₁
  rw [← comp_whiskerRight_assoc, Category.assoc, e₁]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, s₀]
  simp

/-- The square without the first vertex. -/
theorem square_of_squares₀ [(tensorLeft X₀₁).Faithful]
    (s₁ : d ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₂ ◁ m ≫ e)
    (s₂ : b ▷ X₃₄ ≫ f = (α_ _ _ _).hom ≫ X₀₁ ◁ l ≫ c)
    (s₃ : a ▷ X₂₄ ≫ e = (α_ _ _ _).hom ≫ X₀₁ ◁ h ≫ c)
    (s₄ : a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b) :
    g ▷ X₃₄ ≫ l = (α_ _ _ _).hom ≫ X₁₂ ◁ m ≫ h := by
  refine (tensorLeft X₀₁).map_injective ((cancel_mono c).1
    ((cancel_epi (α_ X₀₁ (X₁₂ ⊗ X₂₃) X₃₄).hom).1
      ((cancel_epi ((α_ X₀₁ X₁₂ X₂₃).hom ▷ X₃₄)).1 ?_)))
  have e₁ := route_right (a := a) s₁
  rw [s₄, s₃, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, s₂,
    associator_naturality_middle_assoc] at e₁
  simp only [curriedTensor_obj_obj, curriedTensor_obj_map, whiskerLeft_comp, Category.assoc]
  rw [e₁]
  simp

end CategoryTheory.MonoidalCategory
