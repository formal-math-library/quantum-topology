/-
Monoidal structures on a functor are determined by their tensor isomorphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Equality of monoidal structures on a functor

* `Published5.monoidal_ext`: two monoidal structures on a functor with the same morphisms
  `F X ⊗ F Y ⟶ F (X ⊗ Y)` are equal.
-/

namespace Published5

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D}

/-- Two lax monoidal structures on a functor with the same morphisms are equal. -/
theorem laxMonoidal_ext {s t : F.LaxMonoidal} (h : s.ε = t.ε) (h' : ∀ X Y, s.μ X Y = t.μ X Y) :
    s = t := by
  cases s
  cases t
  cases h
  cases funext fun X => funext (h' X)
  rfl

/-- Two oplax monoidal structures on a functor with the same morphisms are equal. -/
theorem oplaxMonoidal_ext {s t : F.OplaxMonoidal} (h : s.η = t.η)
    (h' : ∀ X Y, s.δ X Y = t.δ X Y) : s = t := by
  cases s
  cases t
  cases h
  cases funext fun X => funext (h' X)
  rfl

/-- The unit morphism of a monoidal functor is determined by the tensor morphisms. -/
theorem ε_eq_of_μ_eq (s t : F.Monoidal)
    (h : ∀ X Y, s.toLaxMonoidal.μ X Y = t.toLaxMonoidal.μ X Y) :
    s.toLaxMonoidal.ε = t.toLaxMonoidal.ε := by
  have h1 : s.toLaxMonoidal.ε ▷ F.obj (𝟙_ C) = t.toLaxMonoidal.ε ▷ F.obj (𝟙_ C) := by
    have h2 := s.toLaxMonoidal.left_unitality (𝟙_ C)
    have h3 := t.toLaxMonoidal.left_unitality (𝟙_ C)
    rw [h3, h, ← Category.assoc, ← Category.assoc, cancel_mono] at h2
    have h4 : IsIso (t.toLaxMonoidal.μ (𝟙_ C) (𝟙_ C)) := ⟨_, t.μ_δ _ _, t.δ_μ _ _⟩
    exact ((cancel_mono _).1 h2).symm
  have h5 : IsIso s.toLaxMonoidal.ε := ⟨_, s.ε_η, s.η_ε⟩
  have h6 : s.toLaxMonoidal.ε ▷ 𝟙_ D = t.toLaxMonoidal.ε ▷ 𝟙_ D := by
    rw [← cancel_mono (F.obj (𝟙_ C) ◁ s.toLaxMonoidal.ε), ← whisker_exchange, ← whisker_exchange,
      h1]
  rw [← cancel_epi (ρ_ (𝟙_ D)).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, h6]

/-- Two monoidal structures on a functor with the same tensor morphisms are equal. -/
theorem monoidal_ext {s t : F.Monoidal}
    (h : ∀ X Y, s.toLaxMonoidal.μ X Y = t.toLaxMonoidal.μ X Y) : s = t := by
  have h1 := ε_eq_of_μ_eq s t h
  have h2 (X Y) : s.toOplaxMonoidal.δ X Y = t.toOplaxMonoidal.δ X Y := by
    have h3 := s.δ_μ X Y
    have h4 := t.μ_δ X Y
    rw [← Category.comp_id (s.toOplaxMonoidal.δ X Y), ← h4, ← h, reassoc_of% h3]
  have h5 : s.toOplaxMonoidal.η = t.toOplaxMonoidal.η := by
    have h3 := s.η_ε
    have h4 := t.ε_η
    rw [← Category.comp_id s.toOplaxMonoidal.η, ← h4, ← h1, reassoc_of% h3]
  have h6 : s.toLaxMonoidal = t.toLaxMonoidal := laxMonoidal_ext h1 h
  have h7 : s.toOplaxMonoidal = t.toOplaxMonoidal := oplaxMonoidal_ext h5 h2
  cases s
  cases t
  cases h6
  cases h7
  rfl

end Published5
