/-
Finite and locally finite abelian categories.
-/
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.CategoryTheory.Linear.FiniteAbelian

/-!
# Finite abelian categories

A finite abelian category is a locally finite one with enough projectives and finitely many simple
objects up to isomorphism.

## Main results

* `SharedLemmasB.FiniteLinearCategories.isFiniteAbelian_iff`: the two notions compared.
-/

universe u u' v

open CategoryTheory

namespace SharedLemmasB.FiniteLinearCategories

/-- A linear abelian category is finite exactly when it is locally finite, has enough projectives
and has finitely many simple objects up to isomorphism. -/
theorem isFiniteAbelian_iff (k : Type u') [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] :
    IsFiniteAbelian k C ↔ IsLocallyFiniteAbelian k C ∧ EnoughProjectives C ∧
      ∃ S : Finset C, ∀ X : C, Simple X → ∃ Y ∈ S, Nonempty (X ≅ Y) :=
  ⟨fun h => ⟨⟨h.1, h.2⟩, h.3, h.4⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

end SharedLemmasB.FiniteLinearCategories
