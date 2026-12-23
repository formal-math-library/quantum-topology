import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Retracts of weak equivalences of simplicial sets

A map which is a retract, up to weak equivalences of its source and target, of a weak equivalence
is a weak equivalence.

## Main results

* `Canon.IsWeakEquivalence.of_weakRetract`, and its case `Canon.IsWeakEquivalence.of_retract`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.IsWeakEquivalence

/-- A map `g` with maps to and back from a weak equivalence `g'` whose two composites are weak
equivalences is a weak equivalence. -/
theorem of_weakRetract {X Y X' Y' : SSet.{0}} {g : X ⟶ Y} {g' : X' ⟶ Y'} {i : X ⟶ X'}
    {r : X' ⟶ X} {i' : Y ⟶ Y'} {r' : Y' ⟶ Y} (hir : IsWeakEquivalence (i ≫ r))
    (hir' : IsWeakEquivalence (i' ≫ r')) (wi : i ≫ g' = g ≫ i') (wr : r ≫ g = g' ≫ r')
    (h : IsWeakEquivalence g') : IsWeakEquivalence g := by
  intro Z hZ
  have comp : ∀ {A B C : SSet.{0}} (a : A ⟶ B) (b : B ⟶ C),
      SSet.mapπ₀ ((MonoidalClosed.pre (a ≫ b)).app Z) =
        SSet.mapπ₀ ((MonoidalClosed.pre a).app Z) ∘ SSet.mapπ₀ ((MonoidalClosed.pre b).app Z) :=
    fun {_ _ _} a b ↦ funext (π₀_ihom_induction fun u ↦ by
      simp only [Function.comp_apply, mapπ₀_pre_ihomVertex, Category.assoc])
  have e := hir' Z hZ
  have e' := hir Z hZ
  rw [comp] at e e'
  refine ⟨?_, ?_⟩
  · refine Function.Injective.of_comp (f := SSet.mapπ₀ ((MonoidalClosed.pre r).app Z)) ?_
    rw [← comp, wr, comp]
    exact (h Z hZ).1.comp e.1.of_comp
  · refine Function.Surjective.of_comp (g := SSet.mapπ₀ ((MonoidalClosed.pre i').app Z)) ?_
    rw [← comp, ← wi, comp]
    exact e'.2.of_comp.comp (h Z hZ).2

/-- Weak equivalences are stable under retracts. -/
theorem of_retract {X Y X' Y' : SSet.{0}} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (e : RetractArrow g g') (h : IsWeakEquivalence g') : IsWeakEquivalence g :=
  of_weakRetract (e.retract_left ▸ of_isIso _) (e.retract_right ▸ of_isIso _) e.i_w e.r_w h

end Canon.IsWeakEquivalence
