import Canon.Lemmas.SatakeTheory.Existence.Duals.DualFunctor
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Duals of non-trivial simple objects have no invariants

In a monoidal preadditive category with a simple unit, an invariant of the dual of a simple object
is a map from the object to the unit.  It vanishes when the object is not the unit.

## Main results

* `SatakeTheory.eq_zero_of_simple_dual`: there are no invariants.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite Limits RibbonCategory

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasKernels C]

/-- **The dual of a simple object other than the unit has no invariants.** -/
theorem eq_zero_of_simple_dual [Simple (𝟙_ C)] {V : C} [Simple V] (hV : IsEmpty (V ≅ 𝟙_ C))
    (f : 𝟙_ C ⟶ (opRightDualFunctor C).obj (op V)) : f = 0 := by
  refine dual_hom_ext ?_
  have h : (λ_ V).inv ≫ pairBy f = 0 := by
    by_contra h
    have := isIso_of_hom_simple h
    exact hV.false (asIso ((λ_ V).inv ≫ pairBy f))
  have h₀ : pairBy (0 : 𝟙_ C ⟶ (opRightDualFunctor C).obj (op V)) = 0 := by
    simp [pairBy]
  rw [h₀]
  exact (cancel_epi (λ_ V).inv).1 (h.trans comp_zero.symm)

end SatakeTheory
