import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdge

/-!
# The degenerate edge of a coded tensor category

The collage on `[1]` degenerate on a coded tensor category is, on the nose, the collage of its
regular bimodule category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial

namespace Canon.Collage

universe w

attribute [local instance] BimoduleCategory.regular

variable {k : Type w} [Field k] (A : FiniteCode k) [MonoidalCategory A.Obj]
  [MonoidalPreadditive A.Obj] [MonoidalLinear k A.Obj]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorRight X)]

/-- The degenerate edge of a coded tensor category is the edge of its regular bimodule
category. -/
theorem point_pullback_degenerate :
    (point A).pullback (SimplexCategory.σ 0 : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌) = edge A A A := by
  refine ext_of_heq (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) (fun i ↦ ?_)
    (fun {i j l p} h h' h'' ↦ ?_) (fun {i j} h ↦ ?_) fun {i j} h ↦ ?_
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

end Canon.Collage

end
