import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Squares of edges

## Main definitions

* `RefinedNotions.IsEdgeSquare e b a c`: the edge `e` followed by `b` is `a` followed by `c`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace RefinedNotions

variable {X Y : SSet.{u}}

/-- The edge `e` followed by `b` is `a` followed by `c`: a commutative square of edges. -/
def IsEdgeSquare (e b a c : X _⦋1⦌) : Prop :=
  ∃ t t' : X _⦋2⦌, X.δ 2 t = e ∧ X.δ 0 t = b ∧ X.δ 1 t' = X.δ 1 t ∧ X.δ 2 t' = a ∧ X.δ 0 t' = c

/-- Maps keep squares of edges. -/
theorem IsEdgeSquare.map (F : X ⟶ Y) {e b a c : X _⦋1⦌} (h : IsEdgeSquare e b a c) :
    IsEdgeSquare (F.app _ e) (F.app _ b) (F.app _ a) (F.app _ c) := by
  obtain ⟨t, t', h₂, h₀, h₁, h₂', h₀'⟩ := h
  refine ⟨F.app _ t, F.app _ t', ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← δ_naturality_apply, h₂, h₀, h₁, h₂', h₀']

end RefinedNotions
