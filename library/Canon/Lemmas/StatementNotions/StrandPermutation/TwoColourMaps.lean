/-
The maps by which permutations of parallels act in the theory of two colours.
-/
import Canon.Lemmas.StatementNotions.StrandPermutation.Basic
import Canon.Lemmas.StatementNotions.StrandPermutation.TwoColours

/-!
# The maps of the permutations of parallels in the theory of two colours

In the lasagna algebra of colourings by two colours braids and the exchanges of opposite parallels
act by the action `TwoColours.act`, so every permutation of the parallels acts by it alone.

## Main results

* `StatementNotions.TwoColours.eq_act`.
-/

open scoped Manifold DirectSum
open Metric Lasagna FloerLinks.ColouringTheory

namespace StatementNotions.TwoColours

variable {R : Type} [CommRing R] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}

/-- **A permutation of the parallels acts by no other map** than `act`. -/
theorem eq_act {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d, Module.End R ((colouringTheory ℤˣ R).space (cable T c) d)}
    (hf : IsStrandPermutation.InTheory (colouringTheory ℤˣ R) T σ f) : f = act R T σ := by
  induction hf using IsStrandPermutation.InTheory.induction with
  | braid b E f hE hf =>
    refine funext fun d => LinearMap.ext fun v => DirectSum.of_injective
      (β := fun p => (colouringTheory ℤˣ R).space (cable T _) p) d
      ((hf d v).symm.trans ((of_evaluate_braid hE d v).trans ?_))
    rw [act_keep]
  | exchange i E f hE hf =>
    refine funext fun d => LinearMap.ext fun v => ?_
    have h := DirectSum.of_injective (β := fun p => (colouringTheory ℤˣ R).space (cable T _) p) d
      ((hf d v).symm.trans (of_evaluate_capCup (isExchange_mulSingle _ i) hE d v))
    show v - f d v = _
    rw [h, sub_sub_cancel]
    rfl
  | mul _ _ h₁ h₂ => rw [h₁, h₂, act_mul]

end StatementNotions.TwoColours
