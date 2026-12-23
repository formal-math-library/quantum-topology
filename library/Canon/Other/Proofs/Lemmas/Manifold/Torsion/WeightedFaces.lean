import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Mathlib.Data.Real.Basic

/-!
# Weighted incidence numbers

Incidence numbers that square to zero annihilate every quantity that only depends on the ends of a
chain of two faces. The incidence numbers times a weight are the derivative at zero of the twist by
its exponential.

## Main definitions

* `Canon.BasedChainComplex.weighted`

## Main results

* `Canon.BasedChainComplex.IsSquareZero.sum_mul_eq_zero`
-/

noncomputable section

open Finset

namespace Canon

namespace BasedChainComplex

variable {σ : Type*}

/-- The incidence numbers times the weight: the derivative at zero of the twist by its
exponential. -/
def weighted (d : σ → σ → ℤ) (g : σ → σ → ℝ) (r s : σ) : ℝ :=
  (d r s : ℝ) * g r s

variable [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ}

/-- A quantity that only depends on the ends of a chain of two faces sums to zero against the
products of the incidence numbers. -/
theorem IsSquareZero.sum_mul_eq_zero (hd : IsSquareZero deg d) {r s : σ} (h : deg s = deg r + 2)
    (F : σ → ℝ) (hF : ∀ t t', d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 → F t = F t') :
    ∑ t with deg t = deg r + 1, (d r t : ℝ) * (d t s : ℝ) * F t = 0 := by
  by_cases h0 : ∃ t, d r t ≠ 0 ∧ d t s ≠ 0
  · obtain ⟨t₀, h₁, h₂⟩ := h0
    have e : ∀ t, (d r t : ℝ) * (d t s : ℝ) * F t = ((d r t * d t s : ℤ) : ℝ) * F t₀ := fun t => by
      push_cast
      by_cases ht : d r t = 0 ∨ d t s = 0
      · rcases ht with ht | ht <;> simp [ht]
      · rw [hF t t₀ (fun e => ht (.inl e)) (fun e => ht (.inr e)) h₁ h₂]
    rw [sum_congr rfl fun t _ => e t, ← sum_mul, ← Int.cast_sum, hd r s h, Int.cast_zero, zero_mul]
  · refine sum_eq_zero fun t _ => ?_
    rcases not_and_or.1 (not_exists.1 h0 t) with ht | ht <;> simp [not_not.1 ht]

end BasedChainComplex

end Canon

end
