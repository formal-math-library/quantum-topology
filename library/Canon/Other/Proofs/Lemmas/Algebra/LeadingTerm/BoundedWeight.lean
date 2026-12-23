import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Exponent vectors of bounded weight

When the weight of an exponent vector bounds every coordinate, there are only polynomially many
vectors of each bounded weight.

## Main results

* `AddSubmonoid.exists_finset_card_le_of_weight`
-/

/-- Exponent vectors of bounded weight are polynomially many when the weight bounds the
coordinates. -/
theorem AddSubmonoid.exists_finset_card_le_of_weight {κ : Type*} [Fintype κ]
    (Λ : AddSubmonoid (κ → ℕ)) (w : Λ → ℕ) (c : ℕ) (hw : ∀ (x : Λ) i, (x : κ → ℕ) i ≤ c * w x)
    (n : ℕ) : ∃ s : Finset Λ,
      s.card ≤ (c + 1) ^ Fintype.card κ * (n + 1) ^ Fintype.card κ ∧ ∀ x, w x ≤ n → x ∈ s := by
  classical
  refine ⟨(Fintype.piFinset fun _ : κ => Finset.range (c * n + 1)).subtype (· ∈ Λ), ?_,
    fun x hx => ?_⟩
  · rw [Finset.card_subtype, ← mul_pow]
    refine (Finset.card_filter_le _ _).trans ?_
    simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_left (by nlinarith) _
  · simp only [Finset.mem_subtype, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
    exact fun i => (hw x i).trans (Nat.mul_le_mul_left _ hx)
