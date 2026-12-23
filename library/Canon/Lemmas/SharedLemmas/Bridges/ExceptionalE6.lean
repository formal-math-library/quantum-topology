import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.ModularInvariant.SlTwo.Invariant

/-!
# The exceptional matrix of type `E₆` on labels and on shifted labels

The proof of the classification of modular invariants reads the matrix of type `E₆` as a function
`ModularInvariant.SlTwo.candE6` of two natural numbers. The official matrix
`AffineSl2.exceptionalE6` has the labels `0, …, 10`. The function is that matrix, with both labels
shifted by one, extended by zero.

## Main results

* `SharedLemmas.exceptionalE6_apply`: the entries of the matrix are values of the function.
* `SharedLemmas.eq_candE6_iff`: the function is the only extension of the matrix by zero.
-/

open AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas

/-- The entry of the official matrix at two labels is the value at the labels shifted by one. -/
theorem exceptionalE6_apply (a b : Fin 11) :
    exceptionalE6 a b = candE6 ((a : ℕ) + 1) ((b : ℕ) + 1) := by
  simp [exceptionalE6, candE6, block, labelVector, Matrix.vecMulVec_apply, ← ite_and, and_comm]

/-- The function vanishes outside the shifted labels `1, …, 11`. -/
theorem candE6_eq_zero {a b : ℕ} (h : ¬ (a ∈ Finset.Icc 1 11 ∧ b ∈ Finset.Icc 1 11)) :
    candE6 a b = 0 := by
  simp only [Finset.mem_Icc] at h
  simp only [candE6, block, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- A function of two natural numbers is the candidate of type `E₆` exactly when its values at the
shifted labels `1, …, 11` are the entries of the official matrix and all others are zero. -/
theorem eq_candE6_iff {Z : ℕ → ℕ → ℤ} :
    Z = candE6 ↔ (∀ a b : Fin 11, exceptionalE6 a b = Z ((a : ℕ) + 1) ((b : ℕ) + 1)) ∧
      ∀ a b, ¬ (a ∈ Finset.Icc 1 11 ∧ b ∈ Finset.Icc 1 11) → Z a b = 0 := by
  refine ⟨fun h => h ▸ ⟨exceptionalE6_apply, fun _ _ => candE6_eq_zero⟩, fun ⟨h, h₀⟩ => ?_⟩
  ext a b
  by_cases hab : a ∈ Finset.Icc 1 11 ∧ b ∈ Finset.Icc 1 11
  · obtain ⟨⟨ha₁, ha⟩, hb₁, hb⟩ := by simpa only [Finset.mem_Icc] using hab
    have := (h ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩).symm.trans (exceptionalE6_apply _ _)
    simpa only [Nat.sub_add_cancel ha₁, Nat.sub_add_cancel hb₁, Int.cast_inj] using this
  · rw [h₀ a b hab, candE6_eq_zero hab]

end SharedLemmas
