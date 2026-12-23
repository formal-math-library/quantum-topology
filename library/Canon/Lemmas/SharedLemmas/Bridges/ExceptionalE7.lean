import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.ModularInvariant.SlTwo.Invariant

/-!
# The exceptional matrix of type `E₇` on labels and on shifted labels

The proof of the classification of modular invariants reads the matrix of type `E₇` as a function
`ModularInvariant.SlTwo.candE7` of two natural numbers. The official matrix
`AffineSl2.exceptionalE7` has the labels `0, …, 16`. The function is that matrix, with both labels
shifted by one, extended by zero.

## Main results

* `SharedLemmas.exceptionalE7_apply`: the entries of the matrix are values of the function.
* `SharedLemmas.eq_candE7_iff`: the function is the only extension of the matrix by zero.
-/

open AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas

/-- The entry of the official matrix of type `E₇` at two labels is the value of the function at the
labels shifted by one. -/
theorem exceptionalE7_apply (a b : Fin 17) :
    exceptionalE7 a b = candE7 ((a : ℕ) + 1) ((b : ℕ) + 1) := by
  simp [exceptionalE7, candE7, block, labelVector, Matrix.vecMulVec_apply, ← ite_and, and_comm]

/-- The function of type `E₇` vanishes outside the shifted labels `1, …, 17`. -/
theorem candE7_eq_zero {a b : ℕ} (h : ¬ (a ∈ Finset.Icc 1 17 ∧ b ∈ Finset.Icc 1 17)) :
    candE7 a b = 0 := by
  simp only [Finset.mem_Icc] at h
  simp only [candE7, block, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- A function of two natural numbers is the candidate of type `E₇` exactly when its values at the
shifted labels `1, …, 17` are the entries of the official matrix and all others are zero. -/
theorem eq_candE7_iff {Z : ℕ → ℕ → ℤ} :
    Z = candE7 ↔ (∀ a b : Fin 17, exceptionalE7 a b = Z ((a : ℕ) + 1) ((b : ℕ) + 1)) ∧
      ∀ a b, ¬ (a ∈ Finset.Icc 1 17 ∧ b ∈ Finset.Icc 1 17) → Z a b = 0 := by
  refine ⟨fun h => h ▸ ⟨exceptionalE7_apply, fun _ _ => candE7_eq_zero⟩, fun ⟨h, h₀⟩ => ?_⟩
  ext a b
  by_cases hab : a ∈ Finset.Icc 1 17 ∧ b ∈ Finset.Icc 1 17
  · obtain ⟨⟨ha₁, ha⟩, hb₁, hb⟩ := by simpa only [Finset.mem_Icc] using hab
    have := (h ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩).symm.trans (exceptionalE7_apply _ _)
    simpa only [Nat.sub_add_cancel ha₁, Nat.sub_add_cancel hb₁, Int.cast_inj] using this
  · rw [h₀ a b hab, candE7_eq_zero hab]

end SharedLemmas
