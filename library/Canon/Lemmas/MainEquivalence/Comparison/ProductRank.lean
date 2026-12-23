import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Graded spaces with a product of small dimension

Let `n` graded vector spaces of the same dimensions have a product of total dimension at most `n`
that is not zero in degree `0`.  Then each of them is a line in degree `0`.

## Main results

* `SatakeTheory.MainEquivalence.finrank_eq_one_of_pi_equiv`
-/

open Module

namespace SatakeTheory.MainEquivalence

variable {k : Type*} [Field k] {n : ℕ} {V : Fin n → ℤ → Type*} [∀ j p, AddCommGroup (V j p)]
  [∀ j p, Module k (V j p)] {W : ℤ → Type*} [∀ p, AddCommGroup (W p)] [∀ p, Module k (W p)]
  [∀ p, Module.Finite k (W p)]

/-- **Each of `n` graded spaces of the same dimensions** is a line in degree `0`, if their product
has total dimension at most `n` and is not zero in degree `0`. -/
theorem finrank_eq_one_of_pi_equiv (e : ∀ p, Nonempty ((∀ j, V j p) ≃ₗ[k] W p))
    (hV : ∀ i j p, Nonempty (V i p ≃ₗ[k] V j p)) (h₀ : Nontrivial (W 0))
    (hW : ∀ s : Finset ℤ, ∑ p ∈ s, finrank k (W p) ≤ n) (i : Fin n) :
    finrank k (V i 0) = 1 ∧ ∀ p ≠ 0, ∀ v : V i p, v = 0 := by
  have hfin (j p) : Module.Finite k (V j p) :=
    have := Module.Finite.equiv (e p).some.symm
    .of_surjective (LinearMap.proj (R := k) (φ := fun j => V j p) j) (Function.surjective_eval _)
  have key (p) : finrank k (W p) = n * finrank k (V i p) := by
    rw [← (e p).some.finrank_eq, finrank_pi_fintype,
      Finset.sum_congr rfl fun j _ => (hV j i p).some.finrank_eq]
    simp
  have hn : 0 < n := i.pos
  have h₁ (s : Finset ℤ) : ∑ p ∈ s, finrank k (V i p) ≤ 1 := by
    have h := hW s
    simp only [key, ← Finset.mul_sum] at h
    exact Nat.le_of_mul_le_mul_left (h.trans_eq (mul_one n).symm) hn
  have h₂ : finrank k (V i 0) = 1 := by
    refine le_antisymm (by simpa using h₁ {0}) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
    have := finrank_pos (R := k) (M := W 0)
    simp [key, h] at this
  refine ⟨h₂, fun p hp v => ?_⟩
  have h := h₁ {p, 0}
  rw [Finset.sum_pair hp, h₂] at h
  have := finrank_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ h))
  exact Subsingleton.elim _ _

end SatakeTheory.MainEquivalence
