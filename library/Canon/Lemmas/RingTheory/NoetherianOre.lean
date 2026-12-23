import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Noetherian rings without zero divisors satisfy the Ore condition

Goodearl–Warfield, Corollary 6.7: in a left Noetherian ring without zero divisors any two
non-zero elements have a non-zero common left multiple; symmetrically on the right.
-/

namespace NoetherianOre

variable {R : Type*} [Ring R] [NoZeroDivisors R]

/-- If `a * b ^ (n + 1)` is a left linear combination of `a, a * b, …, a * b ^ n` in a ring
without zero divisors, then `a` and `b` have a non-zero common left multiple. -/
theorem exists_left_multiple_of_sum {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ (n : ℕ) (c : ℕ → R),
      a * b ^ (n + 1) = ∑ i ∈ Finset.range (n + 1), c i * (a * b ^ i) →
      ∃ x y : R, x * a = y * b ∧ x * a ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro c h
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h
    refine ⟨c 0, a, h.symm, ?_⟩
    rw [← h]
    exact mul_ne_zero ha hb
  | succ n ih =>
    intro c h
    rw [Finset.sum_range_succ'] at h
    simp only [pow_zero, mul_one] at h
    have hsum : ∑ i ∈ Finset.range (n + 1), c (i + 1) * (a * b ^ (i + 1)) =
        (∑ i ∈ Finset.range (n + 1), c (i + 1) * (a * b ^ i)) * b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      noncomm_ring
    rw [hsum] at h
    by_cases h0 : c 0 = 0
    · rw [h0, zero_mul, add_zero, pow_succ, ← mul_assoc] at h
      exact ih (fun i => c (i + 1)) (mul_right_cancel₀ hb h)
    · refine ⟨c 0, a * b ^ (n + 1) - ∑ i ∈ Finset.range (n + 1), c (i + 1) * (a * b ^ i), ?_,
        mul_ne_zero h0 ha⟩
      rw [sub_mul, mul_assoc, ← pow_succ, h]
      noncomm_ring

/-- **Goodearl–Warfield, Corollary 6.7 (left form).** In a left Noetherian ring without zero
divisors, any two non-zero elements `a`, `b` have a non-zero common left multiple
`x * a = y * b`. -/
theorem exists_left_multiple [IsNoetherianRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : R, x * a = y * b ∧ x * a ≠ 0 := by
  let f : ℕ →o Submodule R R :=
    ⟨fun n => Submodule.span R (Set.range fun i : Fin (n + 1) => a * b ^ (i : ℕ)), by
      intro m n hmn
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i, lt_of_lt_of_le i.2 (Nat.succ_le_succ hmn)⟩, rfl⟩⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) f
  have hmem : a * b ^ (n + 1) ∈ f n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Submodule.subset_span ⟨Fin.last (n + 1), rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
  refine exists_left_multiple_of_sum ha hb n (fun i => if h : i < n + 1 then c ⟨i, h⟩ else 0) ?_
  rw [← hc, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul]

/-- **Goodearl–Warfield, Corollary 6.7 (right form).** In a right Noetherian ring without zero
divisors (right Noetherian: the opposite ring is left Noetherian), any two non-zero elements
`a`, `b` have a non-zero common right multiple `a * x = b * y`. -/
theorem exists_right_multiple [IsNoetherianRing Rᵐᵒᵖ] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : R, a * x = b * y ∧ a * x ≠ 0 := by
  obtain ⟨x, y, h, hne⟩ := exists_left_multiple (R := Rᵐᵒᵖ)
    (a := MulOpposite.op a) (b := MulOpposite.op b)
    (by simpa using ha) (by simpa using hb)
  refine ⟨x.unop, y.unop, ?_, ?_⟩
  · simpa using congrArg MulOpposite.unop h
  · intro h0
    apply hne
    apply MulOpposite.unop_injective
    simpa using h0

end NoetherianOre
