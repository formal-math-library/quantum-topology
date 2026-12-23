import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Derivations keep the Jacobson radical

A derivation of a finite-dimensional algebra over a field of characteristic zero maps the Jacobson
radical to itself.

## Main results

* `StatementNotions.SmallHopf.mem_jacobson_of_leibniz`
-/

open Finset
open scoped Nat

namespace StatementNotions.SmallHopf

section

variable {H : Type*} [Ring H] {D : H →+ H} (hD : ∀ a b, D (a * b) = D a * b + a * D b)

include hD

/-- The general Leibniz rule. -/
theorem iterate_mul_of_leibniz (n : ℕ) (a b : H) :
    D^[n] (a * b) = ∑ p ∈ antidiagonal n, n.choose p.1 • (D^[p.1] a * D^[p.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hD, smul_add,
      sum_add_distrib]
    rw [add_comm]
    refine congrArg (_ + ·) (sum_congr rfl fun p hp => ?_)
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hp).symm]

/-- Derivatives of powers modulo an ideal. -/
theorem mk_iterate_pow {J : Ideal H} [J.IsTwoSided] {a : H} (ha : a ∈ J) (n : ℕ) :
    (∀ m < n, D^[m] (a ^ n) ∈ J) ∧
      Ideal.Quotient.mk J (D^[n] (a ^ n)) = n ! • Ideal.Quotient.mk J (D a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key (p : ℕ × ℕ) (h : p.1 = 0 ∨ p.2 < n) (c : ℕ) :
        c • (D^[p.1] a * D^[p.2] (a ^ n)) ∈ J := by
      refine nsmul_mem ?_ _
      rcases h with h | h
      · rw [h]
        exact J.mul_mem_right _ ha
      · exact J.mul_mem_left _ (ih.1 _ h)
    rw [pow_succ']
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [iterate_mul_of_leibniz hD]
      exact sum_mem fun p hp => key p (by have := mem_antidiagonal.1 hp; omega) _
    · rw [iterate_mul_of_leibniz hD, map_sum, sum_eq_single_of_mem (1, n) (by simp [add_comm])
        fun p hp hp' => Ideal.Quotient.eq_zero_iff_mem.2 (key p (by
          have := mem_antidiagonal.1 hp
          by_contra! h
          exact hp' (Prod.ext (by dsimp; omega) (by dsimp; omega))) _)]
      rw [map_nsmul, map_mul, ih.2, Nat.choose_one_right, mul_smul_comm, smul_smul,
        Nat.factorial_succ, pow_succ']
      rfl

end

variable {k H : Type*} [Field k] [Ring H]

/-- **Derivations keep the Jacobson radical** of a finite-dimensional algebra in characteristic
zero. -/
theorem mem_jacobson_of_leibniz [Algebra k H] [CharZero k] [Module.Finite k H] (D : H →ₗ[k] H)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) {a : H} (ha : a ∈ Ring.jacobson H) :
    D a ∈ Ring.jacobson H := by
  have : IsArtinianRing H := .of_finite k H
  obtain ⟨n, hn⟩ : IsNilpotent (Ring.jacobson H) :=
    Ideal.jacobson_bot (R := H) ▸ IsArtinianRing.isNilpotent_jacobson_bot
  have key {b : H} (hb : b ∈ Ring.jacobson H) : D b ^ n ∈ Ring.jacobson H := by
    have h := (mk_iterate_pow (D := D.toAddMonoidHom) hD hb n).2
    have hb' : b ^ n = 0 := by
      have := Ideal.pow_mem_pow hb n
      rwa [hn] at this
    rw [hb', iterate_map_zero, map_zero, ← map_pow, ← map_nsmul, eq_comm,
      Ideal.Quotient.eq_zero_iff_mem, ← Nat.cast_smul_eq_nsmul k, Algebra.smul_def] at h
    have h' := Ideal.mul_mem_left _ (algebraMap k H (n ! : k)⁻¹) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), map_one,
      one_mul] at h'
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hy : IsNilpotent (y * D a) := by
    refine ⟨n * n, ?_⟩
    have h : (y * D a) ^ n ∈ Ring.jacobson H := by
      have h := key (Ideal.mul_mem_left _ y ha)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow] at h ⊢
      rw [hD, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ (D y) ha),
        zero_add] at h
      exact h
    have h' := Ideal.pow_mem_pow h n
    rw [hn, ← pow_mul] at h'
    exact h'
  obtain ⟨z, hz⟩ := hy.isUnit_one_add.exists_left_inv
  refine ⟨z, ?_⟩
  rw [mul_add, mul_one] at hz
  rw [Ideal.mem_bot, mul_assoc, add_comm, hz, sub_self]

end StatementNotions.SmallHopf
