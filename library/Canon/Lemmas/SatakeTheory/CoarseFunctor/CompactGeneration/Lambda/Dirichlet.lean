/-
Simultaneous approximation of integers by multiples of one large number.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous approximation by multiples of a large scale

Finitely many integers, one of them large, are up to a small proportion of a large rational number
`s` integral multiples of `s`, not all of them zero.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_scale`
-/

namespace SatakeTheory.CoarseFunctor.Lambda

variable {ι : Type*} [Fintype ι]

/-- **Dirichlet's approximation theorem for integers**: of the multiples of the `d i` by `1`, ..,
`Q ^ n` one is near to multiples of `N`. -/
theorem exists_mul_near (d : ι → ℤ) {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧ ∃ p : ι → ℤ, ∀ i, |q * d i - p i * N| * Q < N := by
  classical
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  let box : Fin (Q ^ Fintype.card ι + 1) → ι → Fin Q := fun j i =>
    ⟨((j * d i % N * Q) / N).toNat, by
      rw [Int.toNat_lt_of_ne_zero hQ.ne']
      refine Int.ediv_lt_of_lt_mul hN' ?_
      rw [mul_comm (Q : ℤ)]
      exact mul_lt_mul_of_pos_right (Int.emod_lt_of_pos _ hN') hQ'⟩
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, by omega, fun i => b * d i / N - a * d i / N, fun i => ?_⟩
  have h1 := congrArg Fin.val (congrFun h i)
  have h2 : ∀ j : Fin (Q ^ Fintype.card ι + 1), 0 ≤ j * d i % N * Q / N := fun j =>
    Int.ediv_nonneg (mul_nonneg (Int.emod_nonneg _ hN'.ne') hQ'.le) hN'.le
  have h3 : a * d i % N * Q / N = b * d i % N * Q / N := by
    rw [← Int.toNat_of_nonneg (h2 a), ← Int.toNat_of_nonneg (h2 b)]
    exact congrArg _ h1
  have h4 : ((b - a : ℕ) : ℤ) * d i - (b * d i / N - a * d i / N) * N =
      b * d i % N - a * d i % N := by
    rw [Int.emod_def, Int.emod_def, Nat.cast_sub hlt.le]
    ring
  rw [h4]
  have h5 := Int.emod_add_mul_ediv (a * d i % N * Q) N
  have h6 := Int.emod_add_mul_ediv (b * d i % N * Q) N
  have h7 := Int.emod_nonneg (a * d i % N * Q) hN'.ne'
  have h8 := Int.emod_nonneg (b * d i % N * Q) hN'.ne'
  have h9 := Int.emod_lt_of_pos (a * d i % N * Q) hN'
  have h10 := Int.emod_lt_of_pos (b * d i % N * Q) hN'
  rw [h3] at h5
  rw [← abs_of_pos hQ', ← abs_mul, abs_lt, sub_mul]
  constructor <;> linarith

/-- **Simultaneous approximation by multiples of a large scale.** -/
theorem exists_scale {Q : ℕ} (hQ : 0 < Q) (S : ℚ) :
    ∃ M : ℤ, ∀ d : ι → ℤ, (∃ i, M ≤ |d i|) →
      ∃ s : ℚ, S ≤ s ∧ 0 < s ∧ ∃ p : ι → ℤ, (∃ i, p i ≠ 0) ∧ ∀ i, |d i - p i * s| ≤ s / Q := by
  obtain ⟨M, hM⟩ := exists_nat_ge (S * Q ^ Fintype.card ι)
  refine ⟨M + 1, fun d ⟨i₀, hi₀⟩ => ?_⟩
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => (d i).natAbs)
    Finset.univ_nonempty
  set N := (d j).natAbs with hNdef
  have hN : M + 1 ≤ N := by
    have h1 := hj i₀ (Finset.mem_univ _)
    rw [Int.abs_eq_natAbs] at hi₀
    omega
  obtain ⟨q, hq, hqQ, p, hp⟩ := exists_mul_near d (N := N) (by omega) hQ
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hN' : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
  refine ⟨N / q, ?_, div_pos hN' hq', p, ⟨j, fun h => ?_⟩, fun i => ?_⟩
  · rw [le_div_iff₀ hq']
    rcases le_or_gt S 0 with hS | hS
    · exact (mul_nonpos_of_nonpos_of_nonneg hS hq'.le).trans hN'.le
    · calc S * q ≤ S * Q ^ Fintype.card ι :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ) hS.le
        _ ≤ M := hM
        _ ≤ N := by exact_mod_cast (by omega : M ≤ N)
  · have h1 := hp j
    rw [h, zero_mul, sub_zero, abs_mul, Nat.abs_cast, Int.abs_eq_natAbs, ← hNdef] at h1
    have h2 : q * N * Q < N := by exact_mod_cast h1
    have h3 : N ≤ q * N * Q := by
      calc N = 1 * N * 1 := by ring
        _ ≤ q * N * Q := Nat.mul_le_mul (Nat.mul_le_mul_right _ hq) hQ
    omega
  · have h1 : |(q * d i - p i * N : ℚ)| * Q < N := by exact_mod_cast hp i
    rw [show (d i - p i * (N / q) : ℚ) = (q * d i - p i * N) / q by field_simp, abs_div,
      abs_of_pos hq', div_div, div_le_div_iff₀ hq' (mul_pos hq' hQ')]
    have h2 : |(q * d i - p i * N : ℚ)| * Q * q ≤ N * q := mul_le_mul_of_nonneg_right h1.le hq'.le
    linarith

end SatakeTheory.CoarseFunctor.Lambda
