import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums of residues of multiples and their reciprocity

For coprime positive `M` and `N` the sums `∑ j * (M j mod N)` over `j < N` and `∑ i * (N i mod M)`
over `i < M` satisfy a reciprocity law, which is that of Dedekind sums with the sawtooth function
expanded.

## Main results

* `Nat.sum_range_mul_mod_reciprocity`: the reciprocity law.
-/

open Finset

namespace Nat

/-- Reindexing by multiplication with a number prime to the modulus. -/
theorem sum_range_mul_mod {α : Type*} [AddCommMonoid α] {M N : ℕ} (hN : 0 < N)
    (hMN : M.Coprime N) (F : ℕ → α) : ∑ j ∈ range N, F (M * j % N) = ∑ j ∈ range N, F j := by
  have hinj : Set.InjOn (fun j => M * j % N) (range N) := fun a ha b hb h => by
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact (Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.gcd_comm] using hMN) h).eq_of_lt_of_lt
      ha hb
  have himg : (range N).image (fun j => M * j % N) = range N :=
    eq_of_subset_of_card_le (fun p hp => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hp
      exact mem_range.2 (Nat.mod_lt _ hN)) (by rw [card_image_of_injOn hinj])
  conv_rhs => rw [← himg, sum_image hinj]

/-- The sum of the squares below `n`. -/
theorem six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ j ∈ range n, (j : ℤ) ^ 2 = (n - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Twice the sum of the numbers below `n`. -/
theorem two_mul_sum_range (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The lattice-point count below the line of slope `M / N`, weighted by height. -/
theorem sum_range_div_mul_succ {M N : ℕ} (hN : 0 < N) (hMN : M.Coprime N) :
    ∑ j ∈ range N, ((M * j / N : ℕ) : ℤ) * ((M * j / N : ℕ) + 1) =
      2 * ∑ i ∈ range M, (i : ℤ) * (N - 1 - (N * i / M : ℕ)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hflt : ∀ j ∈ range N, M * j / N < M := fun j hj =>
    Nat.div_lt_of_lt_mul ((Nat.mul_lt_mul_left hM).2 (mem_range.1 hj) |>.trans_eq (mul_comm M N))
  have h1 : ∀ j ∈ range N, ((M * j / N : ℕ) : ℤ) * ((M * j / N : ℕ) + 1) =
      2 * ∑ i ∈ range M, if i ≤ M * j / N then (i : ℤ) else 0 := fun j hj => by
    have hf : (range M).filter (fun i => i ≤ M * j / N) = range (M * j / N + 1) := by
      ext i
      have := hflt j hj
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, hf, two_mul_sum_range]
    push_cast
    ring
  rw [sum_congr rfl h1, ← Finset.mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  have hiM := mem_range.1 hi
  have hf : (range N).filter (fun j => i ≤ M * j / N) = Ico (N * i / M + 1) N := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico, Nat.add_one_le_iff, Nat.le_div_iff_mul_le hN,
      Nat.div_lt_iff_lt_mul hM]
    constructor
    · rintro ⟨hj, hle⟩
      refine ⟨lt_of_le_of_ne (by rw [mul_comm N i, mul_comm j M]; exact hle) fun heq => ?_, hj⟩
      have hd : N ∣ j := (Nat.Coprime.dvd_of_dvd_mul_left hMN.symm
        ⟨i, by rw [heq, mul_comm]⟩)
      have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hd hj
      rw [hj0, Nat.zero_mul] at heq
      exact absurd heq (Nat.mul_pos hN hi0).ne'
    · rintro ⟨hlt, hj⟩
      exact ⟨hj, by rw [mul_comm i N, mul_comm M j]; exact hlt.le⟩
  have hg : N * i / M + 1 ≤ N :=
    Nat.div_lt_of_lt_mul ((Nat.mul_lt_mul_left hN).2 hiM |>.trans_eq (mul_comm N M))
  rw [← sum_filter, hf, sum_const, card_Ico, nsmul_eq_mul, Nat.cast_sub hg]
  push_cast
  ring

/-- **Reciprocity** of the sums of residues of multiples. -/
theorem sum_range_mul_mod_reciprocity {M N : ℕ} (hN : 0 < N) (hMN : M.Coprime N) :
    12 * (M : ℤ) ^ 2 * ∑ j ∈ range N, (j : ℤ) * (M * j % N : ℕ) +
        12 * (N : ℤ) ^ 2 * ∑ i ∈ range M, (i : ℤ) * (N * i % M : ℕ) + 9 * M ^ 2 * N ^ 2 =
      M * N * ((M : ℤ) ^ 2 + N ^ 2 + 1) + 3 * M ^ 2 * N ^ 2 * (M + N) := by
  have hr (a b : ℕ) : ((a % b : ℕ) : ℤ) = a - b * (a / b : ℕ) := by
    rw [eq_sub_iff_add_eq']
    exact_mod_cast Nat.div_add_mod a b
  have hdot (a b : ℕ) : ∑ j ∈ range b, (j : ℤ) * (a * j % b : ℕ) =
      a * ∑ j ∈ range b, (j : ℤ) ^ 2 - b * ∑ j ∈ range b, (j : ℤ) * (a * j / b : ℕ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hr, Nat.cast_mul]
    ring
  have hS : (M : ℤ) * ∑ j ∈ range N, (j : ℤ) - N * ∑ j ∈ range N, ((M * j / N : ℕ) : ℤ) =
      ∑ j ∈ range N, (j : ℤ) := by
    conv_rhs => rw [← sum_range_mul_mod hN hMN fun r => (r : ℤ)]
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hr, Nat.cast_mul]
  have hQ : (M : ℤ) ^ 2 * ∑ j ∈ range N, (j : ℤ) ^ 2 -
      2 * M * N * ∑ j ∈ range N, (j : ℤ) * (M * j / N : ℕ) +
        (N : ℤ) ^ 2 * ∑ j ∈ range N, ((M * j / N : ℕ) : ℤ) ^ 2 =
      ∑ j ∈ range N, (j : ℤ) ^ 2 := by
    conv_rhs => rw [← sum_range_mul_mod hN hMN fun r => (r : ℤ) ^ 2]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hr, Nat.cast_mul]
    ring
  have hC : (∑ j ∈ range N, ((M * j / N : ℕ) : ℤ) ^ 2) + ∑ j ∈ range N, ((M * j / N : ℕ) : ℤ) =
      2 * (((N : ℤ) - 1) * ∑ i ∈ range M, (i : ℤ) -
        ∑ i ∈ range M, (i : ℤ) * (N * i / M : ℕ)) := by
    rw [← sum_add_distrib, Finset.mul_sum _ _ ((N : ℤ) - 1), ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun j _ => by ring) ((sum_range_div_mul_succ hN hMN).trans ?_)
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  rw [hdot, hdot]
  linear_combination 6 * (M : ℤ) * hQ - 6 * (M : ℤ) * N ^ 2 * hC - 6 * (M : ℤ) * N * hS +
    (M : ℤ) * (M ^ 2 + 1) * six_mul_sum_range_sq N + 2 * (N : ℤ) ^ 3 * six_mul_sum_range_sq M +
    3 * (M : ℤ) * N * (M - 1) * two_mul_sum_range N -
    6 * (M : ℤ) * N ^ 2 * (N - 1) * two_mul_sum_range M

end Nat
