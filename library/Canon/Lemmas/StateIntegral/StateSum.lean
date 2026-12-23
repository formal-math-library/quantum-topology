import Canon.Lemmas.StateIntegral.Summand
import Mathlib.Data.Nat.ChineseRemainder

/-!
# The factorisation of the state sum

On the locus `g(x ^ N) = 1` both summands of the state sum are periodic, of the coprime periods
`N` and `M`, so the state sum is the product of their sums over a period.

## Main results

* `StateIntegral.stateSum_eq_mul`: the factorisation of the state sum.
-/

open Complex

namespace StateIntegral

variable {A B M N : ℕ} {x y : ℂ}

/-- Reindexing a periodic function along an integer prime to the period. -/
theorem sum_range_mul_of_periodic {F : ℤ → ℂ} (hF : Function.Periodic F (N : ℤ)) (hN : 0 < N)
    {P Q : ℤ} (h : (M : ℤ) * P + N * Q = 1) :
    ∑ a ∈ Finset.range N, F (a * P) = ∑ a ∈ Finset.range N, F a := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hred (c : ℤ) : F c = F ((c % N).toNat : ℕ) := by
    conv_lhs => rw [← Int.emod_add_ediv_mul c N]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne')]
    exact hF.int_mul (c / N) _
  refine Finset.sum_nbij' (fun a : ℕ => ((a * P : ℤ) % N).toNat)
    (fun a : ℕ => ((a * M : ℤ) % N).toNat) ?_ ?_ ?_ ?_ fun a _ => hred _
  · intro a _
    simp only [Finset.mem_range]
    have := Int.emod_lt_of_pos ((a : ℤ) * P) hN'
    omega
  · intro a _
    simp only [Finset.mem_range]
    have := Int.emod_lt_of_pos ((a : ℤ) * M) hN'
    omega
  all_goals
    intro a ha
    simp only [Finset.mem_range] at ha
    have hmod (c : ℤ) (d : ℤ) : c % N * d % N = c * d % N := by simp [Int.mul_emod]
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne'), hmod, mul_assoc, mul_comm (M : ℤ) P]
    rw [show (a : ℤ) * (P * M) = a + (N : ℤ) * (-(a * Q)) by linear_combination (a : ℤ) * h]
    simp [Int.emod_eq_of_lt, ha]

/-- A sum over `range (MN)` of a product of two periodic functions of coprime periods is the
product of the two sums. -/
theorem sum_range_mul_periodic (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {F G : ℕ → ℂ}
    (hF : Function.Periodic F N) (hG : Function.Periodic G M) :
    ∑ k ∈ Finset.range (M * N), F k * G k =
      (∑ a ∈ Finset.range N, F a) * ∑ c ∈ Finset.range M, G c := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hinj : Set.InjOn (fun k : ℕ => (k % N, k % M)) (Finset.range (M * N)) := by
    intro k hk l hl hkl
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    simp only [Prod.mk.injEq] at hkl
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hMN).1 ⟨hkl.2, hkl.1⟩
    exact h.eq_of_lt_of_lt hk hl
  have himg : (Finset.range (M * N)).image (fun k => (k % N, k % M)) =
      Finset.range N ×ˢ Finset.range M := by
    refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      simp [Nat.mod_lt, hM, hN]
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product]
      simp [mul_comm]
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun k _ => by rw [hF.map_mod_nat, hG.map_mod_nat]

/-- Where `g(x ^ N) = 1` the state sum is the product of the sums of the summands over a period. -/
theorem stateSum_eq_mul (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {P Q : ℤ}
    (h : (M : ℤ) * P + N * Q = 1) (hxy : x ^ N = y ^ M) (hx : x ≠ 0) (hx1 : x ^ N ≠ 1)
    (hg : gluingFunction A B (x ^ N) = 1) :
    stateSum A B M N P Q x y =
      (∑ k ∈ Finset.range N, summand A B x (rootOfUnity M N) k) *
        ∑ k ∈ Finset.range M, summand A B y (rootOfUnity N M) k := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact pow_ne_zero N hx (hxy.trans (zero_pow hM.ne'))
  have hF : Function.Periodic (summand A B x (rootOfUnity M N)) (N : ℤ) := fun k => by
    simpa [hg] using summand_add_mul (A := A) (B := B) (isPrimitiveRoot_rootOfUnity hN hMN) hN hx
      hx1 k 1
  have hG : Function.Periodic (summand A B y (rootOfUnity N M)) (M : ℤ) := fun k => by
    simpa [← hxy, hg] using summand_add_mul (A := A) (B := B)
      (isPrimitiveRoot_rootOfUnity hM hMN.symm) hM hy (hxy ▸ hx1) k 1
  have hFP : Function.Periodic (fun k : ℕ => summand A B x (rootOfUnity M N) ((k : ℤ) * P)) N :=
    fun k => by
      simp only [Nat.cast_add, add_mul]
      rw [mul_comm (N : ℤ) P]
      exact hF.int_mul P _
  have hGQ : Function.Periodic (fun k : ℕ => summand A B y (rootOfUnity N M) ((k : ℤ) * Q)) M :=
    fun k => by
      simp only [Nat.cast_add, add_mul]
      rw [mul_comm (M : ℤ) Q]
      exact hG.int_mul Q _
  rw [stateSum, sum_range_mul_periodic hM hN hMN hFP hGQ, sum_range_mul_of_periodic hF hN h,
    sum_range_mul_of_periodic hG hM (M := N) (Q := P) (by linarith)]

end StateIntegral
