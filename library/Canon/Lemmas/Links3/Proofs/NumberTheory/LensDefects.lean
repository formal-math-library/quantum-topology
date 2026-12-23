import Canon.Lemmas.Knot.CassonGordon.LensDefect
import Canon.Lemmas.Links3.NumberTheory.CotangentSums
import Canon.Published3.Manifold3.LensSpaceDefect
import Canon.Published3.NumberTheory.DedekindRademacherSum

/-!
# The sawtooth sums of the lens spaces `L(N, 2)`

The proof that most twist knots are not slice works with integers: `Knot.LensDefect.sawtooth` is the
sawtooth function of period `N`, multiplied by `2 N`, and `Knot.LensDefect.sawtoothSum` is a sum of
products of two such values.  They are multiples of the official sawtooth function and of the
official Dedekind–Rademacher sum, and the rational number `Knot.LensDefect.defect` is the official
signature defect of `L(N, -2)`, which is the lens space `L(N, 2)` with the other orientation.

## Main results

* `Published3.Links.LensDefects.sawtooth_eq`: the sawtooth functions.
* `Published3.Links.LensDefects.sawtoothSum_eq`: the sums.
* `Published3.Links.LensDefects.defect_eq`: the signature defects.
-/

namespace Published3.Links.LensDefects

open Finset

/-- **The sawtooth functions.**  For `N > 0` the value of `Knot.LensDefect.sawtooth N` at `x` is
`2 N` times the official sawtooth function at `x / N`. -/
theorem sawtooth_eq {N : ℕ} (hN : 0 < N) (x : ℤ) :
    (Knot.LensDefect.sawtooth N x : ℚ) = 2 * N * sawtooth ((x : ℚ) / N) := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hf : Int.fract ((x : ℚ) / N) = ((x % N : ℤ) : ℚ) / N :=
    Int.fract_div_intCast_eq_div_intCast_mod
  rw [Knot.LensDefect.sawtooth, sawtooth, Int.sawtooth, hf]
  by_cases h : x % (N : ℤ) = 0
  · simp [h]
  · rw [if_neg h, if_neg (div_ne_zero (by exact_mod_cast h) hN0)]
    push_cast
    field_simp

/-- **The sums.**  For `N > 0` the sum `Knot.LensDefect.sawtoothSum N k` is `4 N²` times the
official Dedekind–Rademacher sum `s(-2, N; k / N, 0)`. -/
theorem sawtoothSum_eq {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (Knot.LensDefect.sawtoothSum N k : ℚ) =
      4 * N ^ 2 * dedekindRademacherSum (-2) N ((k : ℚ) / N) 0 := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ∀ μ : ℕ, (Knot.LensDefect.sawtooth N μ * Knot.LensDefect.sawtooth N (k - 2 * μ) : ℚ) =
      4 * N ^ 2 * (sawtooth (((-2 : ℤ) : ℚ) * ((μ + 0) / N) + k / N) *
        sawtooth (((μ : ℚ) + 0) / N)) := fun μ => by
    rw [sawtooth_eq hN, sawtooth_eq hN, add_zero, show ((k - 2 * μ : ℤ) : ℚ) / N =
      ((-2 : ℤ) : ℚ) * (μ / N) + k / N by push_cast; ring]
    push_cast
    ring
  have h0 : (Knot.LensDefect.sawtooth N ((0 : ℕ) : ℤ) : ℚ) = 0 := by
    simp [Knot.LensDefect.sawtooth]
  have h2 : Knot.LensDefect.sawtoothSum N k = ∑ μ ∈ Ico 1 N,
      Knot.LensDefect.sawtooth N (μ : ℕ) * Knot.LensDefect.sawtooth N (k - 2 * μ) := by
    refine sum_nbij' Int.toNat (fun μ : ℕ => (μ : ℤ)) (fun l hl => ?_) (fun μ hμ => ?_)
      (fun l hl => ?_) (fun μ _ => Int.toNat_natCast μ) fun l hl => ?_
    · rw [mem_Ico] at hl ⊢
      omega
    · rw [mem_Ico] at hμ ⊢
      omega
    · exact Int.toNat_of_nonneg (by linarith [(mem_Ico.1 hl).1])
    · rw [Int.toNat_of_nonneg (by linarith [(mem_Ico.1 hl).1])]
  rw [h2, dedekindRademacherSum, mul_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, ← h1 0, h0,
    zero_mul, zero_add, Int.cast_sum]
  exact sum_congr rfl fun μ _ => by rw [Int.cast_mul, h1 μ]

/-- **The signature defects.**  For odd `N` the number `Knot.LensDefect.defect N k` is the official
signature defect of the lens space `L(N, -2)` at the `k`-th character, that is, minus the one of
`L(N, 2)`. -/
theorem defect_eq {N : ℕ} (hN : Odd N) (k : ℤ) :
    (Knot.LensDefect.defect N k : ℝ) = lensSpaceDefect N (-2) k ∧
      (Knot.LensDefect.defect N k : ℝ) = -lensSpaceDefect N 2 k := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.pos.ne'
  have hc : IsCoprime (-2 : ℤ) (N : ℤ) := by
    rw [IsCoprime.neg_left_iff, Int.isCoprime_iff_gcd_eq_one]
    exact Nat.coprime_two_left.2 hN
  have hs : ∀ m : ℤ, ∑ s ∈ range N, Int.sawtooth ((s : ℚ) / N) *
      Int.sawtooth (((-2 * s + m : ℤ) : ℚ) / N) = dedekindRademacherSum (-2) N ((m : ℚ) / N) 0 :=
    fun m => sum_congr rfl fun s _ => by
      rw [add_zero, mul_comm, sawtooth, sawtooth, ← mul_div_assoc, ← add_div]
      push_cast
      rfl
  have h : (Knot.LensDefect.defect N k : ℝ) = lensSpaceDefect N (-2) k := by
    have hR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.pos.ne'
    have h0 := sum_cot_mul_cot_mul_sin_sq hN.pos hc 0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h0
    rw [hs, zero_eq_mul, or_iff_right (by positivity), Rat.cast_eq_zero, sub_eq_zero] at h0
    rw [lensSpaceDefect, sum_cot_mul_cot_mul_sin_sq hN.pos hc k, hs, h0, Knot.LensDefect.defect,
      Int.cast_sub, sawtoothSum_eq hN.pos k, sawtoothSum_eq hN.pos 0, Int.cast_natCast]
    push_cast
    field_simp
    ring
  refine ⟨h, h.trans ?_⟩
  rw [lensSpaceDefect, lensSpaceDefect, ← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have hcot : Real.cot (l * ((-2 : ℤ) : ℝ) * Real.pi / N) =
      -Real.cot (l * ((2 : ℤ) : ℝ) * Real.pi / N) := by
    rw [show l * ((-2 : ℤ) : ℝ) * Real.pi / N = -(l * ((2 : ℤ) : ℝ) * Real.pi / N) by
      push_cast; ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg,
      div_neg]
  rw [hcot]
  ring

end Published3.Links.LensDefects
