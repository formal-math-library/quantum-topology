/-
The closed form of the phase of a level.
-/
import Canon.Lemmas.GaussSum.ChirpSumValue
import Canon.Lemmas.GaussSum.TorusFourier
import Canon.WRT.SpinRefinement

/-!
# The closed form of the phase of a level

For `r ≥ 2` the number `D` is `√(r/2) / sin (π / r)` and the phase `ζ` of the level `r` is
`exp (3 π i (r - 2) / (4 r))`, by the value of the quadratic Gauss sum of the modulus `2 r`.

## Main results

* `WRT.levelNorm_eq`
* `WRT.levelPhase_eq_exp`
-/

noncomputable section

open Complex Finset GaussSum
open scoped ComplexConjugate

namespace WRT

variable {r : ℕ}

/-- The phase `exp (π i n² / (2 r))`. -/
private def halfChirp (r : ℕ) (n : ℤ) : ℂ := conj (chirp (2 * r) n)

private theorem halfChirp_def (r : ℕ) (n : ℤ) :
    halfChirp r n = cexp (Real.pi * I * (n : ℂ) ^ 2 / (2 * r)) := by
  rw [halfChirp, chirp, ← exp_conj]
  congr 1
  simp [map_ofNat]
  ring

private theorem halfChirp_add (r : ℕ) (n : ℤ) : halfChirp r (n + (2 * r : ℕ)) = halfChirp r n := by
  rw [halfChirp, halfChirp, chirp_add_self (even_two_mul r)]

private theorem sum_halfChirp (hr : 0 < r) (a : ℤ) :
    ∑ n ∈ range (2 * r), halfChirp r (a + n) =
      (√(2 * r : ℝ) : ℂ) * cexp (Real.pi * I / 4) := by
  rw [sum_range_int_of_periodic _ _ (halfChirp_add r) a]
  simp only [halfChirp]
  rw [← map_sum, ← chirpSum, chirpSum_eq_sqrt_mul (even_two_mul r) (by omega), map_mul,
    conj_ofReal, ← exp_conj]
  congr 2
  · push_cast; ring
  · simp [map_ofNat]; ring

/-- The square of the sine, in roots of unity. -/
private theorem sin_sq_eq (r n : ℕ) :
    ((Real.sin (Real.pi * n / r) ^ 2 : ℝ) : ℂ) =
      (2 - cexp (2 * Real.pi * I * n / r) - cexp (-(2 * Real.pi * I * n / r))) / 4 := by
  push_cast
  rw [Complex.sin]
  have e₁ : cexp (-((Real.pi : ℂ) * n / r) * I) * cexp (-((Real.pi : ℂ) * n / r) * I) =
      cexp (-(2 * Real.pi * I * n / r)) := by rw [← Complex.exp_add]; congr 1; ring
  have e₂ : cexp ((Real.pi : ℂ) * n / r * I) * cexp ((Real.pi : ℂ) * n / r * I) =
      cexp (2 * Real.pi * I * n / r) := by rw [← Complex.exp_add]; congr 1; ring
  have e₃ : cexp (-((Real.pi : ℂ) * n / r) * I) * cexp ((Real.pi : ℂ) * n / r * I) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  linear_combination ((cexp (-((Real.pi : ℂ) * n / r) * I) -
    cexp ((Real.pi : ℂ) * n / r * I)) ^ 2 / 4) * I_sq - e₁ / 4 - e₂ / 4 + e₃ / 2

/-- The sum of the squares of the sines over two periods. -/
private theorem sum_sin_sq (hr : 2 ≤ r) :
    ∑ n ∈ range (2 * r), ((Real.sin (Real.pi * n / r) ^ 2 : ℝ) : ℂ) = r := by
  have h0 : ∑ n ∈ range (2 * r), cexp (-(2 * Real.pi * I * n / r)) = 0 := by
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine (sum_congr rfl fun n _ => ?_).trans
      (sum_exp_neg_two_pi_mul_div (L := 2 * r) (d := 2) two_pos (by omega))
    congr 1
    push_cast
    field_simp
  have h1 : ∑ n ∈ range (2 * r), cexp (2 * Real.pi * I * n / r) = 0 := by
    have h := congrArg conj h0
    rw [map_sum, map_zero] at h
    refine (sum_congr rfl fun n _ => ?_).trans h
    rw [← exp_conj]
    congr 1
    simp [map_ofNat]
    ring
  simp only [sin_sq_eq]
  rw [← sum_div, sum_sub_distrib, sum_sub_distrib, h0, h1]
  simp
  ring

/-- The weighted Gauss sum over two periods. -/
private theorem sum_sin_sq_mul (hr : 2 ≤ r) :
    ∑ n ∈ range (2 * r), ((Real.sin (Real.pi * n / r) ^ 2 : ℝ) : ℂ) * halfChirp r n =
      (√(2 * r : ℝ) : ℂ) * cexp (Real.pi * I / 4) * (1 - cexp (-(2 * Real.pi * I / r))) / 2 := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs : ∀ n : ℕ, ((Real.sin (Real.pi * n / r) ^ 2 : ℝ) : ℂ) * halfChirp r n =
      (2 * halfChirp r ((0 : ℤ) + n) - cexp (-(2 * Real.pi * I / r)) *
        (halfChirp r ((2 : ℤ) + n) + halfChirp r ((-2 : ℤ) + n))) / 4 := by
    intro n
    have e₁ : cexp (2 * Real.pi * I * n / r) * halfChirp r n =
        cexp (-(2 * Real.pi * I / r)) * halfChirp r ((2 : ℤ) + n) := by
      rw [halfChirp_def, halfChirp_def, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have e₂ : cexp (-(2 * Real.pi * I * n / r)) * halfChirp r n =
        cexp (-(2 * Real.pi * I / r)) * halfChirp r ((-2 : ℤ) + n) := by
      rw [halfChirp_def, halfChirp_def, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [sin_sq_eq, zero_add]
    linear_combination -e₁ / 4 - e₂ / 4
  simp only [hs]
  rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
    sum_halfChirp (by omega), sum_halfChirp (by omega), sum_halfChirp (by omega)]
  ring

/-- A sum over two periods of a function which is symmetric and vanishes at `0` and `r` is twice
the sum over `1, …, r - 1`. -/
private theorem sum_range_two_mul (hr : 2 ≤ r) (f : ℕ → ℂ) (h0 : f 0 = 0) (hR : f r = 0)
    (hs : ∀ n ≤ 2 * r, f (2 * r - n) = f n) :
    ∑ n ∈ range (2 * r), f n = 2 * ∑ n ∈ Icc 1 (r - 1), f n := by
  have hA : ∑ n ∈ range r, f n = ∑ n ∈ Icc 1 (r - 1), f n := by
    refine (sum_subset (fun n hn => ?_) fun n hn hn' => ?_).symm
    · simp only [mem_Icc] at hn
      exact mem_range.2 (by omega)
    · simp only [mem_range] at hn
      simp only [mem_Icc, not_and, not_le] at hn'
      obtain rfl : n = 0 := by omega
      exact h0
  have hB : ∑ n ∈ Ico r (2 * r), f n = ∑ n ∈ range r, f n := by
    rw [sum_Ico_eq_sum_range, show 2 * r - r = r by omega, ← sum_range_reflect f r]
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ, add_zero, hR, Nat.add_sub_cancel, Nat.sub_self, h0]
    refine congrArg (· + 0) (sum_congr rfl fun j hj => ?_)
    rw [mem_range] at hj
    rw [← hs (k - j) (by omega)]
    congr 1
    omega
  rw [← sum_range_add_sum_Ico _ (by omega : r ≤ 2 * r), hB, hA, two_mul]

/-- The number `D` of the level `r ≥ 2` is `√(r/2) / sin (π / r)`. -/
theorem levelNorm_eq (hr : 2 ≤ r) : levelNorm r = √(r / 2 : ℝ) / Real.sin (Real.pi / r) := by
  have hs : 0 < Real.sin (Real.pi / r) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < r)))
    (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < r)))
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 := sum_range_two_mul hr (fun n => ((Real.sin (Real.pi * n / r) ^ 2 : ℝ) : ℂ))
    (by simp) (by simp [hrR]) fun n hn => ?_
  · have hsum : ∑ n ∈ Icc 1 (r - 1), Real.sin (Real.pi * n / r) ^ 2 = r / 2 := by
      rw [sum_sin_sq hr] at h2
      have h3 : (r : ℝ) = 2 * ∑ n ∈ Icc 1 (r - 1), Real.sin (Real.pi * n / r) ^ 2 := by
        exact_mod_cast h2
      linarith
    rw [levelNorm]
    simp only [levelInteger, div_pow]
    rw [← sum_div, hsum, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  · rw [Nat.cast_sub hn, show Real.pi * (((2 * r : ℕ) : ℝ) - n) / r =
      2 * Real.pi - Real.pi * n / r by push_cast; field_simp, Real.sin_two_pi_sub, neg_sq]

/-- The phase of the level `r ≥ 2` is `exp (3 π i (r - 2) / (4 r))`. -/
theorem levelPhase_eq_exp (hr : 2 ≤ r) :
    levelPhase r = cexp (3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r)) := by
  have hs : 0 < Real.sin (Real.pi / r) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < r)))
    (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < r)))
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsC : (Real.sin (Real.pi / r) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h2 := sum_range_two_mul hr
    (fun n : ℕ => ((Real.sin (Real.pi * n / r) ^ 2 : ℝ) : ℂ) * halfChirp r n)
    (by simp) (by simp [hrR]) fun n hn => ?_
  · have hterm : ∀ n : ℕ, ((levelInteger r n ^ 2 : ℝ) : ℂ) *
        cexp (((n : ℂ) ^ 2 - 1) * Real.pi * I / (2 * r)) =
        cexp (-(Real.pi * I / (2 * r))) / (Real.sin (Real.pi / r) : ℂ) ^ 2 *
          (((Real.sin (Real.pi * n / r) ^ 2 : ℝ) : ℂ) * halfChirp r n) := by
      intro n
      have e : cexp (((n : ℂ) ^ 2 - 1) * Real.pi * I / (2 * r)) =
          cexp (-(Real.pi * I / (2 * r))) * halfChirp r n := by
        rw [halfChirp_def, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [e, levelInteger]
      push_cast
      ring
    have hsin : (Real.sin (Real.pi / r) : ℂ) = (cexp (Real.pi * I / r) -
        cexp (-(Real.pi * I / r))) * (-I / 2) := by
      push_cast
      rw [Complex.sin, show -((Real.pi : ℂ) / r) * I = -(Real.pi * I / r) by ring,
        show (Real.pi : ℂ) / r * I = Real.pi * I / r by ring]
      ring
    have hexp : cexp (-(Real.pi * I / (2 * r))) * cexp (Real.pi * I / 4) *
        (1 - cexp (-(2 * Real.pi * I / r))) =
        2 * (Real.sin (Real.pi / r) : ℂ) * cexp (3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r)) := by
      have eI : cexp (Real.pi / 2 * I) = I := exp_pi_div_two_mul_I
      have a₁ : cexp (-(Real.pi * I / (2 * r))) * cexp (Real.pi * I / 4) * I =
          cexp (Real.pi * I / r) * cexp (3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r)) := by
        rw [show cexp (-(Real.pi * I / (2 * r))) * cexp (Real.pi * I / 4) * I =
          cexp (-(Real.pi * I / (2 * r))) * cexp (Real.pi * I / 4) * cexp (Real.pi / 2 * I) by
            rw [eI]]
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        field_simp
        ring
      have a₂ : cexp (Real.pi * I / r) * cexp (-(2 * Real.pi * I / r)) =
          cexp (-(Real.pi * I / r)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hsin]
      linear_combination (-I * (1 - cexp (-(2 * Real.pi * I / r)))) * a₁ +
        (I * cexp (3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r))) * a₂ +
        (cexp (-(Real.pi * I / (2 * r))) * cexp (Real.pi * I / 4) *
          (1 - cexp (-(2 * Real.pi * I / r)))) * I_sq
    have hsum := h2.symm.trans (sum_sin_sq_mul hr)
    have hsqrt : (√(2 * r : ℝ) : ℂ) = 2 * (√(r / 2 : ℝ) : ℂ) := by
      rw [show (2 * r : ℝ) = 2 ^ 2 * (r / 2) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq two_pos.le, ofReal_mul, ofReal_ofNat]
    have hq : (√(r / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
    rw [levelPhase, levelNorm_eq hr, Finset.sum_congr rfl fun n _ => hterm n, ← mul_sum,
      ofReal_div, inv_div]
    generalize cexp (3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r)) = E at hexp ⊢
    field_simp
    rw [hsqrt] at hsum
    linear_combination (cexp (-(Real.pi * I / (2 * r))) / 2) * hsum +
      ((√(r / 2 : ℝ) : ℂ) / 2) * hexp
  · have e1 : Real.sin (Real.pi * ((2 * r - n : ℕ) : ℝ) / r) ^ 2 =
        Real.sin (Real.pi * n / r) ^ 2 := by
      rw [Nat.cast_sub hn, show Real.pi * (((2 * r : ℕ) : ℝ) - n) / r =
        2 * Real.pi - Real.pi * n / r by push_cast; field_simp, Real.sin_two_pi_sub, neg_sq]
    have e2 : halfChirp r ((2 * r - n : ℕ) : ℤ) = halfChirp r n := by
      rw [Nat.cast_sub hn, sub_eq_add_neg, add_comm, halfChirp_add, halfChirp, halfChirp,
        chirp_neg]
    rw [e1, e2]

end WRT

end
