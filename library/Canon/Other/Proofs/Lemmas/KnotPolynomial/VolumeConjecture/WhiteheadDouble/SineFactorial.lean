import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.PochhammerModulus
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.Profile

/-!
# Products of sines at a root of unity

The product `∏ 2 sin (π j / N)` over `1 ≤ j ≤ n` times the one over `1 ≤ j ≤ N - 1 - n` is `N`. Its
logarithm is `N φ (n / N)` up to `log N + 4`, and away from the ends the difference of the two
changes by at most `16 / N` at each step.

## Main results

* `Canon.WhiteheadDouble.sineFactorial_mul_sineFactorial`
* `Canon.WhiteheadDouble.abs_sineDefect_sub_le`
-/

noncomputable section

open Finset Real

namespace Canon.WhiteheadDouble

/-- The product of the `2 sin (π j / N)` over `1 ≤ j ≤ n`. -/
def sineFactorial (N n : ℕ) : ℝ := ∏ j ∈ range n, 2 * sin (π * ((j + 1 : ℕ) / N))

variable {N n : ℕ}

theorem sineFactorial_pos (hn : n < N) : 0 < sineFactorial N n := prod_pos fun j hj => by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  exact mul_pos two_pos (sin_pi_mul_pos (by positivity)
    ((div_lt_one hN).2 (Nat.cast_lt.2 (by have := mem_range.1 hj; omega))))

theorem norm_qPochhammer_eq_sineFactorial (hn : n < N) :
    ‖qPochhammer (Complex.exp (2 * π * Complex.I / N)) n‖ = sineFactorial N n := by
  rw [qPochhammer, norm_prod, sineFactorial]
  refine prod_congr rfl fun j hj => ?_
  rw [norm_one_sub_root_pow, abs_of_pos]
  exact mul_pos two_pos (sin_pi_mul_pos (div_pos (by positivity) (Nat.cast_pos.2 (by omega)))
    ((div_lt_one (Nat.cast_pos.2 (by omega))).2 (Nat.cast_lt.2 (by have := mem_range.1 hj; omega))))

/-- The products over the two parts of the period multiply to `N`. -/
theorem sineFactorial_mul_sineFactorial {m : ℕ} (h : n + m + 1 = N) :
    sineFactorial N n * sineFactorial N m = N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsplit : sineFactorial N n * sineFactorial N m = sineFactorial N (n + m) := by
    have hm : sineFactorial N m = ∏ j ∈ range m, 2 * sin (π * ((n + j + 1 : ℕ) / N)) := by
      rw [sineFactorial, ← prod_range_reflect]
      refine prod_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [← sin_pi_sub]
      congr 2
      rw [show m - 1 - j + 1 = m - j by omega, Nat.cast_sub this.le]
      have hcast : (n : ℝ) + m + 1 = N := mod_cast h
      push_cast
      field_simp
      linarith
    rw [hm, sineFactorial, sineFactorial, prod_range_add]
  have hq : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / N)) (n + m + 1) := by
    rw [h]; exact Complex.isPrimitiveRoot_exp N (by omega)
  rw [hsplit, ← norm_qPochhammer_eq_sineFactorial (by omega), qPochhammer,
    hq.prod_one_sub_pow_eq_order, ← Nat.cast_succ, Complex.norm_natCast, Nat.succ_eq_add_one, h]

/-- The logarithm of the product less `N φ (n / N)`. -/
def sineDefect (N n : ℕ) : ℝ := log (sineFactorial N n) - N * sineIntegral (n / N)

theorem abs_sineDefect_le (hN : 6 ≤ N) (hn : n < N) : |sineDefect N n| ≤ log N + 4 := by
  refine le_of_eq_of_le (congrArg _ ?_) (abs_log_norm_qPochhammer_add_le hN hn)
  rw [sineDefect, sineIntegral, norm_qPochhammer_eq_sineFactorial hn]
  ring

/-- Away from the ends the defect changes slowly. -/
theorem abs_sineDefect_succ_sub_le {j : ℕ} (h1 : N ≤ 8 * j) (h2 : 8 * (j + 1) ≤ 7 * N)
    (hN : 0 < N) : |sineDefect N (j + 1) - sineDefect N j| ≤ 16 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨c, hc, he⟩ := exists_log_two_sin_eq_mean (j := j) (N := N) (by omega)
  set x : ℝ := (j + 1 : ℕ) / N with hx
  have hlo : (1 : ℝ) / 8 ≤ (j : ℝ) / N := by
    rw [div_le_div_iff₀ (by norm_num) hN']
    exact_mod_cast (by omega : 1 * N ≤ j * 8)
  have hhi : x ≤ 7 / 8 := by
    rw [hx, div_le_div_iff₀ hN' (by norm_num)]
    exact_mod_cast (by omega : (j + 1) * 8 ≤ 7 * N)
  have hxj : x - (j : ℝ) / N = 1 / N := by rw [hx]; push_cast; ring
  have hs : ∀ t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), 1 / 4 ≤ sin (π * t) := by
    intro t ht
    rcases le_total t (1 / 2) with h | h
    · have := mul_le_sin (x := π * t) (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos])
      rw [show 2 / π * (π * t) = 2 * t by field_simp] at this
      linarith [ht.1]
    · have := mul_le_sin (x := π * (1 - t)) (by nlinarith [pi_pos, ht.2]) (by nlinarith [pi_pos])
      rw [show 2 / π * (π * (1 - t)) = 2 * (1 - t) by field_simp,
        show π * (1 - t) = π - π * t by ring, sin_pi_sub] at this
      linarith [ht.2]
  have hdiff : sineDefect N (j + 1) - sineDefect N j =
      log |2 * sin (π * x)| - log |2 * sin (π * c)| := by
    have hp := sineFactorial_pos (N := N) (n := j) (by omega)
    have hsx : 0 < 2 * sin (π * x) :=
      mul_pos two_pos (lt_of_lt_of_le (by norm_num) (hs x ⟨by linarith [one_div_pos.2 hN'], hhi⟩))
    rw [← he, abs_of_pos hsx]
    simp only [sineDefect, show sineFactorial N (j + 1) = sineFactorial N j * (2 * sin (π * x))
      from prod_range_succ _ _, log_mul hp.ne' hsx.ne', sineIntegral]
    ring
  rw [hdiff]
  have h := abs_sub_le_of_abs_deriv_le (h := fun t => log |2 * sin (π * t)|)
    (h' := fun t => π * (cos (π * t) / sin (π * t))) (x₀ := c) (x := x) (C := 16)
    (fun t ht => hasDerivAt_log_two_sin ?_) (fun t ht => ?_)
  · refine h.trans ?_
    rw [abs_of_nonneg (by linarith [hc.2]), div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by norm_num)
  all_goals
    have hcx : c ≤ x := hc.2.le
    rw [Set.uIcc_of_le hcx] at ht
    have hst := hs t ⟨by linarith [hc.1, ht.1], by linarith [ht.2]⟩
  · exact (by linarith : 0 < sin (π * t)).ne'
  · rw [abs_mul, abs_div, abs_of_pos pi_pos, abs_of_pos (by linarith : 0 < sin (π * t))]
    calc π * (|cos (π * t)| / sin (π * t)) ≤ 4 * (1 / (1 / 4)) :=
          mul_le_mul pi_le_four (div_le_div₀ zero_le_one (abs_cos_le_one _) (by norm_num) hst)
            (div_nonneg (abs_nonneg _) (by linarith)) (by norm_num)
      _ = 16 := by norm_num

/-- The defect is nearly constant away from the ends. -/
theorem abs_sineDefect_sub_le {m : ℕ} (hN : 0 < N) (hm : N ≤ 8 * m) (hm' : 8 * m ≤ 7 * N)
    (hn : N ≤ 8 * n) (hn' : 8 * n ≤ 7 * N) :
    |sineDefect N n - sineDefect N m| ≤ 16 * |(n : ℝ) - m| / N := by
  wlog hle : m ≤ n generalizing m n
  · rw [abs_sub_comm, abs_sub_comm (n : ℝ)]
    exact this hn hn' hm hm' (by omega)
  rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hle))]
  induction n, hle using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    refine (abs_sub_le _ (sineDefect N n) _).trans ?_
    refine (add_le_add (abs_sineDefect_succ_sub_le (by omega) hn' hN)
      (ih (by omega) (by omega))).trans_eq ?_
    push_cast
    ring

end Canon.WhiteheadDouble

end
