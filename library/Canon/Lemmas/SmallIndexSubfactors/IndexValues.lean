/-
The five index values of the exotic subfactors of index between four and five.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The index values below five

The indices `(5 + √13) / 2`, `8/3 + 2/3 Re ∛((13/2)(-5 - 3i√3))`, `(5 + √17) / 2`, `3 + √3` and
`(5 + √21) / 2` are strictly increasing and lie in `(4, 5)`.

* `SmallIndexSubfactors.extendedHaagerup_index_bounds`: the second one is in `(431/100, 9/2)`.
* `SmallIndexSubfactors.extendedHaagerup_index_root`: it is a root of `X³ - 8 X² + 17 X - 5`.
* `SmallIndexSubfactors.strictMono_indexValues`: the five are strictly increasing.
* `SmallIndexSubfactors.indexValues_mem_Ioo`: as extended non-negative reals they are in `(4, 5)`.
* `SmallIndexSubfactors.ofReal_indexValues_injective`: as extended non-negative reals they are
  pairwise different.
-/

open scoped ENNReal

namespace SmallIndexSubfactors

/-- The principal cube root in the extended Haagerup index has norm `√13`, and its real part is
a root of `8 x³ - 78 x + 65`. -/
private theorem norm_and_re_cubic_extendedHaagerup :
    ‖((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)‖ = √13 ∧
      8 * (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re ^ 3 -
        78 * (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re + 65 = 0 := by
  set z : ℂ := (13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ)) with hz
  set w : ℂ := z ^ (1 / 3 : ℂ) with hw
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hre : z.re = -(65 / 2) := by simp [hz]; norm_num
  have him : z.im = -(39 / 2 * √3) := by simp [hz]; ring
  have hz0 : z ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  have hw3 : w ^ 3 = z := by
    rw [hw, one_div]
    exact Complex.cpow_nat_inv_pow z (by norm_num)
  have hnorm : ‖w‖ = √13 := by
    have h1 : Complex.normSq w ^ 3 = 13 ^ 3 := by
      rw [← map_pow, hw3, Complex.normSq_apply, hre, him]
      linear_combination (1521 / 4 : ℝ) * h3
    rw [Complex.norm_def,
      (pow_left_inj₀ (Complex.normSq_nonneg w) (by norm_num) (by norm_num)).1 h1]
  have hcubic : 8 * w.re ^ 3 - 78 * w.re + 65 = 0 := by
    have e := congrArg Complex.re hw3
    have hn : w.re * w.re + w.im * w.im = 13 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, Real.sq_sqrt (by norm_num)]
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hre] at e
    linear_combination 2 * e + 6 * w.re * hn
  exact ⟨hnorm, hcubic⟩

/-- The extended Haagerup index is a root of `X³ - 8 X² + 17 X - 5`. -/
theorem extendedHaagerup_index_root :
    (8 / 3 + 2 / 3 * (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ^ 3 -
      8 * (8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ^ 2 +
      17 * (8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) - 5 = 0 := by
  linear_combination norm_and_re_cubic_extendedHaagerup.2 / 27

/-- The extended Haagerup index is between `431/100` and `9/2`. -/
theorem extendedHaagerup_index_bounds :
    431 / 100 < 8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re ∧
      8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re < 9 / 2 := by
  obtain ⟨hnorm, hcubic⟩ := norm_and_re_cubic_extendedHaagerup
  set z : ℂ := (13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ)) with hz
  set w : ℂ := z ^ (1 / 3 : ℂ) with hw
  have hre : z.re = -(65 / 2) := by simp [hz]; norm_num
  have hz0 : z ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  -- the principal cube root has argument between `-π / 3` and `π / 3`
  have hpos : 18 / 10 ≤ w.re := by
    have hcos : 1 / 2 ≤ Real.cos (Complex.arg z / 3) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (Complex.arg z / 3)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [Complex.abs_arg_le_pi z]
    have hwre : w.re = ‖w‖ * Real.cos (Complex.arg z / 3) := by
      rw [hw, Complex.cpow_def_of_ne_zero hz0, Complex.exp_re, Complex.norm_exp]
      congr 1
      congr 1
      simp [Complex.log_im]
      ring
    have h13 : (36 : ℝ) / 10 ≤ √13 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [hwre, hnorm]
    nlinarith
  constructor
  · have : 2466 / 1000 < w.re := by
      by_contra h
      nlinarith [mul_nonneg (sub_nonneg.2 hpos) (sub_nonneg.2 (not_lt.1 h))]
    linarith
  · have : w.re < 11 / 4 := by
      by_contra h
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (mul_self_nonneg w.re)]
    linarith

/-- The five indices are strictly increasing. -/
theorem strictMono_indexValues :
    StrictMono (![(5 + √13) / 2, 8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re,
      (5 + √17) / 2, 3 + √3, (5 + √21) / 2] : Fin 5 → ℝ) := by
  obtain ⟨hl, hu⟩ := extendedHaagerup_index_bounds
  have a13 : √13 ≤ 362 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b17 : 4 ≤ √17 := Real.le_sqrt_of_sq_le (by norm_num)
  have a17 : √17 ≤ 42 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b3 : 17 / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have a3 : √3 ≤ 174 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b21 : 45 / 10 ≤ √21 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> simp <;> linarith

/-- The five indices are in `(4, 5)`. -/
theorem indexValues_mem_Ioo (i : Fin 5) :
    ENNReal.ofReal ((![(5 + √13) / 2, 8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re,
      (5 + √17) / 2, 3 + √3, (5 + √21) / 2] : Fin 5 → ℝ) i) ∈ Set.Ioo (4 : ℝ≥0∞) 5 := by
  set f : Fin 5 → ℝ := ![(5 + √13) / 2, 8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re,
      (5 + √17) / 2, 3 + √3, (5 + √21) / 2]
  have h0 : 4 < f 0 := by
    have : 36 / 10 ≤ √13 := Real.le_sqrt_of_sq_le (by norm_num)
    simp [f]
    linarith
  have h4 : f 4 < 5 := by
    have : √21 ≤ 46 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    simp [f]
    linarith
  have hlo : 4 < f i := h0.trans_le (strictMono_indexValues.monotone (Fin.zero_le i))
  have hhi : f i < 5 := (strictMono_indexValues.monotone (Fin.le_last i)).trans_lt h4
  constructor
  · rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlo
  · rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hhi

/-- As extended non-negative reals the five indices are pairwise different. -/
theorem ofReal_indexValues_injective :
    Function.Injective fun i : Fin 5 => ENNReal.ofReal ((![(5 + √13) / 2, 8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re,
      (5 + √17) / 2, 3 + √3, (5 + √21) / 2] : Fin 5 → ℝ) i) := by
  intro i j h
  have pos : ∀ l, 0 ≤ (![(5 + √13) / 2, 8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re,
      (5 + √17) / 2, 3 + √3, (5 + √21) / 2] : Fin 5 → ℝ) l := fun l =>
    (ENNReal.ofReal_pos.1 (lt_trans (by norm_num) (indexValues_mem_Ioo l).1)).le
  exact strictMono_indexValues.injective ((ENNReal.ofReal_eq_ofReal_iff (pos i) (pos j)).1 h)

end SmallIndexSubfactors
