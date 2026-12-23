/-
Lemmas for the highest order part of a family of power series: uniqueness of polynomial
coefficients and the family of the unknot.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Polynomial dependence on the colour

Facts used to evaluate the highest order part of a family of power series: a polynomial expression
in the colour `k` is determined by its values at the positive integers; the coefficients of
`S(k h) g(h)` are polynomials in `k`; and the geometric sum that gives the coloured Jones
polynomial of the unknot.
-/

namespace MelvinMorton

open Finset PowerSeries

/-- A polynomial expression `∑_{j ≤ n} b j k^j` in `k` is determined by its values at the positive
integers: two such expressions that agree at every `k ≥ 1` have the same coefficients. -/
theorem eq_of_sum_range_mul_pow_eq (n : ℕ) (b b' : ℕ → ℚ)
    (h : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j =
      ∑ j ∈ range (n + 1), b' j * (k : ℚ) ^ j) : ∀ j, j ≤ n → b j = b' j := by
  classical
  set p : Polynomial ℚ := ∑ j ∈ range (n + 1), Polynomial.C (b j) * Polynomial.X ^ j with hp
  set p' : Polynomial ℚ := ∑ j ∈ range (n + 1), Polynomial.C (b' j) * Polynomial.X ^ j with hp'
  have hev : ∀ (c : ℕ → ℚ) (x : ℚ),
      (∑ j ∈ range (n + 1), Polynomial.C (c j) * Polynomial.X ^ j).eval x =
        ∑ j ∈ range (n + 1), c j * x ^ j := by
    intro c x
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    simp
  have hpp : p = p' := by
    refine Polynomial.eq_of_infinite_eval_eq p p' ?_
    have hinf : (Set.range fun k : ℕ => ((k + 1 : ℕ) : ℚ)).Infinite :=
      Set.infinite_range_of_injective fun a c hac => by
        have : (a + 1 : ℕ) = c + 1 := by exact_mod_cast hac
        omega
    refine hinf.mono ?_
    rintro x ⟨k, rfl⟩
    show p.eval _ = p'.eval _
    rw [hp, hp', hev, hev]
    exact h (k + 1) (Nat.le_add_left 1 k)
  have hcoeff : ∀ (c : ℕ → ℚ) (j : ℕ), j ≤ n →
      (∑ i ∈ range (n + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j = c j := by
    intro c j hj
    rw [Polynomial.finsetSum_coeff]
    rw [sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hij)]
    · intro hj'
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hj)) hj'
  intro j hj
  rw [← hcoeff b j hj, ← hcoeff b' j hj]
  exact congrArg (fun q => Polynomial.coeff q j) hpp

/-- The coefficient of `hⁿ` in `S(k h) · g(h)` is a polynomial of degree at most `n` in `k`, with
the coefficients `S_j g_{n - j}`. -/
theorem coeff_rescale_mul (S g : PowerSeries ℚ) (k : ℚ) (n : ℕ) :
    coeff n (rescale k S * g) = ∑ j ∈ range (n + 1), coeff j S * coeff (n - j) g * k ^ j := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_rescale]
  ring

/-- The geometric sum `∑_{i < k} e^{(k - 1 - 2 i) h / 2}`, multiplied by `e^{h/2} - e^{-h/2}`, is
`e^{k h / 2} - e^{-k h / 2}`. -/
theorem sum_rescale_exp_mul (k : ℕ) :
    (∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ)) *
        (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) =
      rescale ((k : ℚ) / 2) (exp ℚ) - rescale (-((k : ℚ) / 2)) (exp ℚ) := by
  rw [sum_mul]
  have hterm : ∀ i : ℕ, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ) *
      (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) =
      rescale (((k : ℚ) - 2 * i) / 2) (exp ℚ) -
        rescale (((k : ℚ) - 2 * (i + 1 : ℕ)) / 2) (exp ℚ) := by
    intro i
    rw [mul_sub, exp_mul_exp_eq_exp_add, exp_mul_exp_eq_exp_add]
    congr 2
    · ring_nf
    · push_cast; ring_nf
  rw [sum_congr rfl fun i _ => hterm i]
  rw [sum_range_sub' (fun i : ℕ => rescale (((k : ℚ) - 2 * i) / 2) (exp ℚ))]
  congr 2
  · simp
  · ring_nf

/-- For a series `S` with `h S = e^{h/2} - e^{-h/2}`, the geometric sum
`∑_{i < k} e^{(k - 1 - 2 i) h / 2}` is `k · S(k h) · S(h)⁻¹`. -/
theorem sum_rescale_exp_eq {S : PowerSeries ℚ}
    (hS : X * S = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) (k : ℕ) :
    ∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ) =
      (k : ℚ) • (rescale (k : ℚ) S * S⁻¹) := by
  have h0 : constantCoeff S ≠ 0 := by
    have h := congrArg (coeff 1) hS
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, map_sub, coeff_rescale, coeff_rescale,
      coeff_exp] at h
    rw [← coeff_zero_eq_constantCoeff_apply, h]
    norm_num
  have h1 := sum_rescale_exp_mul k
  rw [← hS] at h1
  have h2 : rescale (k : ℚ) (X * S) =
      rescale ((k : ℚ) / 2) (exp ℚ) - rescale (-((k : ℚ) / 2)) (exp ℚ) := by
    rw [hS, map_sub, rescale_rescale, rescale_rescale]
    congr 2 <;> ring_nf
  rw [← h2, map_mul, rescale_X] at h1
  have h3 : X * ((∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ)) * S) =
      X * (C (k : ℚ) * rescale (k : ℚ) S) := by
    calc X * ((∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ)) * S)
        = (∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ)) * (X * S) := by ring
      _ = C (k : ℚ) * X * rescale (k : ℚ) S := h1
      _ = X * (C (k : ℚ) * rescale (k : ℚ) S) := by ring
  have h4 := mul_left_cancel₀ (X_ne_zero (R := ℚ)) h3
  have h5 : (∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ)) * S * S⁻¹ =
      C (k : ℚ) * rescale (k : ℚ) S * S⁻¹ := by rw [h4]
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ h0, mul_one] at h5
  rw [h5, mul_assoc, ← smul_eq_C_mul]

end MelvinMorton
