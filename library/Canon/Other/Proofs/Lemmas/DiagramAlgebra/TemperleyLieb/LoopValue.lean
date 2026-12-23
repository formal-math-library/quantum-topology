import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Loop values at roots of unity

If `q ^ 2` is a primitive `m`-th root of unity, `m ≥ 2`, the quantum integers `[j]` with `1 ≤ j < m`
do not vanish, `[m] = 0`, and so the Chebyshev values at `q + q⁻¹` vanish first at `m - 1`.
For `q = exp (π i / m)` the loop value `q + q⁻¹` is `2 cos (π / m)`.
-/

noncomputable section

namespace Canon

open Polynomial

section Field

variable {K : Type*} [Field K] {q : Kˣ} {m : ℕ}

/-- If `q ^ 2` is a primitive `m`-th root of unity then `[j] ≠ 0` for `1 ≤ j < m`. -/
theorem qInt_ne_zero_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot ((q : K) ^ 2) m) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j < m) : qInt q (j : ℤ) ≠ 0 :=
  qInt_ne_zero q (by
    rw [pow_mul]
    exact hq.pow_ne_one_of_pos_of_lt (by omega) h2)

/-- If `q ^ 2` is a primitive `m`-th root of unity, `m ≥ 2`, then `[m] = 0`. -/
theorem qInt_self_eq_zero_of_isPrimitiveRoot_sq (hm : 2 ≤ m)
    (hq : IsPrimitiveRoot ((q : K) ^ 2) m) : qInt q (m : ℤ) = 0 := by
  have hpm : (q : K) ^ (2 * m) = 1 := by rw [pow_mul, hq.pow_eq_one]
  have hsub : (q : K) - ((q⁻¹ : Kˣ) : K) ≠ 0 := fun h0 => by
    refine hq.ne_one hm ?_
    calc (q : K) ^ 2 = (q : K) * ((q⁻¹ : Kˣ) : K) := by rw [pow_two, ← sub_eq_zero.1 h0]
      _ = 1 := q.mul_inv
  have h := sub_mul_qNat q m
  have hinv : ((q⁻¹ : Kˣ) : K) ^ m = (q : K) ^ m := by
    calc ((q⁻¹ : Kˣ) : K) ^ m = ((q⁻¹ : Kˣ) : K) ^ m * (q : K) ^ (2 * m) := by rw [hpm, mul_one]
      _ = (q : K) ^ m := by rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, Units.inv_mul,
          one_pow, one_mul]
  rw [hinv, sub_self, mul_eq_zero] at h
  simpa [qInt] using h.resolve_left hsub

/-- The Chebyshev values at `q + q⁻¹` do not vanish below `m - 1`. -/
theorem chebyshevS_ne_zero_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot ((q : K) ^ 2) m) {j : ℕ}
    (h : j + 1 < m) : (Chebyshev.S K j).eval ((q : K) + ((q⁻¹ : Kˣ) : K)) ≠ 0 := by
  rw [chebyshevS_eval_eq_qInt]
  exact qInt_ne_zero_of_isPrimitiveRoot_sq hq (by omega) h

/-- The Chebyshev value of index `m - 1` at `q + q⁻¹` vanishes. -/
theorem chebyshevS_eq_zero_of_isPrimitiveRoot_sq (hm : 2 ≤ m)
    (hq : IsPrimitiveRoot ((q : K) ^ 2) m) :
    (Chebyshev.S K (m - 1 : ℕ)).eval ((q : K) + ((q⁻¹ : Kˣ) : K)) = 0 := by
  rw [chebyshevS_eval_eq_qInt, show m - 1 + 1 = m by omega,
    qInt_self_eq_zero_of_isPrimitiveRoot_sq hm hq]

end Field

variable {m : ℕ} {q : ℂˣ}

/-- For `q = exp (π i / m)` the loop value `q + q⁻¹` is `2 cos (π / m)`. -/
theorem add_inv_eq_two_cos (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / m)) :
    (q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ) = ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, hq, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_ofNat, Complex.two_cos, Complex.ofReal_div, Complex.ofReal_natCast, neg_mul,
    Complex.exp_neg]
  congr 2 <;> ring_nf

/-- `exp (π i / m)` is a primitive root of unity of order `2 m`. -/
theorem isPrimitiveRoot_exp_pi_div (hm : m ≠ 0)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / m)) :
    IsPrimitiveRoot (q : ℂ) (2 * m) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [hq, show (Real.pi : ℂ) * Complex.I / m = 2 * Real.pi * Complex.I / (2 * m : ℕ) by
    push_cast; field_simp]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

/-- The square of `exp (π i / m)` is a primitive `m`-th root of unity. -/
theorem isPrimitiveRoot_sq_exp_pi_div (hm : m ≠ 0)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / m)) :
    IsPrimitiveRoot ((q : ℂ) ^ 2) m :=
  (isPrimitiveRoot_exp_pi_div hm hq).pow (by omega) rfl

/-- At `q = exp (π i / m)` the quantum integers below `m` are non-zero. -/
theorem qInt_exp_pi_div_ne_zero (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / m)) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j < m) : qInt q (j : ℤ) ≠ 0 :=
  qInt_ne_zero_of_isPrimitiveRoot_sq (isPrimitiveRoot_sq_exp_pi_div (by omega) hq) h1 h2

/-- At `q = exp (π i / m)` the quantum integer `[m]` vanishes. -/
theorem qInt_exp_pi_div_self (hm : 2 ≤ m)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / m)) : qInt q (m : ℤ) = 0 :=
  qInt_self_eq_zero_of_isPrimitiveRoot_sq hm (isPrimitiveRoot_sq_exp_pi_div (by omega) hq)

/-- The Chebyshev values at the loop value do not vanish below `m - 1`. -/
theorem chebyshevS_exp_pi_div_ne_zero (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / m))
    {j : ℕ} (h : j + 1 < m) :
    (Chebyshev.S ℂ j).eval ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) ≠ 0 := by
  rw [chebyshevS_eval_eq_qInt]
  exact qInt_exp_pi_div_ne_zero hq (by omega) h

/-- The Chebyshev value of index `m - 1` vanishes. -/
theorem chebyshevS_exp_pi_div_eq_zero (hm : 2 ≤ m)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / m)) :
    (Chebyshev.S ℂ (m - 1 : ℕ)).eval ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) = 0 := by
  rw [chebyshevS_eval_eq_qInt, show m - 1 + 1 = m by omega, qInt_exp_pi_div_self hm hq]

end Canon

end
