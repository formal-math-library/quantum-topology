/-
Regularised products of ratios and their Gamma and sine values.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Regularised products

The products of `(w + h + n)/(w + n)` over positive `n`, regularised by harmonic numbers, tend to a
quotient of Gamma values, and over all integers `n`, taken symmetrically, to a quotient of sines.
-/

namespace RegularisedProduct

/-- The regularised product converges to a quotient of Gamma values. -/
theorem tendsto_regularisedProduct (w h : ℂ) (hw : ∀ n : ℕ, w + n + 1 ≠ 0)
    (hwh : ∀ n : ℕ, w + h + n + 1 ≠ 0) :
    Filter.Tendsto (fun N : ℕ => Complex.exp (h * ((Real.eulerMascheroniConstant : ℂ) -
        (harmonic N : ℂ))) * ∏ n ∈ Finset.range N, (w + h + n + 1) / (w + n + 1))
      Filter.atTop (nhds (Complex.Gamma (1 + w) / Complex.Gamma (1 + w + h))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hne : Complex.Gamma (1 + w + h) ≠ 0 := Complex.Gamma_ne_zero fun m hm =>
    hwh m (by linear_combination hm)
  have hA := (Complex.GammaSeq_tendsto_Gamma (1 + w)).div
    (Complex.GammaSeq_tendsto_Gamma (1 + w + h)) hne
  have hB : Filter.Tendsto (fun N : ℕ => Complex.exp (h *
      ((Real.eulerMascheroniConstant - ((harmonic (N + 1) : ℚ) : ℝ) + Real.log N : ℝ) : ℂ)))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun N : ℕ => Real.eulerMascheroniConstant -
        (((harmonic N : ℚ) : ℝ) - Real.log N) - 1 / ((N : ℝ) + 1)) Filter.atTop
        (nhds (Real.eulerMascheroniConstant - Real.eulerMascheroniConstant - 0)) :=
      ((tendsto_const_nhds.sub Real.tendsto_harmonic_sub_log).sub
        tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_self, sub_zero] at h1
    have h2 := Filter.Tendsto.cexp ((Complex.continuous_ofReal.tendsto 0).comp h1 |>.const_mul h)
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h2
    refine h2.congr fun N => ?_
    congr 2
    simp only [Function.comp_apply]
    congr 1
    rw [harmonic_succ]
    push_cast
    ring
  have := hA.mul hB
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [Pi.div_apply, Complex.GammaSeq]
  rw [Complex.cpow_def_of_ne_zero hN', Complex.cpow_def_of_ne_zero hN', ← Complex.natCast_log,
    Finset.prod_div_distrib]
  have hf : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  have e : Complex.exp (h * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (N + 1) : ℂ))) *
      Complex.exp ((Real.log N : ℂ) * (1 + w + h)) =
      Complex.exp ((Real.log N : ℂ) * (1 + w)) * Complex.exp (h *
        ((Real.eulerMascheroniConstant - ((harmonic (N + 1) : ℚ) : ℝ) + Real.log N : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have p1 : ∏ n ∈ Finset.range (N + 1), (w + h + n + 1) =
      ∏ n ∈ Finset.range (N + 1), (1 + w + h + (n : ℂ)) :=
    Finset.prod_congr rfl fun n _ => by ring
  have p2 : ∏ n ∈ Finset.range (N + 1), (w + n + 1) =
      ∏ n ∈ Finset.range (N + 1), (1 + w + (n : ℂ)) :=
    Finset.prod_congr rfl fun n _ => by ring
  rw [p1, p2]
  have hP : ∏ n ∈ Finset.range (N + 1), (1 + w + (n : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun n _ e => hw n (by linear_combination e)
  have hQ : ∏ n ∈ Finset.range (N + 1), (1 + w + h + (n : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun n _ e => hwh n (by linear_combination e)
  have eN : Complex.exp ((Real.log N : ℂ) * (1 + w + h)) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  linear_combination -e

/-- The symmetric product of `(w + h + j)/(w + j)` converges to a quotient of sines. -/
theorem tendsto_monodromy (w h : ℂ) (hw : w.im ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ => (w + h) / w * ∏ j ∈ Finset.range N,
        (w + h + ((j : ℂ) + 1)) / (w + ((j : ℂ) + 1)) *
          ((w + h + -((j : ℂ) + 1)) / (w + -((j : ℂ) + 1))))
      Filter.atTop (nhds (Complex.sin (Real.pi * (w + h)) / Complex.sin (Real.pi * w))) := by
  have hsin : Complex.sin (Real.pi * w) ≠ 0 := fun e => by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 e
    have := congrArg Complex.im hk
    simp [hw, Real.pi_ne_zero] at this
  refine ((Complex.tendsto_euler_sin_prod (w + h)).div
    (Complex.tendsto_euler_sin_prod w) hsin).congr fun N => ?_
  have hw0 : w ≠ 0 := fun e => hw (by simp [e])
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Pi.div_apply]
  rw [mul_div_mul_comm, mul_div_mul_left _ _ hpi, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  have hp : w + ((j : ℂ) + 1) ≠ 0 := fun e => hw (by simpa using congrArg Complex.im e)
  have hm : w + -((j : ℂ) + 1) ≠ 0 := fun e => hw (by simpa using congrArg Complex.im e)
  have hden : ((j : ℂ) + 1) ^ 2 - w ^ 2 ≠ 0 := by
    rw [show ((j : ℂ) + 1) ^ 2 - w ^ 2 = -((w + ((j : ℂ) + 1)) * (w + -((j : ℂ) + 1))) by ring]
    exact neg_ne_zero.2 (mul_ne_zero hp hm)
  field_simp
  ring

/-- For `|y| > 1` the series of `(q y - q⁻¹)/(y - 1)` in powers of `1/y`. -/
theorem hasSum_top (q y : ℂ) (hy : 1 < ‖y‖) :
    HasSum (fun n : ℕ => (if n = 0 then q else q - q⁻¹) * y⁻¹ ^ n)
      ((q * y - q⁻¹) / (y - 1)) := by
  have hy0 : y ≠ 0 := fun e => by simp [e] at hy; linarith
  have hy1 : y - 1 ≠ 0 := sub_ne_zero.2 fun e => by simp [e] at hy
  have hr : ‖y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hy
  have h1 := ((hasSum_geometric_of_norm_lt_one hr).mul_left (q - q⁻¹)).add
    (hasSum_single (f := fun n : ℕ => if n = 0 then q⁻¹ else 0) 0 fun n hn => if_neg hn)
  have e : (q - q⁻¹) * (1 - y⁻¹)⁻¹ + (if (0 : ℕ) = 0 then q⁻¹ else 0) =
      (q * y - q⁻¹) / (y - 1) := by
    rw [if_pos rfl, show (1 : ℂ) - y⁻¹ = (y - 1) / y by field_simp, inv_div]
    field_simp
    ring
  rw [e] at h1
  refine h1.congr_fun fun n => ?_
  rcases n with _ | n <;> simp

/-- For `|y| < 1` the series of `(q y - q⁻¹)/(y - 1)` in powers of `y`. -/
theorem hasSum_bottom (q y : ℂ) (hy : ‖y‖ < 1) :
    HasSum (fun n : ℕ => (if n = 0 then q⁻¹ else q⁻¹ - q) * y ^ n)
      ((q * y - q⁻¹) / (y - 1)) := by
  have hy1 : y - 1 ≠ 0 := sub_ne_zero.2 fun e => by simp [e] at hy
  have h1 := ((hasSum_geometric_of_norm_lt_one hy).mul_left (q⁻¹ - q)).add
    (hasSum_single (f := fun n : ℕ => if n = 0 then q else 0) 0 fun n hn => if_neg hn)
  have e : (q⁻¹ - q) * (1 - y)⁻¹ + (if (0 : ℕ) = 0 then q else 0) =
      (q * y - q⁻¹) / (y - 1) := by
    rw [if_pos rfl, show (1 : ℂ) - y = -(y - 1) by ring, inv_neg]
    field_simp
    ring
  rw [e] at h1
  refine h1.congr_fun fun n => ?_
  rcases n with _ | n <;> simp

/-- The quotient of sines as a function of `y = exp(2πiw)`. -/
theorem sin_div_sin (w h : ℂ) :
    Complex.sin (Real.pi * (w + h)) / Complex.sin (Real.pi * w) =
      (Complex.exp (Real.pi * Complex.I * h) * Complex.exp (2 * Real.pi * Complex.I * w) -
        (Complex.exp (Real.pi * Complex.I * h))⁻¹) /
      (Complex.exp (2 * Real.pi * Complex.I * w) - 1) := by
  set E := Complex.exp (Real.pi * w * Complex.I) with hE
  set Q := Complex.exp (Real.pi * Complex.I * h) with hQ
  have e2 : Complex.exp (2 * Real.pi * Complex.I * w) = E * E := by
    rw [hE, ← Complex.exp_add]; congr 1; ring
  have e3 : Complex.exp (Real.pi * (w + h) * Complex.I) = E * Q := by
    rw [hE, hQ, ← Complex.exp_add]; congr 1; ring
  have e4 : Complex.exp (-(Real.pi * (w + h)) * Complex.I) = (E * Q)⁻¹ := by
    rw [← e3, ← Complex.exp_neg]; congr 1; ring
  have e5 : Complex.exp (-(Real.pi * w) * Complex.I) = E⁻¹ := by
    rw [hE, ← Complex.exp_neg]; congr 1; ring
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.sin, Complex.sin, e3, e4, e5, e2, ← hE]
  by_cases hEE : E * E = 1
  · have : E⁻¹ - E = 0 := by
      rw [sub_eq_zero]
      exact inv_eq_of_mul_eq_one_left hEE
    simp [this, hEE]
  · have h1 : E * E - 1 ≠ 0 := sub_ne_zero.2 hEE
    have hA : (E * Q)⁻¹ - E * Q = -((E * E * (Q * Q) - 1) / (E * Q)) := by field_simp; ring
    have hB : E⁻¹ - E = -((E * E - 1) / E) := by field_simp; ring
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [hA, hB]
    field_simp

end RegularisedProduct
