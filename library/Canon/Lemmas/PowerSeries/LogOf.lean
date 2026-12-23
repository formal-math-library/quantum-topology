/-
Lemmas on the formal logarithm `PowerSeries.logOf` and on rescaling of power series.
-/
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.NumberTheory.Bernoulli

/-!
# The logarithmic derivative of a formal power series

For a power series `f` with constant term `1` over a `ℚ`-algebra, Mathlib defines
`PowerSeries.logOf f = log (1 + (f - 1))`. This file proves the differential equation
`f * (logOf f)' = f'`, reads off the first two coefficients of `logOf f` and writes every
coefficient as a finite sum over the powers of `f - 1`.

## The logarithm of `sinh (x / 2) / (x / 2)`

Let `S` be a rational power series with `x * S = e ^ (x / 2) - e ^ (-x / 2)`, that is,
`S = sinh (x / 2) / (x / 2)`. Its logarithmic derivative is `(1 / 2) coth (x / 2) - 1 / x`, and
`(x / 2) coth (x / 2) = x / (e ^ x - 1) + x / 2` is the exponential generating series of the
Bernoulli numbers with the linear term removed. Comparing coefficients, the `n`-th coefficient
of `log S` is `bernoulli n / (n * n !)` for `1 < n`, and the first two vanish. The series `S` is
a hypothesis here, so that the lemmas apply to any definition of it.
-/

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The geometric series `∑ (-1) ^ n X ^ n` is the inverse of `1 + X`. -/
theorem mk_neg_one_pow_mul_one_add_X :
    (mk fun n => algebraMap ℚ A ((-1) ^ n) : A⟦X⟧) * (1 + X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero n), pow_succ]
    simp

/-- The logarithmic derivative: `f * (log f)' = f'` for a power series `f` with constant
term `1`. -/
theorem mul_derivative_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX A (logOf f) = d⁄dX A f := by
  have hg : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [logOf_eq, derivative_subst hg, deriv_log, map_sub, Derivation.map_one_eq_zero, sub_zero,
    ← mul_assoc]
  have h := congrArg (subst (f - 1)) (mk_neg_one_pow_mul_one_add_X (A := A))
  rw [subst_mul hg, subst_add hg, subst_X hg, ← coe_substAlgHom hg, map_one, coe_substAlgHom hg,
    add_sub_cancel] at h
  rw [mul_comm f, h, one_mul]

/-- The derivative of `f (a x)` is `a f' (a x)`. -/
theorem derivative_rescale {R : Type*} [CommSemiring R] (a : R) (f : R⟦X⟧) :
    d⁄dX R (rescale a f) = C a * rescale a (d⁄dX R f) := by
  ext n
  rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]
  ring

/-- The coefficient of `X` in the logarithm of a series `f` with constant term `1` is that
of `f`. -/
theorem coeff_one_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  have h := congrArg (coeff 0) (mul_derivative_logOf hf)
  simpa [coeff_derivative, coeff_mul, hf] using h

/-- The coefficient of `X ^ 2` in the logarithm of a series `f = 1 + a X + b X ^ 2 + ⋯`
is `b - a ^ 2 / 2`, stated without division. -/
theorem two_mul_coeff_two_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    2 * coeff 2 (logOf f) = 2 * coeff 2 f - coeff 1 f ^ 2 := by
  have h := congrArg (coeff 1) (mul_derivative_logOf hf)
  rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons] at h
  simp [coeff_derivative, hf, coeff_one_logOf hf] at h
  linear_combination h

/-- The coefficients of the logarithm of a series `f` with constant term `1`: the series
`log (1 + u) = ∑ (-1) ^ (k + 1) u ^ k / k` at `u = f - 1` contributes to the coefficient of
`X ^ n` through its terms with `1 ≤ k ≤ n` only. -/
theorem coeff_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    coeff n (logOf f)
      = ∑ k ∈ Finset.Icc 1 n, algebraMap ℚ A ((-1) ^ (k + 1) / k) * coeff n ((f - 1) ^ k) := by
  have h0 : constantCoeff (f - 1) = 0 := by simp [hf]
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' h0),
    finsum_eq_sum_of_support_subset (s := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [coeff_log, if_neg (by rw [Finset.mem_Icc] at hk; omega), smul_eq_mul]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_Icc, Set.mem_Icc]
    by_contra hc
    apply hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · obtain ⟨c, hc'⟩ := X_dvd_iff.mpr h0
      rw [hc', mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

/-- Over `ℚ`, the coefficient of `X ^ n` in the sum `∑ (-1) ^ (k + 1) (f - 1) ^ k / k` over
`1 ≤ k ≤ n` is that of the logarithm of `f`, for a series `f` with constant term `1`. -/
theorem coeff_sum_Icc_smul_sub_one_pow {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    coeff n (∑ k ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ (k + 1) / k) • (f - 1) ^ k)
      = coeff n (logOf f) := by
  rw [coeff_logOf hf, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]

/-- The exponential of a power series without constant term has constant term `1`. -/
theorem constantCoeff_exp_subst {g : A⟦X⟧} (hg : constantCoeff g = 0) :
    constantCoeff ((exp A).subst g) = 1 := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hs, finsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hg, zero_pow hn, smul_zero]

/-- The exponential of the logarithm: `exp (log f) = f` for a power series `f` with constant
term `1` over a torsion-free `ℚ`-algebra. -/
theorem exp_subst_logOf [IsAddTorsionFree A] {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    (exp A).subst (logOf f) = f := by
  have hL : constantCoeff (logOf f) = 0 := constantCoeff_logOf hf
  have hs : HasSubst (logOf f) := HasSubst.of_constantCoeff_zero' hL
  set G := (exp A).subst (logOf f) with hG
  have hG0 : constantCoeff G = 1 := constantCoeff_exp_subst hL
  have dG : d⁄dX A G = G * d⁄dX A (logOf f) := by
    rw [hG, derivative_subst hs, derivative_exp]
  have hfu : IsUnit f := by
    rw [isUnit_iff_constantCoeff, hf]
    exact isUnit_one
  obtain ⟨u, rfl⟩ := hfu
  have key : d⁄dX A (G * ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) = 0 := by
    rw [Derivation.leibniz, derivative_inv, dG, smul_eq_mul, smul_eq_mul]
    have h1 := mul_derivative_logOf hf
    have h2 : ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) * (u : A⟦X⟧) = 1 := by simp
    linear_combination (G * ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) ^ 2) * h1
      + (- G * ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) * d⁄dX A (logOf (u : A⟦X⟧))) * h2
  have hc : G * ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) = 1 := by
    refine derivative.ext (by rw [key, Derivation.map_one_eq_zero]) ?_
    have h3 : constantCoeff (((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) = 1 := by
      have := congrArg constantCoeff (Units.inv_mul u)
      rw [map_mul, hf, mul_one, map_one] at this
      exact this
    rw [map_mul, hG0, h3, mul_one, map_one]
  calc G = G * ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) * u := by rw [mul_assoc, Units.inv_mul, mul_one]
    _ = u := by rw [hc, one_mul]

end PowerSeries

open PowerSeries

namespace PowerSeries

/-- `e ^ (x / 2) * e ^ (x / 2) = e ^ x`. -/
theorem rescale_half_exp_mul_self :
    rescale (1 / 2 : ℚ) (exp ℚ) * rescale (1 / 2 : ℚ) (exp ℚ) = exp ℚ := by
  have h := congrArg (rescale (1 / 2 : ℚ)) (exp_pow_eq_rescale_exp (A := ℚ) 2)
  rw [rescale_rescale, map_pow] at h
  norm_num at h
  rw [← sq, h]

/-- `e ^ (x / 2) * e ^ (-x / 2) = 1`. -/
theorem rescale_half_exp_mul_rescale_neg_half_exp :
    rescale (1 / 2 : ℚ) (exp ℚ) * rescale (-(1 / 2) : ℚ) (exp ℚ) = 1 := by
  have h := congrArg (rescale (1 / 2 : ℚ)) (exp_mul_exp_neg_eq_one (A := ℚ))
  rw [map_mul, map_one] at h
  rw [← h]
  congr 1
  rw [evalNegHom, rescale_rescale]
  norm_num

variable {S : ℚ⟦X⟧}

/-- A series `S` with `x * S = e ^ (x / 2) - e ^ (-x / 2)` has constant term `1`. -/
theorem constantCoeff_eq_one_of_X_mul_eq
    (hS : X * S = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) :
    constantCoeff S = 1 := by
  have h := congrArg (coeff 1) hS
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, map_sub, coeff_rescale, coeff_rescale,
    coeff_exp] at h
  rw [← coeff_zero_eq_constantCoeff_apply, h]
  norm_num

/-- For `S = sinh (x / 2) / (x / 2)`, the series `x * (log S)'` is
`x / (e ^ x - 1) - 1 + x / 2`: the generating series of the numbers `bernoulli n / n !` with
its constant and linear terms removed. -/
theorem X_mul_derivative_logOf_of_X_mul_eq
    (hS : X * S = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) :
    X * d⁄dX ℚ (logOf S) = bernoulliPowerSeries ℚ - 1 + C (1 / 2 : ℚ) * X := by
  have hne : (exp ℚ - 1 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h1 := congrArg (coeff 1) h
    simp [coeff_exp] at h1
  refine mul_left_cancel₀ hne ?_
  set H := rescale (1 / 2 : ℚ) (exp ℚ) with hH
  set H' := rescale (-(1 / 2) : ℚ) (exp ℚ) with hH'
  set L := d⁄dX ℚ (logOf S) with hL
  have h1 : S * L = d⁄dX ℚ S := mul_derivative_logOf (constantCoeff_eq_one_of_X_mul_eq hS)
  have hHH : H * H = exp ℚ := rescale_half_exp_mul_self
  have hHH' : H * H' = 1 := rescale_half_exp_mul_rescale_neg_half_exp
  have dH : d⁄dX ℚ H = C (1 / 2 : ℚ) * H := by rw [hH, derivative_rescale, derivative_exp]
  have dH' : d⁄dX ℚ H' = C (-(1 / 2) : ℚ) * H' := by rw [hH', derivative_rescale, derivative_exp]
  have h3 : S + X * d⁄dX ℚ S = C (1 / 2 : ℚ) * H - C (-(1 / 2) : ℚ) * H' := by
    have := congrArg (d⁄dX ℚ) hS
    rw [Derivation.leibniz, derivative_X, map_sub, dH, dH'] at this
    simpa [add_comm] using this
  have hB := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hC : C (-(1 / 2) : ℚ) = - C (1 / 2 : ℚ) := by simp
  rw [hC] at h3
  have key : (H * H - 1) * (X * L) = H * ((H - H') * L * X) := by
    linear_combination (X * L) * hHH'
  rw [← hHH, key, ← hS]
  have hXS : X * S * L * X = X * (X * (S * L)) := by ring
  rw [hXS, h1]
  have h4 : X * d⁄dX ℚ S = C (1 / 2 : ℚ) * H + C (1 / 2 : ℚ) * H' - S := by
    linear_combination h3
  rw [h4]
  have h5 : H * (X * (C (1 / 2 : ℚ) * H + C (1 / 2 : ℚ) * H' - S))
      = C (1 / 2 : ℚ) * X * (H * H) + C (1 / 2 : ℚ) * X * (H * H') - H * (X * S) := by ring
  rw [h5, hS, hHH', hHH]
  have h6 : H * (H - H') = H * H - H * H' := by ring
  rw [h6, hHH, hHH']
  have hc : (C (1 / 2 : ℚ) : ℚ⟦X⟧) * 2 = 1 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  linear_combination (-1 : ℚ⟦X⟧) * hB + X * hc

/-- For `S = sinh (x / 2) / (x / 2)`, the coefficient of `x` in `log S` vanishes. -/
theorem coeff_one_logOf_of_X_mul_eq
    (hS : X * S = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) :
    coeff 1 (logOf S) = 0 := by
  have h := congrArg (coeff 1) (X_mul_derivative_logOf_of_X_mul_eq hS)
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_derivative] at h
  simp [bernoulliPowerSeries, coeff_one, bernoulli_one] at h
  linarith

/-- For `S = sinh (x / 2) / (x / 2)` and `1 < n`, the coefficient of `x ^ n` in `log S` is
`bernoulli n / (n * n !)`. -/
theorem coeff_logOf_of_X_mul_eq
    (hS : X * S = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ))
    {n : ℕ} (hn : 1 < n) :
    coeff n (logOf S) = bernoulli n / (n * n.factorial) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  have h := congrArg (coeff (m + 1)) (X_mul_derivative_logOf_of_X_mul_eq hS)
  rw [coeff_succ_X_mul, coeff_derivative, map_add, map_sub, coeff_one,
    if_neg (Nat.succ_ne_zero m), sub_zero, coeff_succ_mul_X, coeff_C, if_neg hm, add_zero,
    bernoulliPowerSeries, coeff_mk] at h
  have hpos : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hfact : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  rw [eq_div_iff (mul_ne_zero hpos hfact), ← mul_assoc, h]
  simp
  field_simp

end PowerSeries

/-- `B 4 = -1 / 30`. -/
theorem bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

/-- `B 6 = 1 / 42`. -/
theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, bernoulli'_eq_zero_of_odd (n := 5) (by decide) (by norm_num)]
