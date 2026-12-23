/-
The series `2 log(√(1 + z²/4) + z/2)` and `h / log(1 + h)` of the `z`-expansion.
-/
import Canon.Lemmas.PowerSeries.LogOf
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The series of the change of variable `N h = S(z) B(h)`

For `z = q^{N/2} - q^{-N/2}` and `h = q - 1` one has `N h = S(z) B(h)` with
`S(z) = 2 log(√(1 + z²/4) + z/2)` and `B(h) = h / log(1 + h)`. This file proves the facts on
these two rational power series that the `z`-expansion of the coloured Jones polynomials
(`MelvinMorton.zExpansion`) rests on.

The square root enters through its two properties: `R` is a series with `R * R = 1 + z²/4` and
with constant term `1`, and `S(z)` is written out as `2 * logOf (R + (1 / 2) • X)`. Likewise
`B` is a series with `log(1 + h) * B = h`. The binomial series of exponent `1/2` at `z²/4` is
such an `R` (`subst_binomialSeries_half_mul_self`), and the inverse of `log(1 + h) / h` is such a
`B` (`log_mul_inv_mk_coeff_succ_log`).

* `derivative_zLog_mul`: `S'(z) √(1 + z²/4) = 1`.
* `subst_zLog`: `S((1 + h)^{N/2} - (1 + h)^{-N/2}) = N log(1 + h)`.
* `rescale_neg_one_zLog`, `coeff_subst_zLog_sq_of_odd`: `S` is odd, and a series in `S(z)²` has
  even powers of `z` only.
* `sum_coeff_subst_sq_eq`, `sum_coeff_subst_subst_zLog_sq`: the regrouping of
  `∑ₘ Gₘ(h) (N h)^{2m}` as a series in `h` whose coefficients are series in `S(z)²`.
-/

open PowerSeries

namespace MelvinMorton

/-! ### Power series with rational coefficients -/

/-- Multiplying the power series `(1 / 2) • f` by `2` gives back `f`. -/
theorem two_mul_half_smul (f : ℚ⟦X⟧) : (2 : ℚ⟦X⟧) * ((1 / 2 : ℚ) • f) = f := by
  rw [mul_smul_comm, two_mul, ← two_smul ℚ f, smul_smul]
  norm_num

/-- Multiplying the power series `(1 / 4) • f` by `4` gives back `f`. -/
theorem four_mul_quarter_smul (f : ℚ⟦X⟧) : (4 : ℚ⟦X⟧) * ((1 / 4 : ℚ) • f) = f := by
  rw [mul_smul_comm, show (4 : ℚ⟦X⟧) * f = (4 : ℚ) • f by rw [Algebra.smul_def, map_ofNat],
    smul_smul]
  norm_num

/-- The derivative of a numeral, seen as a constant power series over `ℚ`, is zero. -/
theorem derivative_ofNat (n : ℕ) [n.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat, Derivation.map_natCast]

/-- A numeral at least two is not zero as a power series over `ℚ`. -/
theorem ofNat_ne_zero (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℚ⟦X⟧) ≠ 0 := by
  intro h0
  have := congrArg constantCoeff h0
  rw [map_ofNat constantCoeff n, map_zero] at this
  exact OfNat.ofNat_ne_zero n this

/-- The constant term of `f(a)` is that of `f`, for a series `a` without constant term. -/
theorem constantCoeff_subst_of_constantCoeff_eq_zero {a : ℚ⟦X⟧} (ha : constantCoeff a = 0)
    (f : ℚ⟦X⟧) : constantCoeff (f.subst a) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow hd, smul_zero]

/-- Substituting a series `a` without constant term into `f` does not change the coefficient of
degree `0`. -/
theorem coeff_zero_subst {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (f : ℚ⟦X⟧) :
    coeff 0 (PowerSeries.subst a f) = coeff 0 f := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_of_constantCoeff_eq_zero ha,
    coeff_zero_eq_constantCoeff_apply]

/-- The coefficients of a power of a series without constant term vanish below the exponent. -/
theorem coeff_pow_eq_zero_of_lt {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) {l j : ℕ} (h : l < j) :
    coeff l (a ^ j) = 0 := by
  apply coeff_of_lt_order
  have h1 : (j : ℕ∞) ≤ (a ^ j).order := le_order_pow_of_constantCoeff_eq_zero j ha
  exact lt_of_lt_of_le (by exact_mod_cast h) h1

/-- The coefficient of `Xʲ` in the `j`-th power of a series without constant term. -/
theorem coeff_pow_self {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (j : ℕ) :
    coeff j (a ^ j) = coeff 1 a ^ j := by
  obtain ⟨b, rfl⟩ := X_dvd_iff.mpr ha
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_pow, ← coeff_zero_eq_constantCoeff_apply, ← coeff_succ_X_mul]

/-- The coefficients of a substitution `f(a)`, for `a` without constant term, as finite sums. -/
theorem coeff_subst_eq_sum_range_rat {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (f : ℚ⟦X⟧) (l : ℕ) :
    coeff l (f.subst a) = ∑ j ∈ Finset.range (l + 1), coeff j f * coeff l (a ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_sum_of_support_subset (s := Finset.range (l + 1))]
  · simp
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hj
    rw [coeff_pow_eq_zero_of_lt ha (by omega), smul_zero]

/-- The coefficients of `f(a)` below the order of `a` vanish, the constant term aside. -/
theorem coeff_subst_eq_zero_of_forall_le {a : ℚ⟦X⟧} {l : ℕ} (hl : 0 < l)
    (ha : ∀ i ≤ l, coeff i a = 0) (f : ℚ⟦X⟧) : coeff l (PowerSeries.subst a f) = 0 := by
  have ha0 : constantCoeff a = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact ha 0 (Nat.zero_le l)
  obtain ⟨b, rfl⟩ : X ^ (l + 1) ∣ a := X_pow_dvd_iff.mpr fun i hi => ha i (by omega)
  rw [coeff_subst_eq_sum_range_rat ha0]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, coeff_one, if_neg hl.ne', mul_zero]
  · have hlt : ¬ (l + 1) * j ≤ l := by
      have : l + 1 ≤ (l + 1) * j := Nat.le_mul_of_pos_right _ hj
      omega
    rw [mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg hlt, mul_zero]

/-- The coefficient of `X` in a product of two series. -/
theorem coeff_one_mul (f g : ℚ⟦X⟧) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one]

/-- The coefficient of `X²` in a product of two series. -/
theorem coeff_two_mul (f g : ℚ⟦X⟧) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]

/-- The linear coefficient of `f(a)`, for a series `a` without constant term. -/
theorem coeff_one_subst {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (f : ℚ⟦X⟧) :
    coeff 1 (PowerSeries.subst a f) = coeff 1 f * coeff 1 a := by
  rw [coeff_subst_eq_sum_range_rat ha, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
    pow_one, coeff_one, if_neg one_ne_zero, mul_zero, zero_add]

/-- The coefficient of `X²` of `f(y²)`, for a series `y` without constant term. -/
theorem coeff_two_subst_sq {y : ℚ⟦X⟧} (hy : constantCoeff y = 0) (f : ℚ⟦X⟧) :
    coeff 2 (PowerSeries.subst (y ^ 2) f) = coeff 1 f * coeff 1 y ^ 2 := by
  have h0 : constantCoeff (y ^ 2) = 0 := by rw [map_pow, hy]; norm_num
  have h4 : coeff 2 ((y ^ 2) ^ 2) = 0 := by
    rw [← pow_mul]
    exact coeff_pow_eq_zero_of_lt hy (by norm_num)
  rw [coeff_subst_eq_sum_range_rat h0, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, coeff_pow_self hy, coeff_one, h4]
  simp

/-- The linear coefficient of a power of a series with constant term `1`. -/
theorem coeff_one_pow_of_constantCoeff_eq_one {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) (j : ℕ) :
    coeff 1 (f ^ j) = j * coeff 1 f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, coeff_one_mul, ih, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, hf, map_pow, hf, one_pow]
    push_cast
    ring

/-- `(1 + X) * log(1 + X)' = 1`. -/
theorem one_add_X_mul_derivative_log : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (log ℚ) = 1 := by
  rw [deriv_log, mul_comm]
  exact mk_neg_one_pow_mul_one_add_X

/-- The logarithm of `(1 + X) ^ (N / 2)` is `(N / 2) log(1 + X)`. -/
theorem two_mul_logOf_binomialSeries (N : ℕ) :
    (2 : ℚ⟦X⟧) * logOf (PowerSeries.binomialSeries ℚ ((N : ℚ) / 2)) = (N : ℚ⟦X⟧) * log ℚ := by
  set u : ℚ⟦X⟧ := PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) with hu
  have hu0 : constantCoeff u = 1 := binomialSeries_constantCoeff _
  have huu : u * u = (1 + X) ^ N := by
    rw [hu, ← binomialSeries_add, add_halves]
    exact binomialSeries_nat (A := ℚ) (R := ℚ) N
  have hune : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu0
    exact zero_ne_one hu0
  have h1X : (1 + X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hd : (1 + X) * (2 * (u * d⁄dX ℚ u)) = (N : ℚ⟦X⟧) * (u * u) := by
    have h := congrArg (d⁄dX ℚ) huu
    rw [Derivation.leibniz, derivative_pow, map_add, Derivation.map_one_eq_zero, derivative_X,
      zero_add, mul_one, smul_eq_mul] at h
    rw [huu]
    rcases N with _ | k
    · simp only [Nat.cast_zero, zero_mul] at h ⊢
      linear_combination (1 + X) * h
    · rw [Nat.add_sub_cancel] at h
      rw [pow_succ]
      linear_combination (1 + X) * h
  have hlog := mul_derivative_logOf hu0
  apply derivative.ext
  · rw [Derivation.leibniz, Derivation.leibniz, derivative_ofNat, Derivation.map_natCast,
      smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul, smul_eq_mul]
    apply mul_left_cancel₀ (mul_ne_zero h1X (mul_ne_zero hune hune))
    linear_combination (2 * (1 + X) * u) * hlog + hd -
      (N : ℚ⟦X⟧) * (u * u) * one_add_X_mul_derivative_log
  · rw [map_mul, map_mul, constantCoeff_logOf hu0, constantCoeff_log, mul_zero, mul_zero]

/-! ### The square root `√(1 + z²/4)` -/

/-- The series `(1 / 4) • X ^ 2` can be substituted into power series. -/
theorem hasSubst_quarter_sq : HasSubst ((1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2) :=
  HasSubst.of_constantCoeff_zero' (by simp)

/-- The square of the binomial series of exponent `1 / 2` over `ℚ` is `1 + X`. -/
theorem binomialSeries_half_mul_self :
    PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + X := by
  rw [← binomialSeries_add]
  norm_num
  simpa using binomialSeries_nat (A := ℚ) (R := ℚ) 1

/-- The binomial series of exponent `1/2` at `z²/4` is a square root of `1 + z²/4`. -/
theorem subst_binomialSeries_half_mul_self :
    PowerSeries.subst ((1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) *
        PowerSeries.subst ((1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
          (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) =
      1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2 := by
  have h := congrArg (substAlgHom hasSubst_quarter_sq) binomialSeries_half_mul_self
  rw [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h
  exact h

/-- The binomial series of exponent `1/2` at `z²/4` has the constant term `1`. -/
theorem constantCoeff_subst_binomialSeries_half :
    constantCoeff (PowerSeries.subst ((1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
      (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) = 1 := by
  rw [constantCoeff_subst_of_constantCoeff_eq_zero (by simp), binomialSeries_constantCoeff]

/-- A square root of `1 + z²/4` with constant term `1` is an even series. -/
theorem rescale_neg_one_sqrt {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) : rescale (-1 : ℚ) R = R := by
  have h1 : rescale (-1 : ℚ) (1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2) =
      1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2 := by
    ext n
    rw [coeff_rescale]
    rcases n.even_or_odd with hn | hn
    · rw [hn.neg_one_pow, one_mul]
    · have h2 : n ≠ 2 := by
        rintro rfl
        exact absurd hn (by decide)
      rw [map_add, coeff_one, if_neg hn.pos.ne', coeff_smul, coeff_X_pow, if_neg h2]
      simp
  have h3 : rescale (-1 : ℚ) R * rescale (-1 : ℚ) R = R * R := by
    rw [← map_mul, hR, h1]
  rcases mul_self_eq_mul_self_iff.mp h3 with h | h
  · exact h
  · exfalso
    have h4 := congrArg (coeff 0) h
    rw [coeff_rescale, pow_zero, one_mul, map_neg, coeff_zero_eq_constantCoeff_apply, hR0] at h4
    norm_num at h4

/-- A series `R` with `R * R = 1 + (1 / 4) • X ^ 2` and constant term `1` has no term of degree `1`.
-/
theorem coeff_one_sqrt {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) : coeff 1 R = 0 := by
  have h := congrArg (coeff 1) (rescale_neg_one_sqrt hR hR0)
  rw [coeff_rescale] at h
  linarith

/-- `√(1 + z²/4) = 1 + z²/8 + ⋯`. -/
theorem coeff_two_sqrt {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) : coeff 2 R = 1 / 8 := by
  have h := congrArg (coeff 2) hR
  rw [coeff_two_mul, coeff_one_sqrt hR hR0, coeff_zero_eq_constantCoeff_apply, hR0, map_add,
    coeff_one, coeff_smul, coeff_X_pow] at h
  norm_num at h
  linarith

/-! ### The series `2 log(√(1 + z²/4) + z/2)` -/

/-- If `R` has constant term `1`, so has `R + (1 / 2) • X`. -/
theorem constantCoeff_add_half_smul_X {R : ℚ⟦X⟧} (hR0 : constantCoeff R = 1) :
    constantCoeff (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧)) = 1 := by
  rw [map_add, hR0]
  simp

/-- The derivative of `2 log(√(1 + z²/4) + z/2)` is `1 / √(1 + z²/4)`. -/
theorem derivative_zLog_mul {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) :
    d⁄dX ℚ (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) * R = 1 := by
  have h1 : (4 : ℚ⟦X⟧) * (R * R) = 4 + X ^ 2 := by
    rw [hR, mul_add, mul_one, four_mul_quarter_smul]
  have h2 : (4 : ℚ⟦X⟧) * (R * d⁄dX ℚ R) = X := by
    have h := congrArg (d⁄dX ℚ) h1
    rw [Derivation.leibniz, Derivation.leibniz, derivative_ofNat, map_add, derivative_ofNat,
      derivative_pow, derivative_X] at h
    simp only [smul_eq_mul, zero_add, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one] at h
    apply mul_left_cancel₀ (ofNat_ne_zero 2)
    linear_combination h
  have h3 : (2 * R + X) * d⁄dX ℚ (logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) =
      2 * d⁄dX ℚ R + 1 := by
    have h := mul_derivative_logOf (constantCoeff_add_half_smul_X hR0)
    rw [map_add, Derivation.map_smul, derivative_X] at h
    have e1 : (2 * R + X : ℚ⟦X⟧) = 2 * (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧)) := by
      rw [mul_add, two_mul_half_smul]
    have e2 : (2 * d⁄dX ℚ R + 1 : ℚ⟦X⟧) = 2 * (d⁄dX ℚ R + (1 / 2 : ℚ) • (1 : ℚ⟦X⟧)) := by
      rw [mul_add, two_mul_half_smul]
    rw [e1, e2, mul_assoc, h]
  apply mul_left_cancel₀ (ofNat_ne_zero 4)
  rw [Derivation.leibniz, derivative_ofNat, smul_zero, add_zero, smul_eq_mul]
  set g : ℚ⟦X⟧ := d⁄dX ℚ (logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧)))
  linear_combination (1 - 2 * R * g) * h1 + (2 * R - X) * h2 + 2 * R * (2 * R - X) * h3

/-- If `R` has constant term `1`, the series `2 * logOf (R + (1 / 2) • X)` has constant term `0`. -/
theorem constantCoeff_zLog {R : ℚ⟦X⟧} (hR0 : constantCoeff R = 1) :
    constantCoeff (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) = 0 := by
  rw [map_mul, constantCoeff_logOf (constantCoeff_add_half_smul_X hR0), mul_zero]

/-- `2 log(√(1 + z²/4) + z/2) = z + ⋯`. -/
theorem coeff_one_zLog {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) : coeff 1 (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) = 1 := by
  have h := congrArg constantCoeff (derivative_zLog_mul hR hR0)
  rw [map_mul, hR0, mul_one, map_one, ← coeff_zero_eq_constantCoeff_apply,
    coeff_derivative] at h
  simpa using h

/-- `2 log(√(1 + z²/4) + z/2) = z - z³/24 + ⋯`. -/
theorem coeff_three_zLog {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) :
    coeff 3 (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) = -(1 / 24) := by
  have h := congrArg (coeff 2) (derivative_zLog_mul hR hR0)
  rw [coeff_two_mul, coeff_one_sqrt hR hR0, mul_zero, add_zero, coeff_two_sqrt hR hR0,
    coeff_zero_eq_constantCoeff_apply R, hR0, coeff_derivative, coeff_derivative,
    coeff_one_zLog hR hR0, coeff_one] at h
  norm_num at h
  linarith

/-- `N log q = 2 log(√(1 + z²/4) + z/2)` for `z = q^{N/2} - q^{-N/2}`, as series in `h = q - 1`:
the series `2 log(√(1 + z²/4) + z/2)` at `z = (1 + h)^{N/2} - (1 + h)^{-N/2}` is
`N log(1 + h)`. -/
theorem subst_zLog {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) (N : ℕ) :
    PowerSeries.subst
        (PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) - PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)))
        (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) = (N : ℚ⟦X⟧) * log ℚ := by
  set u : ℚ⟦X⟧ := PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) with hu
  set v : ℚ⟦X⟧ := PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)) with hv
  have hu0 : constantCoeff u = 1 := binomialSeries_constantCoeff _
  have hv0 : constantCoeff v = 1 := binomialSeries_constantCoeff _
  have huv : u * v = 1 := by
    rw [hu, hv, ← binomialSeries_add, add_neg_cancel, binomialSeries_zero]
  have hz0 : constantCoeff (u - v) = 0 := by rw [map_sub, hu0, hv0, sub_self]
  have hsub : HasSubst (u - v) := HasSubst.of_constantCoeff_zero' hz0
  -- the square root at `z`
  have hS : (4 : ℚ⟦X⟧) * (PowerSeries.subst (u - v) R * PowerSeries.subst (u - v) R) =
      4 + (u - v) ^ 2 := by
    have h := congrArg (substAlgHom hsub) hR
    rw [map_mul, map_add, map_one, map_smul, map_pow, substAlgHom_X, coe_substAlgHom] at h
    rw [h, mul_add, mul_one, four_mul_quarter_smul]
  have hS0 : constantCoeff (PowerSeries.subst (u - v) R) = 1 := by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero hz0, hR0]
  have hSc : (2 : ℚ⟦X⟧) * PowerSeries.subst (u - v) R = u + v := by
    have hne : (2 : ℚ⟦X⟧) * PowerSeries.subst (u - v) R + (u + v) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      rw [map_add, map_mul, map_add, hS0, hu0, hv0, map_ofNat constantCoeff 2, map_zero] at this
      norm_num at this
    have h0 : ((2 : ℚ⟦X⟧) * PowerSeries.subst (u - v) R - (u + v)) *
        ((2 : ℚ⟦X⟧) * PowerSeries.subst (u - v) R + (u + v)) = 0 := by
      linear_combination hS - 4 * huv
    rcases mul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  have hf : PowerSeries.subst (u - v) (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧)) = u := by
    rw [subst_add hsub, subst_smul hsub, subst_X hsub]
    apply mul_left_cancel₀ (ofNat_ne_zero 2)
    rw [mul_add, two_mul_half_smul, hSc]
    ring
  have hf1 : HasSubst (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧) - 1) :=
    HasSubst.of_constantCoeff_zero'
      (by rw [map_sub, constantCoeff_add_half_smul_X hR0, map_one, sub_self])
  have hlog : PowerSeries.subst (u - v) (logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) = logOf u := by
    rw [logOf_eq, subst_comp_subst_apply hf1 hsub, subst_sub hsub, hf, logOf_eq]
    congr 2
    rw [← coe_substAlgHom hsub, map_one]
  rw [subst_mul hsub, hlog, ← coe_substAlgHom hsub, map_ofNat]
  exact two_mul_logOf_binomialSeries N

/-- `2 log(√(1 + z²/4) + z/2)` is an odd series. -/
theorem rescale_neg_one_zLog {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) :
    rescale (-1 : ℚ) (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) =
      -(2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) := by
  have hne : R ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hR0
    exact zero_ne_one hR0
  apply derivative.ext
  · apply mul_right_cancel₀ hne
    have h1 : rescale (-1 : ℚ) (d⁄dX ℚ (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧)))) *
        rescale (-1 : ℚ) R = 1 := by
      rw [← map_mul, derivative_zLog_mul hR hR0, map_one]
    rw [rescale_neg_one_sqrt hR hR0] at h1
    rw [derivative_rescale, mul_assoc, h1, mul_one, Derivation.map_neg, neg_mul,
      derivative_zLog_mul hR hR0, map_neg, map_one]
  · rw [map_neg, constantCoeff_zLog hR0, neg_zero, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale, coeff_zero_eq_constantCoeff_apply, constantCoeff_zLog hR0, mul_zero]

/-- `2 log(√(1 + z²/4) + z/2)` has no even coefficients. -/
theorem coeff_zLog_of_even {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) {l : ℕ} (hl : Even l) :
    coeff l (2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) = 0 := by
  have h := congrArg (coeff l) (rescale_neg_one_zLog hR hR0)
  rw [coeff_rescale, hl.neg_one_pow, map_neg] at h
  linarith

/-- The powers of `(2 log(√(1 + z²/4) + z/2))²` have no odd coefficients. -/
theorem coeff_zLog_sq_pow_of_odd {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) (j : ℕ) {l : ℕ} (hl : Odd l) :
    coeff l (((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2) ^ j) = 0 := by
  have h : rescale (-1 : ℚ) (((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2) ^ j) =
      ((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2) ^ j := by
    rw [map_pow, map_pow, rescale_neg_one_zLog hR hR0, neg_sq]
  have h2 := congrArg (coeff l) h
  rw [coeff_rescale, hl.neg_one_pow] at h2
  linarith

/-- A series in `(2 log(√(1 + z²/4) + z/2))²` has no odd coefficients. -/
theorem coeff_subst_zLog_sq_of_odd {R : ℚ⟦X⟧} (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2)
    (hR0 : constantCoeff R = 1) (f : ℚ⟦X⟧) {l : ℕ} (hl : Odd l) :
    coeff l (PowerSeries.subst ((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2) f) = 0 := by
  have h0 : constantCoeff ((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2) = 0 := by
    rw [map_pow, constantCoeff_zLog hR0]
    norm_num
  rw [coeff_subst_eq_sum_range_rat h0]
  exact Finset.sum_eq_zero fun j _ => by rw [coeff_zLog_sq_pow_of_odd hR hR0 j hl, mul_zero]

/-! ### The series `h / log(1 + h)` -/

/-- The inverse of the series `log(1 + h) / h = ∑ⱼ (-1)ʲ hʲ / (j + 1)`, times `log(1 + h)`,
is `h`. -/
theorem log_mul_inv_mk_coeff_succ_log :
    log ℚ * (PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧)⁻¹ = X := by
  have hL : X * (PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧) = log ℚ := by
    ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_mk]
  have h0 : constantCoeff (PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  calc log ℚ * (PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧)⁻¹
      = X * ((PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧) *
          (PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧)⁻¹) := by
        rw [← mul_assoc, hL]
    _ = X := by rw [PowerSeries.mul_inv_cancel _ h0, mul_one]

/-- A series `B` with `log(1 + h) B = h` times `log(1 + h) / h` is `1`. -/
theorem mk_coeff_succ_log_mul {B : ℚ⟦X⟧} (hB : log ℚ * B = X) :
    (PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧) * B = 1 := by
  have hL : X * (PowerSeries.mk fun j => coeff (j + 1) (log ℚ) : ℚ⟦X⟧) = log ℚ := by
    ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_mk]
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  rw [← mul_assoc, hL, hB, mul_one]

/-- `h / log(1 + h) = 1 + ⋯`. -/
theorem constantCoeff_eq_one_of_log_mul {B : ℚ⟦X⟧} (hB : log ℚ * B = X) :
    constantCoeff B = 1 := by
  have h := congrArg constantCoeff (mk_coeff_succ_log_mul hB)
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, map_one] at h
  simpa using h

/-- `h / log(1 + h) = 1 + h/2 + ⋯`. -/
theorem coeff_one_eq_half_of_log_mul {B : ℚ⟦X⟧} (hB : log ℚ * B = X) : coeff 1 B = 1 / 2 := by
  have h := congrArg (coeff 1) (mk_coeff_succ_log_mul hB)
  rw [coeff_one_mul, coeff_mk, coeff_mk, coeff_zero_eq_constantCoeff_apply B,
    constantCoeff_eq_one_of_log_mul hB, coeff_one, if_neg one_ne_zero] at h
  simp at h
  norm_num at h
  linarith

/-- If `log ℚ * B = X`, every power of `B` has constant term `1`. -/
theorem constantCoeff_pow_of_log_mul {B : ℚ⟦X⟧} (hB : log ℚ * B = X) (j : ℕ) :
    constantCoeff (B ^ j) = 1 := by
  rw [map_pow, constantCoeff_eq_one_of_log_mul hB, one_pow]

/-- If `log ℚ * B = X`, the coefficient of degree `1` of `B ^ j` is `j / 2`. -/
theorem coeff_one_pow_of_log_mul {B : ℚ⟦X⟧} (hB : log ℚ * B = X) (j : ℕ) :
    coeff 1 (B ^ j) = j / 2 := by
  rw [coeff_one_pow_of_constantCoeff_eq_one (constantCoeff_eq_one_of_log_mul hB),
    coeff_one_eq_half_of_log_mul hB]
  ring

/-! ### Regrouping -/

/-- Regrouping a double series.  Let `G m`, `B` and `y` be power series in `h`, `y` without
constant term and `y * B = c * h`.  Then the series `∑ₙ hⁿ Aₙ(y²)`, where `Aₙ(w) = ∑ₘ aₙₘ wᵐ`
and `aₙₘ` is the coefficient of `hⁿ` in `G m * B ^ (2 m)`, is `∑ₘ c ^ (2 m) h ^ (2 m) G m`:
the coefficients of `hᵏ` agree. -/
theorem sum_coeff_subst_sq_eq (G : ℕ → ℚ⟦X⟧) (B y : ℚ⟦X⟧) (c : ℚ) (hy : constantCoeff y = 0)
    (hyB : y * B = c • (X : ℚ⟦X⟧)) (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), coeff (k - n)
        (PowerSeries.subst (y ^ 2) (PowerSeries.mk fun m => coeff n (G m * B ^ (2 * m)))) =
      ∑ m ∈ Finset.range (k / 2 + 1), c ^ (2 * m) * coeff (k - 2 * m) (G m) := by
  have hy2 : constantCoeff (y ^ 2) = 0 := by rw [map_pow, hy]; norm_num
  have step1 : ∀ n ∈ Finset.range (k + 1), coeff (k - n)
      (PowerSeries.subst (y ^ 2) (PowerSeries.mk fun m => coeff n (G m * B ^ (2 * m)))) =
      ∑ m ∈ Finset.range (k + 1), coeff n (G m * B ^ (2 * m)) * coeff (k - n) (y ^ (2 * m)) := by
    intro n _
    rw [coeff_subst_eq_sum_range_rat hy2]
    have hsub : Finset.range (k - n + 1) ⊆ Finset.range (k + 1) := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [coeff_mk, ← pow_mul]
    · intro m _ hm
      simp only [Finset.mem_range, not_lt] at hm
      rw [coeff_pow_eq_zero_of_lt hy (by omega), mul_zero]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ m ∈ Finset.range (k + 1),
      ∑ n ∈ Finset.range (k + 1), coeff n (G m * B ^ (2 * m)) * coeff (k - n) (y ^ (2 * m)) =
        if 2 * m ≤ k then c ^ (2 * m) * coeff (k - 2 * m) (G m) else 0 := by
    intro m _
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (G m * B ^ (2 * m)) * coeff j (y ^ (2 * m))) k, ← coeff_mul,
      mul_assoc, ← mul_pow, mul_comm B y, hyB, smul_pow, mul_smul_comm, coeff_smul,
      coeff_mul_X_pow', smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step2, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The `z`-form of a series `∑ₘ Gₘ(h) (N h)^{2m}`. Write `S(z) = 2 log(√(1 + z²/4) + z/2)`, let
`B(h)` be the series `h / log(1 + h)`, and let `Aₙ(w) = ∑ₘ aₙₘ wᵐ`, where `aₙₘ` is the
coefficient of `hⁿ` in `Gₘ(h) B(h)^{2m}`. At `z = (1 + h)^{N/2} - (1 + h)^{-N/2}` the series
`∑ₙ hⁿ Aₙ(S(z)²)` is `∑ₘ Gₘ(h) (N h)^{2m}`: the coefficients of `hᵏ` agree. -/
theorem sum_coeff_subst_subst_zLog_sq {R B : ℚ⟦X⟧}
    (hR : R * R = 1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2) (hR0 : constantCoeff R = 1)
    (hB : log ℚ * B = X) (G : ℕ → ℚ⟦X⟧) (N k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), coeff (k - n)
        (PowerSeries.subst
          (PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) -
            PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)))
          (PowerSeries.subst ((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2)
            (PowerSeries.mk fun m => coeff n (G m * B ^ (2 * m))))) =
      ∑ m ∈ Finset.range (k / 2 + 1), (N : ℚ) ^ (2 * m) * coeff (k - 2 * m) (G m) := by
  set z : ℚ⟦X⟧ := PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) -
    PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)) with hz
  have hz0 : constantCoeff z = 0 := by
    rw [hz, map_sub, binomialSeries_constantCoeff, binomialSeries_constantCoeff, sub_self]
  have hsub := HasSubst.of_constantCoeff_zero' hz0
  have hS : HasSubst ((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_pow, constantCoeff_zLog hR0]; norm_num)
  have key : ∀ f : ℚ⟦X⟧,
      PowerSeries.subst z
          (PowerSeries.subst ((2 * logOf (R + (1 / 2 : ℚ) • (X : ℚ⟦X⟧))) ^ 2) f) =
        PowerSeries.subst (((N : ℚ⟦X⟧) * log ℚ) ^ 2) f := by
    intro f
    rw [subst_comp_subst_apply hS hsub, ← coe_substAlgHom hsub, map_pow, coe_substAlgHom,
      subst_zLog hR hR0]
  have hy : constantCoeff ((N : ℚ⟦X⟧) * log ℚ) = 0 := by rw [map_mul, constantCoeff_log, mul_zero]
  have hyB : (N : ℚ⟦X⟧) * log ℚ * B = (N : ℚ) • (X : ℚ⟦X⟧) := by
    rw [mul_assoc, hB, Algebra.smul_def, map_natCast]
  rw [← sum_coeff_subst_sq_eq G B ((N : ℚ⟦X⟧) * log ℚ) N hy hyB k]
  exact Finset.sum_congr rfl fun n _ => by rw [key]

end MelvinMorton
