/-
The series of the Poincaré homology sphere in the Habiro ring.
-/
import Canon.Lemmas.HabiroRing.Basic

/-!
# The series of the Poincaré homology sphere in the Habiro ring

Formula (16.1) of Habiro's paper on the unified invariant gives, for the Poincaré homology
sphere, the element `∑ₙ qⁿ (1 - qⁿ⁺¹)(1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)` of the Habiro ring.
This file builds that element and computes its first values.

* `HabiroRingB.qPochhammer_dvd_prod_range`: a product of `k` consecutive factors `1 - qʲ` is
  divisible by `(q)_k`;
* `HabiroRingB.poincareSphereTerm n`: the `n`-th term of the series, a polynomial, with
  `one_sub_X_mul_poincareSphereTerm` (it is the quotient by `1 - q` that the formula shows) and
  `qPochhammer_dvd_poincareSphereTerm` (it is divisible by `(q)_n`, so the series converges);
* `HabiroRingB.poincareSphereSeries`: the sum of the series in the Habiro ring;
* its values at `1`, at `-1` and at the roots of unity of order `5`, and the coefficients of
  degree `0` and `1` of its expansion in powers of `q - 1`.
-/

namespace HabiroRingB

open Polynomial

/-- A product of `k` consecutive factors `(1 - q^(m+1)) (1 - q^(m+2)) ⋯ (1 - q^(m+k))` is
divisible by `(q)_k = (1 - q) ⋯ (1 - q^k)`. -/
theorem qPochhammer_dvd_prod_range (k : ℕ) : ∀ m : ℕ,
    qPochhammer k ∣ ∏ j ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + j + 1)) := by
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    induction m with
    | zero => simp [qPochhammer]
    | succ m ihm =>
      have key : ∏ j ∈ Finset.range (k + 1), (1 - (X : ℤ[X]) ^ (m + 1 + j + 1)) =
          ∏ j ∈ Finset.range (k + 1), (1 - (X : ℤ[X]) ^ (m + j + 1)) +
            X ^ (m + 1) * ((∏ j ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + 1 + j + 1))) *
              (1 - X ^ (k + 1))) := by
        have hshift : ∏ j ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + (j + 1) + 1)) =
            ∏ j ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + 1 + j + 1)) :=
          Finset.prod_congr rfl fun j _ => by rw [show m + (j + 1) + 1 = m + 1 + j + 1 by omega]
        rw [Finset.prod_range_succ, Finset.prod_range_succ', hshift]
        ring
      rw [key]
      refine dvd_add ihm (Dvd.dvd.mul_left ?_ _)
      rw [qPochhammer_succ]
      exact mul_dvd_mul_right (ih (m + 1)) _

/-- The `n`-th term `qⁿ (1 - qⁿ⁺¹)(1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)` of the series of the
Poincaré homology sphere, as a polynomial: the quotient of `1 - qⁿ⁺¹` by `1 - q` is written as
`1 + q + ⋯ + qⁿ`. -/
noncomputable def poincareSphereTerm (n : ℕ) : ℤ[X] :=
  X ^ n * (∑ i ∈ Finset.range (n + 1), X ^ i) *
    ∏ j ∈ Finset.range n, (1 - X ^ (n + 1 + j + 1))

/-- The polynomial `poincareSphereTerm n` is the quotient named by the formula:
`(1 - q) * poincareSphereTerm n = qⁿ (1 - qⁿ⁺¹)(1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹)`. -/
theorem one_sub_X_mul_poincareSphereTerm (n : ℕ) :
    (1 - X) * poincareSphereTerm n =
      X ^ n * ∏ j ∈ Finset.range (n + 1), (1 - (X : ℤ[X]) ^ (n + j + 1)) := by
  have hshift : ∏ j ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (n + (j + 1) + 1)) =
      ∏ j ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (n + 1 + j + 1)) :=
    Finset.prod_congr rfl fun j _ => by rw [show n + (j + 1) + 1 = n + 1 + j + 1 by omega]
  rw [Finset.prod_range_succ', hshift, poincareSphereTerm, add_zero]
  linear_combination (X ^ n * ∏ j ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (n + 1 + j + 1))) *
    mul_neg_geom_sum (X : ℤ[X]) (n + 1)

/-- The `n`-th term of the series is divisible by `(q)_n`. -/
theorem qPochhammer_dvd_poincareSphereTerm (n : ℕ) : qPochhammer n ∣ poincareSphereTerm n :=
  Dvd.dvd.mul_left (qPochhammer_dvd_prod_range n (n + 1)) _

/-- The element `∑ₙ qⁿ (1 - qⁿ⁺¹)(1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)` of the Habiro ring, the
series of the Poincaré homology sphere: its class modulo `(q)_n` is that of the sum of the
terms of index less than `n`, the later terms being divisible by `(q)_n`. -/
noncomputable def poincareSphereSeries : HabiroRingB :=
  ⟨fun n => Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, poincareSphereTerm k), fun m n h => by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← Finset.sum_range_add_sum_Ico _ h,
      add_sub_cancel_left]
    exact sum_mem fun k hk => Ideal.mem_span_singleton.mpr <|
      (qPochhammer_dvd_qPochhammer (Finset.mem_Ico.mp hk).1).trans
        (qPochhammer_dvd_poincareSphereTerm k)⟩

/-- The `n`-th component of the series is the class of the sum of its first `n` terms. -/
theorem proj_poincareSphereSeries (n : ℕ) :
    proj n poincareSphereSeries =
      Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, poincareSphereTerm k) :=
  rfl

section Eval

variable {A : Type*} [CommRing A] {ζ : A}

/-- The value of the `n`-th term at `ζ`. -/
theorem aeval_poincareSphereTerm (ζ : A) (n : ℕ) :
    aeval ζ (poincareSphereTerm n) =
      ζ ^ n * (∑ i ∈ Finset.range (n + 1), ζ ^ i) *
        ∏ j ∈ Finset.range n, (1 - ζ ^ (n + 1 + j + 1)) := by
  simp [poincareSphereTerm, map_sum, map_prod]

/-- The value of the series at `ζ` is the sum of the values of its first `N` terms, for any `N`
that is at least the order of `ζ`. -/
theorem eval_poincareSphereSeries (hζ : IsOfFinOrder ζ) {N : ℕ} (hN : orderOf ζ ≤ N) :
    eval ζ hζ poincareSphereSeries =
      ∑ k ∈ Finset.range N, aeval ζ (poincareSphereTerm k) := by
  rw [eval_eq_aeval hζ hN (proj_poincareSphereSeries N), map_sum]

/-- The series has the value `1` at `q = 1`. -/
theorem eval_one_poincareSphereSeries (h : IsOfFinOrder (1 : A)) :
    eval (1 : A) h poincareSphereSeries = 1 := by
  rw [eval_poincareSphereSeries h (N := 1) (by rw [orderOf_one])]
  simp [aeval_poincareSphereTerm]

/-- The series has the value `1` at `q = -1`: the term of index `1` vanishes there. -/
theorem eval_neg_one_poincareSphereSeries (h : IsOfFinOrder (-1 : A)) :
    eval (-1 : A) h poincareSphereSeries = 1 := by
  rw [eval_poincareSphereSeries h (N := 2) (orderOf_le_of_pow_eq_one two_pos (neg_one_sq))]
  simp [aeval_poincareSphereTerm, Finset.sum_range_succ]

/-- At a root of unity `ζ` of order `5` of a domain the series has the value
`1 + ζ (1 + ζ) (1 - ζ³)`, the sum of its first two terms: the later ones vanish at `ζ`. -/
theorem eval_poincareSphereSeries_of_orderOf_eq_five [IsDomain A] (hζ : IsOfFinOrder ζ)
    (h5 : orderOf ζ = 5) :
    eval ζ hζ poincareSphereSeries = 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) := by
  have hpow : ζ ^ 5 = 1 := by rw [← h5]; exact pow_orderOf_eq_one ζ
  have hne : ζ - 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, orderOf_one] at h5
    norm_num at h5
  have hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hne
    linear_combination hpow
  rw [eval_poincareSphereSeries hζ h5.le]
  simp only [aeval_poincareSphereTerm, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero]
  linear_combination
    (-(ζ ^ 2 * (1 + ζ + ζ ^ 2) * (1 - ζ ^ 4)) -
      ζ ^ 3 * (1 + ζ + ζ ^ 2 + ζ ^ 3) * (1 - ζ ^ 6) * (1 - ζ ^ 7)) * hpow +
    ζ ^ 4 * (1 - ζ ^ 6) * (1 - ζ ^ 7) * (1 - ζ ^ 8) * (1 - ζ ^ 9) * hΦ

end Eval

/-- The expansion of the series in powers of `q - 1` has the constant coefficient `1`. -/
theorem coeff_zero_taylor_poincareSphereSeries :
    PowerSeries.coeff 0 (taylor (1 : ℤ) IsOfFinOrder.one poincareSphereSeries) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylor,
    eval_one_poincareSphereSeries]

/-- The expansion of the series in powers of `q - 1` has the coefficient `-6` in degree `1`. -/
theorem coeff_one_taylor_poincareSphereSeries :
    PowerSeries.coeff 1 (taylor (1 : ℤ) IsOfFinOrder.one poincareSphereSeries) = -6 := by
  rw [coeff_taylor_eq IsOfFinOrder.one (n := 2) (by rw [orderOf_one]) (proj_poincareSphereSeries 2),
    taylor_coeff_one]
  simp [poincareSphereTerm, Finset.sum_range_succ, derivative_mul]

end HabiroRingB
