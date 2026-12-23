import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# A power series as the product of its factors of each order

A power series with constant term `1` is the product of series that are `1` below the order `N`, one
for each `N`: the quotients of its truncations.
-/

open PowerSeries

namespace Published5.Scattering

variable {k : Type*} [CommRing k]

/-- The factor of order `N` of a power series with constant term `1`: its truncation after the order
`N`, divided by its truncation before this order. -/
noncomputable def orderFactor (f : PowerSeries k) (N : ℕ) : PowerSeries k :=
  trunc (N + 1) f * invOfUnit (trunc N f : PowerSeries k) 1

/-- The constant term of a truncation. -/
theorem constantCoeff_trunc {f : PowerSeries k} (hf : constantCoeff f = 1) {N : ℕ} (hN : 0 < N) :
    constantCoeff (trunc N f : PowerSeries k) = ((1 : kˣ) : k) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_trunc, if_pos hN,
    coeff_zero_eq_constantCoeff_apply, hf, Units.val_one]

/-- The factor of order `N` is `1` up to a multiple of `X ^ N`. -/
theorem orderFactor_eq {f : PowerSeries k} (hf : constantCoeff f = 1) {N : ℕ} (hN : 0 < N) :
    orderFactor f N =
      1 + X ^ N * (C (coeff N f) * invOfUnit (trunc N f : PowerSeries k) 1) := by
  have h := mul_invOfUnit (trunc N f : PowerSeries k) 1 (constantCoeff_trunc hf hN)
  have h1 : (trunc (N + 1) f : PowerSeries k) =
      (trunc N f : PowerSeries k) + X ^ N * C (coeff N f) := by
    rw [trunc_succ, Polynomial.coe_add, Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, mul_comm]
  rw [orderFactor, h1, add_mul, h, mul_assoc]

/-- The factor of order `N` is `1` if the series has no term of this order. -/
theorem orderFactor_eq_one {f : PowerSeries k} (hf : constantCoeff f = 1) {N : ℕ} (hN : 0 < N)
    (h : coeff N f = 0) : orderFactor f N = 1 := by
  rw [orderFactor_eq hf hN, h, map_zero, zero_mul, mul_zero, add_zero]

/-- The constant term of a factor. -/
theorem constantCoeff_orderFactor {f : PowerSeries k} (hf : constantCoeff f = 1) {N : ℕ}
    (hN : 0 < N) : constantCoeff (orderFactor f N) = 1 := by
  rw [orderFactor_eq hf hN]
  simp [hN.ne']

/-- The coefficients of a factor below its order vanish. -/
theorem coeff_orderFactor_of_lt {f : PowerSeries k} (hf : constantCoeff f = 1) {N i : ℕ}
    (hi : 0 < i) (hiN : i < N) : coeff i (orderFactor f N) = 0 := by
  rw [orderFactor_eq hf (hi.trans hiN), map_add, coeff_one, if_neg hi.ne', zero_add,
    coeff_X_pow_mul', if_neg hiN.not_ge]

/-- The factor of order `N` has the coefficient of the series at this order. -/
theorem coeff_orderFactor_self {f : PowerSeries k} (hf : constantCoeff f = 1) {N : ℕ} (hN : 0 < N) :
    coeff N (orderFactor f N) = coeff N f := by
  rw [orderFactor_eq hf hN, map_add, coeff_one, if_neg hN.ne', zero_add, coeff_X_pow_mul',
    if_pos le_rfl, Nat.sub_self, coeff_C_mul, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_invOfUnit]
  simp

/-- A factor is determined by the coefficients of the series up to its order. -/
theorem orderFactor_congr {f g : PowerSeries k} {N : ℕ} (h : ∀ j ≤ N, coeff j f = coeff j g) :
    orderFactor f N = orderFactor g N := by
  have key : ∀ M ≤ N + 1, trunc M f = trunc M g := fun M hM => by
    ext j
    rw [coeff_trunc, coeff_trunc]
    split_ifs with hj
    · exact h j (by omega)
    · rfl
  rw [orderFactor, orderFactor, key _ le_rfl, key _ N.le_succ]

/-- The product of the factors up to the order `N` is the truncation of the series. -/
theorem prod_orderFactor {f : PowerSeries k} (hf : constantCoeff f = 1) (N : ℕ) :
    ∏ i ∈ Finset.range N, orderFactor f (i + 1) = trunc (N + 1) f := by
  induction N with
  | zero => simp [trunc_one_left, hf]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, orderFactor, mul_left_comm,
      mul_invOfUnit _ 1 (constantCoeff_trunc hf N.succ_pos), mul_one]

end Published5.Scattering
