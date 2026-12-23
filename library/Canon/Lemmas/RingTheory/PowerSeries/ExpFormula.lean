import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The exponential formula for a derivation

Let `R` be an algebra, not necessarily commutative, over a field `k` of characteristic zero,
`d : R → R` a linear map with the Leibniz rule and `f` an element of `R`. The iterates of the
operator `d + f ·` are described by two identities of formal power series in one variable `t`
with coefficients in `R`:

* `PowerSeries.flow_add_mulLeft`: `exp (t (d + f)) a = exp (t (d + f)) 1 * exp (t d) a`;
* `PowerSeries.flow_add_mulLeft_one` (the exponential formula): if the iterated derivatives
  `(d ^ m) f` commute with each other, then
  `exp (t (d + f)) 1 = exp (∑ (d ^ m) f t ^ (m + 1) / (m + 1)!)`.

Here `PowerSeries.flow E a = ∑ (E ^ n) a t ^ n / n!` is the formal solution of the linear
differential equation `F' = E F` with `F(0) = a`, and both identities are proved by checking
that the two sides solve the same equation (`PowerSeries.eq_of_ncDerivative_eq_mapCoeff`). The
derivative in `t` is `PowerSeries.ncDerivative`, defined for coefficients in any algebra, and
the exponential of a series without constant term is `GradedCompletion.evalSeries` at the
formal exponential series.
-/

open Finset

namespace PowerSeries

section NcDerivative

variable (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- The formal derivative of a power series over an algebra that need not be commutative:
the coefficient of degree `n` of the derivative is `n + 1` times the coefficient of degree
`n + 1`. -/
noncomputable def ncDerivative : PowerSeries R →ₗ[k] PowerSeries R where
  toFun F := mk fun n => (n + 1) • coeff (n + 1) F
  map_add' F G := by
    ext n
    simp [smul_add]
  map_smul' c F := by
    ext n
    simp [smul_comm]

/-- The series whose coefficients are the values of a linear map at the coefficients of a
series. -/
noncomputable def mapCoeff (d : R →ₗ[k] R) : PowerSeries R →ₗ[k] PowerSeries R where
  toFun F := mk fun n => d (coeff n F)
  map_add' F G := by
    ext n
    simp
  map_smul' c F := by
    ext n
    simp

variable {k}

/-- The coefficients of the formal derivative. -/
theorem coeff_ncDerivative (F : PowerSeries R) (n : ℕ) :
    coeff n (ncDerivative k F) = (n + 1) • coeff (n + 1) F := by
  simp [ncDerivative]

/-- The coefficients of `mapCoeff k d F` are the values of `d` at the coefficients of `F`. -/
theorem coeff_mapCoeff (d : R →ₗ[k] R) (F : PowerSeries R) (n : ℕ) :
    coeff n (mapCoeff k d F) = d (coeff n F) := by
  simp [mapCoeff]

/-- The Leibniz rule for the formal derivative. -/
theorem ncDerivative_mul (F G : PowerSeries R) :
    ncDerivative k (F * G) = ncDerivative k F * G + F * ncDerivative k G := by
  ext n
  rw [coeff_ncDerivative, coeff_mul, map_add, coeff_mul, coeff_mul]
  have h1 : (n + 1) • ∑ p ∈ antidiagonal (n + 1), coeff p.1 F * coeff p.2 G =
      ∑ p ∈ antidiagonal (n + 1), p.1 • (coeff p.1 F * coeff p.2 G) +
        ∑ p ∈ antidiagonal (n + 1), p.2 • (coeff p.1 F * coeff p.2 G) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← add_smul, mem_antidiagonal.mp hp]
  rw [h1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [zero_smul, zero_add, coeff_ncDerivative, smul_mul_assoc, mul_smul_comm]

/-- A linear map with the Leibniz rule, applied to the coefficients, has the Leibniz rule. More
generally, for two linear maps `e`, `d` with `e (a * b) = e a * b + a * d b`. -/
theorem mapCoeff_mul {e d : R →ₗ[k] R} (h : ∀ a b, e (a * b) = e a * b + a * d b)
    (F G : PowerSeries R) :
    mapCoeff k e (F * G) = mapCoeff k e F * G + F * mapCoeff k d G := by
  ext n
  rw [coeff_mapCoeff, coeff_mul, map_add, coeff_mul, coeff_mul, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h, coeff_mapCoeff, coeff_mapCoeff]

/-- Two power series whose coefficients commute with each other commute. -/
theorem commute_of_coeff {F G : PowerSeries R} (h : ∀ i j, Commute (coeff i F) (coeff j G)) :
    Commute F G := by
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (h _ _).eq

/-- A power series is determined by its constant coefficient and a linear differential
equation `F' = E F`, where the linear map `E` is applied to the coefficients. -/
theorem eq_of_ncDerivative_eq_mapCoeff [CharZero k] (E : R →ₗ[k] R) {F G : PowerSeries R}
    (hF : ncDerivative k F = mapCoeff k E F) (hG : ncDerivative k G = mapCoeff k E G)
    (h0 : coeff 0 F = coeff 0 G) : F = G := by
  ext n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h1 := congrArg (coeff n) hF
    have h2 := congrArg (coeff n) hG
    rw [coeff_ncDerivative, coeff_mapCoeff] at h1 h2
    have h3 : (n + 1) • coeff (n + 1) F = (n + 1) • coeff (n + 1) G := by rw [h1, h2, ih]
    rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k] at h3
    exact smul_right_injective R (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h3

/-- `mapCoeff` is additive in the linear map. -/
theorem mapCoeff_add (d e : R →ₗ[k] R) (F : PowerSeries R) :
    mapCoeff k (d + e) F = mapCoeff k d F + mapCoeff k e F := by
  ext n
  simp [coeff_mapCoeff]

/-- Applying the left multiplication by `f` to the coefficients is the multiplication by the
constant series `f`. -/
theorem mapCoeff_mulLeft (f : R) (F : PowerSeries R) :
    mapCoeff k (LinearMap.mulLeft k f) F = C f * F := by
  ext n
  simp [coeff_mapCoeff]

/-- The derivative of a power `H ^ (q + 1)`, for a linear map with the Leibniz rule and a
series `H` that commutes with its derivative. -/
theorem leibniz_pow_succ {S : Type*} [Ring S] [Algebra k S] (δ : S →ₗ[k] S)
    (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) {H : S} (hH : Commute (δ H) H) (q : ℕ) :
    δ (H ^ (q + 1)) = (q + 1) • (δ H * H ^ q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, hδ, ih, (hH.pow_right (q + 1)).eq.symm, smul_mul_assoc, mul_assoc,
      ← pow_succ, add_smul (q + 1) 1, one_smul]

end NcDerivative

section Flow

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- The exponential generating series `∑ (E ^ n) a / n! X ^ n` of the iterates of a linear map
`E` at `a`: the formal solution of `F' = E F` with constant coefficient `a`. -/
noncomputable def flow (E : R →ₗ[k] R) (a : R) : PowerSeries R :=
  mk fun n => (n.factorial : k)⁻¹ • (E ^ n) a

/-- The coefficients of `flow E a`. -/
theorem coeff_flow (E : R →ₗ[k] R) (a : R) (n : ℕ) :
    coeff n (flow E a) = (n.factorial : k)⁻¹ • (E ^ n) a :=
  coeff_mk _ _

/-- `(n + 1) / (n + 1)! = 1 / n!`, as scalars acting on a module. -/
theorem inv_factorial_succ_smul [CharZero k] (n : ℕ) (a : R) :
    (n + 1) • (((n + 1).factorial : k)⁻¹ • a) = (n.factorial : k)⁻¹ • a := by
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  have h1 : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- The series `flow E a` solves the differential equation `F' = E F`. -/
theorem ncDerivative_flow [CharZero k] (E : R →ₗ[k] R) (a : R) :
    ncDerivative k (flow E a) = mapCoeff k E (flow E a) := by
  ext n
  rw [coeff_ncDerivative, coeff_mapCoeff, coeff_flow, coeff_flow, map_smul, pow_succ',
    Module.End.mul_apply, inv_factorial_succ_smul]

/-- The Leibniz rule for the iterates of `d + f ·`, for a linear map `d` with the Leibniz rule:
`exp (t (d + f)) a = exp (t (d + f)) 1 * exp (t d) a` as formal series in `t`. -/
theorem flow_add_mulLeft [CharZero k] (d : R →ₗ[k] R)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (f a : R) :
    flow (d + LinearMap.mulLeft k f) a = flow (d + LinearMap.mulLeft k f) 1 * flow d a := by
  have h : ∀ a b : R, (d + LinearMap.mulLeft k f) (a * b) =
      (d + LinearMap.mulLeft k f) a * b + a * d b := by
    intro a b
    simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, hd]
    rw [add_mul, mul_assoc]
    abel
  refine eq_of_ncDerivative_eq_mapCoeff (d + LinearMap.mulLeft k f) (ncDerivative_flow _ _) ?_ ?_
  · rw [ncDerivative_mul, ncDerivative_flow, ncDerivative_flow, mapCoeff_mul h]
  · simp [coeff_flow, coeff_mul]

/-- The series `∑ (d ^ m) f / (m + 1)! X ^ (m + 1)`, the formal integral of `flow d f`. -/
noncomputable def flowIntegral (d : R →ₗ[k] R) (f : R) : PowerSeries R :=
  mk fun n => Nat.casesOn n 0 fun m => ((m + 1).factorial : k)⁻¹ • (d ^ m) f

/-- The series `flowIntegral d f` has no constant term. -/
theorem coeff_zero_flowIntegral (d : R →ₗ[k] R) (f : R) : coeff 0 (flowIntegral d f) = 0 :=
  coeff_mk _ _

/-- The coefficient of degree `m + 1` of `flowIntegral d f`. -/
theorem coeff_succ_flowIntegral (d : R →ₗ[k] R) (f : R) (m : ℕ) :
    coeff (m + 1) (flowIntegral d f) = ((m + 1).factorial : k)⁻¹ • (d ^ m) f :=
  coeff_mk _ _

/-- The derivative of `flowIntegral d f` is `flow d f`. -/
theorem ncDerivative_flowIntegral [CharZero k] (d : R →ₗ[k] R) (f : R) :
    ncDerivative k (flowIntegral d f) = flow d f := by
  ext n
  rw [coeff_ncDerivative, coeff_succ_flowIntegral, coeff_flow, inv_factorial_succ_smul]

/-- Applying `d` to the coefficients of `flowIntegral d f` gives `flow d f` without its constant
term `f`. -/
theorem mapCoeff_flowIntegral (d : R →ₗ[k] R) (f : R) :
    mapCoeff k d (flowIntegral d f) + C f = flow d f := by
  ext n
  cases n with
  | zero =>
    rw [map_add, coeff_mapCoeff, coeff_zero_flowIntegral, map_zero, zero_add, coeff_flow]
    simp
  | succ m =>
    rw [map_add, coeff_mapCoeff, coeff_succ_flowIntegral, coeff_flow, map_smul, pow_succ',
      Module.End.mul_apply, coeff_C, if_neg (Nat.succ_ne_zero m), add_zero]

end Flow

section ExpFormula

open GradedCompletion (evalSeries coeff_evalSeries coeff_evalSeries_of_le)

variable {k : Type*} [Field k] [CharZero k] {R : Type*} [Ring R] [Algebra k R]

/-- The coefficients of the formal exponential series, read in the field `k`. -/
theorem algebraMap_coeff_exp (q : ℕ) :
    algebraMap ℚ k (coeff q (exp ℚ)) = (q.factorial : k)⁻¹ := by
  rw [coeff_exp]
  simp

/-- The derivative of a partial sum of the exponential series of `H`, for a linear map with the
Leibniz rule and an element `H` that commutes with its derivative. -/
theorem leibniz_sum_range_exp {S : Type*} [Ring S] [Algebra k S] (δ : S →ₗ[k] S)
    (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) {H : S} (hH : Commute (δ H) H) (N : ℕ) :
    δ (∑ q ∈ range (N + 2), (q.factorial : k)⁻¹ • H ^ q) =
      δ H * ∑ q ∈ range (N + 1), (q.factorial : k)⁻¹ • H ^ q := by
  have h1 : δ 1 = 0 := by
    have h := hδ 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  rw [Finset.sum_range_succ', map_add, map_sum, Finset.mul_sum]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, h1, add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, leibniz_pow_succ δ hδ hH, mul_smul_comm, smul_comm, inv_factorial_succ_smul]

/-- The derivative of the exponential of a power series `H` without constant term is
`H' * exp H`, for every linear map `δ` with the Leibniz rule such that `H` commutes with `δ H`
and the coefficient of degree `n` of `δ F` depends only on the coefficients of degree at most
`n + 1` of `F`. -/
theorem leibniz_evalSeries_exp (δ : PowerSeries R →ₗ[k] PowerSeries R)
    (hδ : ∀ F G, δ (F * G) = δ F * G + F * δ G)
    (hloc : ∀ (n : ℕ) (F G : PowerSeries R), (∀ m ≤ n + 1, coeff m F = coeff m G) →
      coeff n (δ F) = coeff n (δ G))
    {H : PowerSeries R} (h0 : constantCoeff H = 0) (hH : Commute (δ H) H) :
    δ (evalSeries k H (exp ℚ)) = δ H * evalSeries k H (exp ℚ) := by
  ext n
  have e1 : coeff n (δ (evalSeries k H (exp ℚ))) =
      coeff n (δ (∑ q ∈ range (n + 2), (q.factorial : k)⁻¹ • H ^ q)) := by
    apply hloc
    intro m hm
    rw [coeff_evalSeries_of_le h0 (exp ℚ) hm]
    simp only [algebraMap_coeff_exp]
  rw [e1, leibniz_sum_range_exp δ hδ hH, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  rw [coeff_evalSeries_of_le h0 (exp ℚ) (show p.2 ≤ n by omega)]
  simp only [algebraMap_coeff_exp]

/-- **The exponential formula.** Let `d` be a linear map with the Leibniz rule on an algebra
over a field of characteristic zero and `f` an element whose iterated derivatives
`(d ^ m) f` commute with each other. Then `exp (t (d + f)) 1 = exp (∑ (d ^ m) f t ^ (m + 1) /
(m + 1)!)` as formal series in `t`. -/
theorem flow_add_mulLeft_one (d : R →ₗ[k] R) (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (f : R) (hf : ∀ i j, Commute ((d ^ i) f) ((d ^ j) f)) :
    flow (d + LinearMap.mulLeft k f) 1 = evalSeries k (flowIntegral d f) (exp ℚ) := by
  have h0 : constantCoeff (flowIntegral d f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_flowIntegral]
  have hc1 : Commute (flow d f) (flowIntegral d f) := by
    refine commute_of_coeff fun i j => ?_
    rw [coeff_flow]
    cases j with
    | zero => rw [coeff_zero_flowIntegral]; exact Commute.zero_right _
    | succ m =>
      rw [coeff_succ_flowIntegral]
      exact ((hf i m).smul_left _).smul_right _
  have hc2 : Commute (mapCoeff k d (flowIntegral d f)) (flowIntegral d f) := by
    refine commute_of_coeff fun i j => ?_
    rw [coeff_mapCoeff]
    cases i with
    | zero => rw [coeff_zero_flowIntegral, map_zero]; exact Commute.zero_left _
    | succ l =>
      rw [coeff_succ_flowIntegral, map_smul, ← Module.End.mul_apply, ← pow_succ']
      cases j with
      | zero => rw [coeff_zero_flowIntegral]; exact Commute.zero_right _
      | succ m =>
        rw [coeff_succ_flowIntegral]
        exact ((hf (l + 1) m).smul_left _).smul_right _
  refine eq_of_ncDerivative_eq_mapCoeff (d + LinearMap.mulLeft k f) (ncDerivative_flow _ _) ?_ ?_
  · rw [leibniz_evalSeries_exp (ncDerivative k) ncDerivative_mul ?_ h0
        (by rw [ncDerivative_flowIntegral]; exact hc1), ncDerivative_flowIntegral,
      mapCoeff_add, mapCoeff_mulLeft,
      leibniz_evalSeries_exp (mapCoeff k d) (mapCoeff_mul hd) ?_ h0 hc2, ← add_mul,
      mapCoeff_flowIntegral]
    · intro n F G h
      rw [coeff_mapCoeff, coeff_mapCoeff, h n (Nat.le_succ n)]
    · intro n F G h
      rw [coeff_ncDerivative, coeff_ncDerivative, h (n + 1) le_rfl]
  · rw [coeff_flow, coeff_evalSeries]
    simp

end ExpFormula

end PowerSeries
