/-
The generating series of the values at q^(ν+ρ) against a vertex operator.
-/
import Canon.Lemmas.Homfly.TorusKnot.VarsigmaBasic
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Canon.Lemmas.TopologicalVertex.Continuation.PowerOneSub
import Canon.Lemmas.TopologicalVertex.Expansion
import Canon.Lemmas.TopologicalVertex.Interlacing

/-!
# The field of the point `q^(ν+ρ)`

With `q = e^u` the power sum `p_k(q^(ν+ρ))` is `P(k u)` for
`P(u) = 1 / ς(u) + ς(u) ∑ e^(c u)` over the contents `c` of `ν`, so `ς(k b) p_k` is a power series
`S(k u)` with `S = b + O(u²)`.  Hence the series `exp (∑ ς(k b) p_k y^k / k)` is
`(1 - y)^(-b)` times polynomials in `g = y / (1 - y)`, order by order in `u`.  For the transposed
diagram `S` changes to `S(-u)` and these polynomials are composed with `g ↦ -1 - g`, which is the
inversion `y ↦ 1 / y`.

## Main results

* `TopologicalVertex.Continuation.varsigma_mul_pointSum`: `ς(k b) p_k` as a rescaled series.
* `TopologicalVertex.Continuation.coeff_completeOfPowerSum_pointSeries`: the expansion.
* `TopologicalVertex.Continuation.fieldPoly_transpose`: the symmetry.
-/

noncomputable section

open Finset SymmetricFunction Homfly.TorusKnot PowerSeries

namespace TopologicalVertex.Continuation

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The series `ς(b) / u`. -/
def sinhSeries (b : R) : PowerSeries R :=
  mk fun n => (varsigma b).coeff ((n + 1 : ℕ) : ℤ)

/-- The series `e^(a u / 2) - e^(-a u / 2)` as a power series. -/
def varsigmaSeries (a : R) : PowerSeries R :=
  rescale ((2⁻¹ : ℚ) • a) (exp R) - rescale (-((2⁻¹ : ℚ) • a)) (exp R)

/-- `ς` is this power series. -/
theorem ofPowerSeries_varsigmaSeries (a : R) :
    HahnSeries.ofPowerSeries ℤ R (varsigmaSeries a) = varsigma a := by
  rw [varsigmaSeries, map_sub]; rfl

/-- `ς` is `u` times `sinhSeries`. -/
theorem X_mul_sinhSeries (a : R) : X * sinhSeries a = varsigmaSeries a := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, varsigmaSeries, map_sub]
    simp [coeff_rescale]
  · rw [coeff_succ_X_mul, sinhSeries, coeff_mk, ← ofPowerSeries_varsigmaSeries]
    exact HahnSeries.ofPowerSeries_apply_coeff _ _

/-- The constant term of `sinhSeries`. -/
@[simp]
theorem constantCoeff_sinhSeries (a : R) : constantCoeff (sinhSeries a) = a := by
  rw [← coeff_zero_eq_constantCoeff_apply, sinhSeries, coeff_mk]
  exact coeff_varsigma_one a

/-- Rescaling the argument of `ς`. -/
theorem rescale_varsigmaSeries (a b : R) :
    rescale a (varsigmaSeries b) = varsigmaSeries (a * b) := by
  have h : ∀ c : R, rescale a (rescale c (exp R)) = rescale (a * c) (exp R) := fun c => by
    rw [← RingHom.comp_apply, ← rescale_mul, mul_comm]
  rw [varsigmaSeries, varsigmaSeries, map_sub, h, h, mul_neg, mul_smul_comm]

/-- `sinhSeries` is even. -/
theorem rescale_neg_one_sinhSeries (a : R) : rescale (-1 : R) (sinhSeries a) = sinhSeries a := by
  have h := rescale_varsigmaSeries (-1 : R) a
  rw [← X_mul_sinhSeries, map_mul, rescale_X, neg_one_mul,
    show varsigmaSeries (-a) = -varsigmaSeries a by
      rw [varsigmaSeries, varsigmaSeries, smul_neg, neg_neg, neg_sub],
    ← X_mul_sinhSeries] at h
  ext n
  have := congrArg (coeff (n + 1)) h
  simpa using this

/-- The sum of `e^(c u)` over the contents of a diagram. -/
def contentSeries (ν : YoungDiagram) : PowerSeries R :=
  ∑ x ∈ ν.cells, rescale (((x.2 : ℤ) - x.1 : ℤ) : R) (exp R)

/-- The series `S` with `ς(k b) p_k(q^(ν+ρ)) = S(k u)`. -/
def pointSeries (ν : YoungDiagram) (b : R) : PowerSeries R :=
  sinhSeries b * invOfUnit (sinhSeries 1) 1 +
    X ^ 2 * (sinhSeries b * sinhSeries 1 * contentSeries ν)

/-- The constant term of `S`. -/
theorem coeff_zero_pointSeries (ν : YoungDiagram) (b : R) : coeff 0 (pointSeries ν b) = b := by
  simp [pointSeries]

/-- `S` has no linear term. -/
theorem coeff_one_pointSeries (ν : YoungDiagram) (b : R) : coeff 1 (pointSeries ν b) = 0 := by
  have key : ∀ a : R, coeff 1 (sinhSeries a) = 0 := fun a => by
    have h := congrArg (coeff 1) (rescale_neg_one_sinhSeries a)
    rw [coeff_rescale, pow_one, neg_one_mul] at h
    refine eq_zero_of_natCast_mul (n := 2) two_ne_zero ?_
    rw [Nat.cast_ofNat, two_mul]
    linear_combination -h
  have hinv : coeff 1 (invOfUnit (sinhSeries (1 : R)) 1) = 0 := by
    have h := congrArg (coeff 1) (mul_invOfUnit (sinhSeries (1 : R)) 1 (by simp))
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
      coeff i (sinhSeries (1 : R)) * coeff j (invOfUnit (sinhSeries 1) 1)] at h
    simpa [sum_range_succ, key] using h
  rw [pointSeries, map_add, coeff_X_pow_mul' , if_neg (by omega), add_zero, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
      coeff i (sinhSeries b) * coeff j (invOfUnit (sinhSeries 1) 1)]
  simp [sum_range_succ, key, hinv]

/-- The symmetry of `S` under transposition. -/
theorem pointSeries_transpose (ν : YoungDiagram) (b : R) :
    pointSeries ν.transpose b = rescale (-1 : R) (pointSeries ν b) := by
  have hinv : rescale (-1 : R) (invOfUnit (sinhSeries 1) 1) = invOfUnit (sinhSeries 1) 1 := by
    have h1 := congrArg (rescale (-1 : R)) (mul_invOfUnit (sinhSeries (1 : R)) 1 (by simp))
    rw [map_mul, map_one, rescale_neg_one_sinhSeries] at h1
    have h2 := mul_invOfUnit (sinhSeries (1 : R)) 1 (by simp)
    linear_combination (invOfUnit (sinhSeries (1 : R)) 1) * h1 -
      (rescale (-1 : R) (invOfUnit (sinhSeries 1) 1)) * h2
  have hc : rescale (-1 : R) (contentSeries ν) = contentSeries ν.transpose := by
    rw [contentSeries, contentSeries, map_sum,
      show ν.transpose.cells = ν.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding from rfl, sum_map]
    refine sum_congr rfl fun x _ => ?_
    rw [← RingHom.comp_apply, ← rescale_mul]
    simp
  rw [pointSeries, pointSeries, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, rescale_X,
    rescale_neg_one_sinhSeries, rescale_neg_one_sinhSeries, hinv, hc, map_neg, map_one,
    neg_one_mul, neg_sq]

/-- A homomorphism carries `S` to `S`. -/
theorem map_pointSeries {T : Type*} [CommRing T] [Algebra ℚ T] (φ : R →+* T) (ν : YoungDiagram)
    (b : R) : PowerSeries.map φ (pointSeries ν b) = pointSeries ν (φ b) := by
  have hr : ∀ c : R, PowerSeries.map φ (rescale c (exp R)) = rescale (φ c) (exp T) := fun c => by
    ext n
    simp [coeff_rescale, coeff_exp, map_mul, map_pow, RingHom.map_rat_algebraMap]
  have hs : ∀ c : R, PowerSeries.map φ (sinhSeries c) = sinhSeries (φ c) := fun c => by
    ext n
    have h1 : PowerSeries.map φ (varsigmaSeries c) = varsigmaSeries (φ c) := by
      rw [varsigmaSeries, map_sub, hr, hr, varsigmaSeries, map_neg]
      simp [Algebra.smul_def, RingHom.map_rat_algebraMap]
    have := congrArg (coeff (n + 1)) h1
    rw [← X_mul_sinhSeries, ← X_mul_sinhSeries, map_mul, map_X] at this
    simpa using this
  have hi : PowerSeries.map φ (invOfUnit (sinhSeries 1) 1) = invOfUnit (sinhSeries 1) 1 := by
    have h1 := congrArg (PowerSeries.map φ) (mul_invOfUnit (sinhSeries (1 : R)) 1 (by simp))
    rw [map_mul, map_one, hs, map_one] at h1
    have h2 := mul_invOfUnit (sinhSeries (1 : T)) 1 (by simp)
    linear_combination (invOfUnit (sinhSeries (1 : T)) 1) * h1 -
      (PowerSeries.map φ (invOfUnit (sinhSeries 1) 1)) * h2
  simp [pointSeries, map_add, map_mul, map_pow, hs, hi, contentSeries, map_sum, hr]

/-- The polynomials in `g = y / (1 - y)` of the series `∑ k^(e-1) y^k`. -/
def tailPoly : ℕ → Polynomial R
  | 0 => 0
  | 1 => Polynomial.X
  | e + 2 => (Polynomial.X + Polynomial.X ^ 2) * Polynomial.derivative (tailPoly (e + 1))

omit [Algebra ℚ R] in
/-- The symmetry of these polynomials under `g ↦ -1 - g`. -/
theorem tailPoly_comp (e : ℕ) (he : 2 ≤ e) :
    (tailPoly e : Polynomial R).comp (-1 - Polynomial.X) = (-1) ^ e * tailPoly e := by
  induction e, he using Nat.le_induction with
  | base =>
    simp [tailPoly]
    ring
  | succ e he ih =>
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
    have h := congrArg Polynomial.derivative ih
    rw [Polynomial.derivative_comp, Polynomial.derivative_mul] at h
    simp only [map_sub, map_neg, Polynomial.derivative_one, neg_zero, Polynomial.derivative_X,
      zero_sub, Polynomial.derivative_pow, mul_zero, zero_mul, zero_add] at h
    rw [show d + 2 + 1 = (d + 1) + 2 from rfl, tailPoly, Polynomial.mul_comp, pow_succ (-1 : Polynomial R)]
    simp only [Polynomial.add_comp, Polynomial.X_pow_comp, Polynomial.X_comp]
    linear_combination (-Polynomial.X - Polynomial.X ^ 2 : Polynomial R) * h

/-- The derivation `(g + g²) d/dg`, which is `y d/dy`. -/
def geomDerivation : Derivation ℚ (Polynomial R) (Polynomial R) :=
  ((Polynomial.X + Polynomial.X ^ 2 : Polynomial R) • Polynomial.derivative').restrictScalars ℚ

/-- The value of the derivation. -/
theorem geomDerivation_apply (p : Polynomial R) :
    geomDerivation p = (Polynomial.X + Polynomial.X ^ 2) * Polynomial.derivative p :=
  rfl

/-- The summands of the logarithm of the field. -/
def fieldLog (ν : YoungDiagram) (b : R) (e : ℕ) : Polynomial R :=
  if 2 ≤ e then Polynomial.C ((e : R) * coeff e (pointSeries ν b)) * tailPoly e else 0

/-- The polynomial in `g` of the order `u^n` of the field, without the factor `(1 - y)^(-b)`. -/
def fieldPoly (ν : YoungDiagram) (b : R) : ℕ → Polynomial R :=
  completeOfPowerSum (fieldLog ν b)

/-- Transposition composes with `g ↦ -1 - g`. -/
theorem fieldPoly_transpose (ν : YoungDiagram) (b : R) (n : ℕ) :
    fieldPoly ν.transpose b n = (fieldPoly ν b n).comp (-1 - Polynomial.X) := by
  rw [← Polynomial.coe_compRingHom_apply, fieldPoly, fieldPoly, ringHom_completeOfPowerSum]
  refine completeOfPowerSum_congr (fun e _ => ?_) _
  rw [Polynomial.coe_compRingHom_apply, fieldLog, fieldLog]
  split_ifs with he
  · rw [Polynomial.mul_comp, Polynomial.C_comp, tailPoly_comp e he, pointSeries_transpose,
      coeff_rescale, mul_left_comm (e : R), map_mul, map_pow, map_neg, map_one]
    ring
  · simp

/-- A homomorphism carries the polynomials to the polynomials. -/
theorem map_fieldPoly {T : Type*} [CommRing T] [Algebra ℚ T] (φ : R →+* T) (ν : YoungDiagram)
    (b : R) (n : ℕ) : (fieldPoly ν b n).map φ = fieldPoly ν (φ b) n := by
  have ht : ∀ e, (tailPoly e : Polynomial R).map φ = tailPoly e := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      rcases e with _ | _ | e
      · simp [tailPoly]
      · simp [tailPoly]
      · simp [tailPoly, ← Polynomial.derivative_map, ih (e + 1) (by omega)]
  rw [← Polynomial.coe_mapRingHom, fieldPoly, fieldPoly, ringHom_completeOfPowerSum]
  refine completeOfPowerSum_congr (fun e _ => ?_) _
  rw [Polynomial.coe_mapRingHom, fieldLog, fieldLog]
  split_ifs
  · rw [Polynomial.map_mul, Polynomial.map_C, ht, map_mul, map_natCast, ← map_pointSeries φ,
      coeff_map]
  · simp

/-- `y d/dy` of a polynomial in `y / (1 - y)`. -/
theorem X_mul_derivative_aeval_geomTail (p : Polynomial R) :
    X * d⁄dX R (Polynomial.aeval (geomTail : PowerSeries R) p) =
      Polynomial.aeval (geomTail : PowerSeries R) (geomDerivation p) := by
  have hu : powOneSub (-1 : R) * (1 - X) = 1 := by
    rw [← powOneSub_one, ← powOneSub_add, neg_add_cancel, powOneSub_zero]
  have hd := congrArg (d⁄dX R) (one_sub_X_mul_geomTail (R := R))
  rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_X, smul_eq_mul,
    smul_eq_mul] at hd
  have hg : X * d⁄dX R (geomTail : PowerSeries R) = geomTail + geomTail ^ 2 := by
    have hm := one_sub_X_mul_geomTail (R := R)
    linear_combination (powOneSub (-1 : R) * X) * hd +
      (geomTail + geomTail ^ 2 - X * d⁄dX R (geomTail : PowerSeries R)) * hu -
      powOneSub (-1 : R) * (1 + geomTail) * hm
  rw [Derivation.map_aeval, smul_eq_mul, geomDerivation_apply, map_mul, mul_left_comm, hg, map_add,
    map_pow, Polynomial.aeval_X, mul_comm]

/-- The coefficients of `∑ k^(e-1) y^k`. -/
theorem coeff_aeval_tailPoly (e k : ℕ) (he : 1 ≤ e) :
    coeff k (Polynomial.aeval (geomTail : PowerSeries R) (tailPoly e : Polynomial R)) =
      if k = 0 then 0 else (k : R) ^ (e - 1) := by
  induction e, he using Nat.le_induction generalizing k with
  | base => simp [tailPoly, geomTail]
  | succ e he ih =>
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    rw [tailPoly, ← geomDerivation_apply, ← X_mul_derivative_aeval_geomTail]
    rcases k with _ | k
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, ih, if_neg k.succ_ne_zero, if_neg k.succ_ne_zero,
        Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ, Nat.cast_succ]

/-- The weight of `u^e` in `y d/dy` of the logarithm of the field. -/
def fieldWeight (ν : YoungDiagram) (b : R) (e : ℕ) : PowerSeries R :=
  mk fun k => if k = 0 then 0 else coeff e (pointSeries ν b) * (k : R) ^ e

/-- The order `u^n` of the field. -/
def fieldOrder (ν : YoungDiagram) (b : R) (n : ℕ) : PowerSeries R :=
  Polynomial.aeval (geomTail : PowerSeries R) (fieldPoly ν b n) * powOneSub (-b)

/-- The differential equation of the field, order by order. -/
theorem X_mul_derivative_fieldOrder (ν : YoungDiagram) (b : R) (n : ℕ) :
    X * d⁄dX R (fieldOrder ν b n) =
      ∑ x ∈ antidiagonal n, fieldWeight ν b x.1 * fieldOrder ν b x.2 := by
  have hw : ∀ e, 1 ≤ e → fieldWeight ν b e =
      Polynomial.aeval (geomTail : PowerSeries R)
        ((e : ℚ)⁻¹ • geomDerivation (fieldLog ν b e)) := fun e he => by
    rw [fieldLog]
    rcases Nat.lt_or_ge e 2 with h2 | h2
    · obtain rfl : e = 1 := by omega
      ext k
      simp [fieldWeight, coeff_one_pointSeries]
    · obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
      rw [if_pos h2, geomDerivation_apply, Polynomial.derivative_C_mul, mul_left_comm,
        show (Polynomial.X + Polynomial.X ^ 2) * Polynomial.derivative (tailPoly (d + 2)) =
          (tailPoly (d + 3) : Polynomial R) from rfl,
        Algebra.smul_def (((d + 2 : ℕ) : ℚ)⁻¹), IsScalarTower.algebraMap_apply ℚ R (Polynomial R),
        Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc,
        ← map_natCast (algebraMap ℚ R) (d + 2), ← map_mul (algebraMap ℚ R),
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), map_one, one_mul, map_mul,
        Polynomial.aeval_C]
      ext k
      rw [show algebraMap R (PowerSeries R) = C from rfl, coeff_C_mul,
        coeff_aeval_tailPoly (R := R) (d + 3) k (by omega), fieldWeight, coeff_mk,
        show d + 3 - 1 = d + 2 by omega, mul_ite, mul_zero]
  have hp : X * d⁄dX R (powOneSub (-b) : PowerSeries R) =
      fieldWeight ν b 0 * powOneSub (-b) := by
    have hw0 : fieldWeight ν b 0 = C b * geomTail := by
      ext k
      simp [fieldWeight, geomTail, coeff_zero_pointSeries, mul_ite]
    rw [hw0, derivative_powOneSub, neg_neg,
      show powOneSub (-b) = powOneSub 1 * powOneSub (-b - 1) by rw [← powOneSub_add, add_sub_cancel],
      powOneSub_one, mul_assoc (C b), ← mul_assoc geomTail, mul_comm geomTail,
      one_sub_X_mul_geomTail, mul_left_comm]
  rw [fieldOrder, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, hp,
    ← mul_assoc X, mul_comm X (powOneSub _), mul_assoc, X_mul_derivative_aeval_geomTail,
    fieldPoly, derivation_completeOfPowerSum, map_sum, mul_sum]
  rcases n with _ | n
  · simp [fieldOrder, fieldPoly, completeOfPowerSum, fieldLog, geomDerivation_apply]
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp only [map_mul, Nat.cast_zero, inv_zero, zero_smul, map_zero, zero_mul, mul_zero, zero_add,
    fieldOrder, fieldPoly]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun x _ => ?_)
  rw [hw (x.1 + 1) (by omega)]
  ring

/-- **The expansion of the field**: in `exp (∑ S(k u) y^k / k)` the coefficient of `u^n y^j` is
that of `y^j` in `(1 - y)^(-b)` times the polynomial of order `n`. -/
theorem coeff_completeOfPowerSum_pointSeries (ν : YoungDiagram) (b : R) (n j : ℕ) :
    coeff n (completeOfPowerSum (fun k => rescale (k : R) (pointSeries ν b)) j) =
      coeff j (fieldOrder ν b n) := by
  set G : PowerSeries (PowerSeries R) := mk fun j => mk fun n => coeff j (fieldOrder ν b n) with hG
  have h0 : constantCoeff G = 1 := by
    ext m
    rw [← coeff_zero_eq_constantCoeff_apply, hG, coeff_mk, coeff_mk, coeff_one, fieldOrder,
      coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_powOneSub, mul_one]
    have hev : constantCoeff (Polynomial.aeval (geomTail : PowerSeries R) (fieldPoly ν b m)) =
        Polynomial.evalRingHom 0 (fieldPoly ν b m) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.coe_evalRingHom]
      simp [geomTail, Polynomial.eval]
    rw [hev, fieldPoly, ringHom_completeOfPowerSum, completeOfPowerSum_congr (p' := fun _ => 0)
      fun e he => ?_, completeOfPowerSum_zero_fun]
    rw [fieldLog]
    split_ifs with h2
    · obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
      simp [tailPoly]
    · simp
  have hD : d⁄dX (PowerSeries R) G =
      powerSumSeries (fun k => rescale (k : R) (pointSeries ν b)) * G := by
    ext i m
    have h := congrArg (coeff (i + 1)) (X_mul_derivative_fieldOrder ν b m)
    rw [coeff_succ_X_mul, coeff_derivative, map_sum] at h
    rw [coeff_derivative, show ((i : PowerSeries R) + 1) = C ((i : R) + 1) by simp, coeff_mul_C,
      hG, coeff_mk, coeff_mk, h, coeff_mul, map_sum]
    simp only [coeff_mul, powerSumSeries, coeff_mk, coeff_rescale]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) sum_comm
    rw [Finset.Nat.sum_antidiagonal_succ, fieldWeight, coeff_mk, if_pos rfl, zero_mul, zero_add]
    refine sum_congr rfl fun z _ => ?_
    rw [coeff_mk, if_neg (by omega)]
    ring
  have := congrArg (fun P => coeff n (coeff j P)) (eq_completeSeries h0 hD)
  simpa [hG, completeSeries] using this.symm

section Values

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The power sum at `q^(ν+ρ)` with `q = e^(a u)`. -/
def pointSum (ν : YoungDiagram) (a : K) : LaurentSeries K :=
  (varsigma a)⁻¹ + varsigma a * ∑ x ∈ ν.cells, expPow ((((x.2 : ℤ) - x.1 : ℤ) : K) * a)

/-- **`ς(a b) P(a)` is the rescaled series `S`.** -/
theorem varsigma_mul_pointSum (ν : YoungDiagram) {a : K} (ha : a ≠ 0) (b : K) :
    varsigma (a * b) * pointSum ν a =
      HahnSeries.ofPowerSeries ℤ K (rescale a (pointSeries ν b)) := by
  have hv : ∀ c : K, varsigma (a * c) =
      HahnSeries.ofPowerSeries ℤ K (rescale a (X * sinhSeries c)) := fun c => by
    rw [X_mul_sinhSeries, rescale_varsigmaSeries, ofPowerSeries_varsigmaSeries]
  have hne := varsigma_ne_zero ha
  have hinv : varsigma (a * b) * (varsigma a)⁻¹ =
      HahnSeries.ofPowerSeries ℤ K (rescale a (sinhSeries b * invOfUnit (sinhSeries 1) 1)) := by
    have e : varsigma a * HahnSeries.ofPowerSeries ℤ K
        (rescale a (sinhSeries b * invOfUnit (sinhSeries 1) 1)) = varsigma (a * b) := by
      rw [show varsigma a = varsigma (a * 1) by rw [mul_one], hv, hv, ← map_mul, ← map_mul]
      congr 2
      linear_combination X * sinhSeries b * mul_invOfUnit (sinhSeries (1 : K)) 1 (by simp)
    rw [← e]
    field_simp
  have hc : (∑ x ∈ ν.cells, expPow ((((x.2 : ℤ) - x.1 : ℤ) : K) * a)) =
      HahnSeries.ofPowerSeries ℤ K (rescale a (contentSeries ν)) := by
    rw [contentSeries, map_sum, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [expPow, rescale_mul]
    rfl
  rw [pointSum, mul_add, hinv, hc, pointSeries, map_add, map_add]
  congr 1
  rw [show varsigma a = varsigma (a * 1) by rw [mul_one], hv, hv, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul]
  congr 2
  ring

/-- The contents in one row telescope. -/
theorem varsigma_mul_sum_row (a : K) (i L : ℕ) :
    varsigma a * ∑ j ∈ range L, expPow ((((j : ℤ) - i : ℤ) : K) * a) =
      halfPow ((2 * (L : K) - 2 * i - 1) * a) - halfPow ((-2 * (i : K) - 1) * a) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e : expPow ((((L : ℤ) - i : ℤ) : K) * a) = halfPow ((2 * (L : K) - 2 * i) * a) := by
      rw [halfPow, Algebra.smul_def]
      congr 1
      push_cast
      rw [map_inv₀, map_ofNat]
      have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
      field_simp
    rw [sum_range_succ, mul_add, ih, e, varsigma_eq_halfPow,
      sub_mul (halfPow a) (halfPow (-a)), ← halfPow_add, ← halfPow_add,
      Nat.cast_succ, show a + (2 * (L : K) - 2 * i) * a = (2 * ((L : K) + 1) - 2 * i - 1) * a by ring,
      show -a + (2 * (L : K) - 2 * i) * a = (2 * (L : K) - 2 * i - 1) * a by ring]
    ring

/-- The power sum as a sum over the rows. -/
theorem pointSum_eq_sum_rows (ν : YoungDiagram) (a : K) :
    pointSum ν a = (varsigma a)⁻¹ + ∑ i ∈ range (ν.colLen 0),
      (halfPow ((2 * (ν.rowLen i : K) - 2 * i - 1) * a) - halfPow ((-2 * (i : K) - 1) * a)) := by
  rw [pointSum, cells_eq_sigma ν le_rfl, sum_map, sum_sigma, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← varsigma_mul_sum_row]
  rfl

end Values

end TopologicalVertex.Continuation
