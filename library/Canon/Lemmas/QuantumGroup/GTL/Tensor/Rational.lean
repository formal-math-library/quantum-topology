/-
Sequences whose exponential is the expansion of a rational function.
-/
import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.GTL.Sequence
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Exponentials that are rational

`expSeries e` is the series `exp (∑ e m t ^ m)`, the sum over `m ≥ 1`.  It takes sums to products
and determines the sequence from its first term on.  `IsRationalExp e` says that this series is
the expansion of a rational function with a scalar denominator; over a finite-dimensional algebra
such sequences form a group.

## Main results

* `QuantumGroup.GTL.expSeries_add`
* `QuantumGroup.GTL.isRationalExp_iff`
* `QuantumGroup.GTL.IsRationalExp.add`, `QuantumGroup.GTL.IsRationalExp.neg`
-/

noncomputable section

open Finset Polynomial LinearRecurrence

namespace QuantumGroup.GTL

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-! ### The exponential series -/

/-- The series `exp (∑ e m t ^ m)`, the sum over `m ≥ 1`. -/
def expSeries (e : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (QuantumAffine.expCoeff e)

/-- The coefficients of the exponential series. -/
@[simp]
theorem coeff_expSeries (e : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (expSeries e) = QuantumAffine.expCoeff e n :=
  PowerSeries.coeff_mk _ _

/-- The exponential series starts with one. -/
@[simp]
theorem constantCoeff_expSeries (e : ℕ → R) : PowerSeries.constantCoeff (expSeries e) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expSeries]
  simp [QuantumAffine.expCoeff]

/-- The exponential ignores the term of index zero. -/
theorem expSeries_congr {a b : ℕ → R} (h : ∀ n, a (n + 1) = b (n + 1)) :
    expSeries a = expSeries b := by
  ext n
  simp only [coeff_expSeries, QuantumAffine.expCoeff]
  refine sum_congr rfl fun l _ => ?_
  congr 4
  ext m
  rcases m with _ | m <;> simp [h]

/-- The derivative of `∑ a m t ^ m`. -/
def derivSeries (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n : ℂ) + 1) • a (n + 1)

/-- The derivative of the exponential series. -/
theorem derivative_expSeries (a : ℕ → R) :
    PowerSeries.derivative R (expSeries a) = derivSeries a * expSeries a := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_expSeries, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm,
    show (n : R) + 1 = algebraMap ℂ R ((n : ℂ) + 1) by simp, ← Algebra.smul_def, expCoeff_succ]
  exact sum_congr rfl fun m _ => by simp [derivSeries]

/-- The exponential series is the solution of its differential equation. -/
theorem eq_expSeries {F : PowerSeries R} {a : ℕ → R} (h0 : PowerSeries.constantCoeff F = 1)
    (hF : PowerSeries.derivative R F = derivSeries a * F) : F = expSeries a := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [QuantumAffine.expCoeff] using h0
    | succ n =>
      have h := congrArg (PowerSeries.coeff n) hF
      have h' := congrArg (PowerSeries.coeff n) (derivative_expSeries a)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h h'
      rw [sum_congr rfl fun x hx => by rw [ih x.2 (by have := mem_antidiagonal.1 hx; omega)],
        ← h'] at h
      have hu : IsUnit ((n : R) + 1) := by
        rw [show (n : R) + 1 = algebraMap ℂ R ((n : ℂ) + 1) by simp]
        exact (Nat.cast_add_one_ne_zero n).isUnit.map _
      exact hu.mul_left_inj.1 h

/-- **The exponential takes sums to products.** -/
theorem expSeries_add (a b : ℕ → R) : expSeries (a + b) = expSeries a * expSeries b := by
  refine (eq_expSeries (by simp) ?_).symm
  rw [Derivation.leibniz, derivative_expSeries, derivative_expSeries, smul_eq_mul, smul_eq_mul,
    show derivSeries (a + b) = derivSeries a + derivSeries b by ext; simp [derivSeries]]
  ring

/-- The exponential of zero. -/
@[simp]
theorem expSeries_zero : expSeries (0 : ℕ → R) = 1 :=
  (eq_expSeries (by simp) (by ext; simp [derivSeries])).symm

/-- The exponential of the opposite sequence is the inverse. -/
theorem expSeries_mul_neg (a : ℕ → R) : expSeries a * expSeries (-a) = 1 := by
  rw [← expSeries_add, add_neg_cancel, expSeries_zero]

/-- The exponential determines the sequence from its first term on. -/
theorem logCoeff_expCoeff (a : ℕ → R) (n : ℕ) :
    logCoeff (QuantumAffine.expCoeff a) (n + 1) = a (n + 1) := by
  have h0 : QuantumAffine.expCoeff a 0 = 1 := by simp [QuantumAffine.expCoeff]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := logCoeff_spec h0 (n + 1)
    rw [sum_range_succ', Nat.cast_zero, zero_smul, add_zero, Nat.cast_succ, expCoeff_succ,
      sum_range_succ, sum_range_succ] at h
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, h0, mul_one, Nat.cast_succ] at h
    rw [sum_congr rfl fun m hm => by rw [← ih m (mem_range.1 hm)]] at h
    exact (smul_right_injective R (Nat.cast_add_one_ne_zero n : (n : ℂ) + 1 ≠ 0)
      (add_left_cancel h)).symm

/-- The exponential is injective from the first term on. -/
theorem eq_of_expSeries_eq {a b : ℕ → R} (h : expSeries a = expSeries b) (n : ℕ) :
    a (n + 1) = b (n + 1) := by
  have h' : QuantumAffine.expCoeff a = QuantumAffine.expCoeff b :=
    funext fun k => by rw [← coeff_expSeries, h, coeff_expSeries]
  rw [← logCoeff_expCoeff a n, h', logCoeff_expCoeff]

/-- The sequence `-c ^ m / m` of the logarithm of `1 - c t`. -/
def linearLog (c : R) (m : ℕ) : R :=
  -((m : ℂ)⁻¹ • c ^ m)

/-- The exponential of `linearLog c` is `1 - c t`. -/
theorem expSeries_linearLog (c : R) :
    expSeries (linearLog c) = 1 - PowerSeries.C c * PowerSeries.X := by
  refine (eq_expSeries (by simp) ?_).symm
  have hd : derivSeries (linearLog c) = PowerSeries.mk fun n => -c ^ (n + 1) := by
    ext n
    simp [derivSeries, linearLog, smul_neg, smul_smul, Nat.cast_add_one_ne_zero]
  have h1 : PowerSeries.derivative R (1 - PowerSeries.C c * PowerSeries.X) = -PowerSeries.C c := by
    simp
  rw [h1, hd]
  ext n
  rw [mul_sub, mul_one, map_sub, ← mul_assoc]
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_succ_mul_X, pow_succ]

/-! ### Series of rational functions with scalar denominator -/

/-- The series times a nonzero scalar polynomial is a polynomial. -/
def IsScalarRational (F : PowerSeries R) : Prop :=
  ∃ G : ℂ[X], G ≠ 0 ∧ ∃ N : R[X],
    F * ((G.map (algebraMap ℂ R) : R[X]) : PowerSeries R) = (N : PowerSeries R)

/-- A polynomial is rational. -/
theorem isScalarRational_coe (N : R[X]) : IsScalarRational (N : PowerSeries R) :=
  ⟨1, one_ne_zero, N, by simp⟩

/-- A product of rational series is rational. -/
theorem IsScalarRational.mul {F F' : PowerSeries R} (h : IsScalarRational F)
    (h' : IsScalarRational F') : IsScalarRational (F * F') := by
  obtain ⟨G, hG, N, hN⟩ := h
  obtain ⟨G', hG', N', hN'⟩ := h'
  exact ⟨G * G', mul_ne_zero hG hG', N * N', by
    rw [Polynomial.map_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← hN, ← hN']; ring⟩

/-- An algebra map keeps rational series rational. -/
theorem IsScalarRational.map {S : Type*} [CommRing S] [Algebra ℂ S] {F : PowerSeries R}
    (h : IsScalarRational F) (φ : R →ₐ[ℂ] S) :
    IsScalarRational (PowerSeries.map (φ : R →+* S) F) := by
  obtain ⟨G, hG, N, hN⟩ := h
  refine ⟨G, hG, N.map (φ : R →+* S), ?_⟩
  rw [← φ.comp_algebraMap, ← Polynomial.map_map, polynomial_map_coe, ← map_mul, hN,
    polynomial_map_coe]

/-- A nonzero scalar polynomial cancels. -/
theorem eq_zero_of_scalar_mul {G : ℂ[X]} (hG : G ≠ 0) {P : R[X]}
    (h : G.map (algebraMap ℂ R) * P = 0) : P = 0 := by
  have hl : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG
  have hm : ((G * C G.leadingCoeff⁻¹).map (algebraMap ℂ R)).Monic :=
    (monic_mul_leadingCoeff_inv hG).map _
  refine hm.mul_right_eq_zero_iff.1 ?_
  rw [Polynomial.map_mul, mul_right_comm, h, zero_mul]

/-- A polynomial over a finite-dimensional algebra is integral over scalar polynomials. -/
theorem isIntegralElem_mapRingHom [FiniteDimensional ℂ R] (N : R[X]) :
    (mapRingHom (algebraMap ℂ R)).IsIntegralElem N := by
  induction N using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add _ hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    refine RingHom.IsIntegralElem.mul _ ?_ ?_
    · obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) a
      refine ⟨p.map C, hp.map _, ?_⟩
      rw [eval₂_map, mapRingHom_comp_C, ← hom_eval₂, hpa, map_zero]
    · rw [show (X : R[X]) ^ n = mapRingHom (algebraMap ℂ R) (X ^ n) by simp]
      exact RingHom.isIntegralElem_map _

/-- **The inverse of a rational series is rational.** -/
theorem IsScalarRational.inv [FiniteDimensional ℂ R] {F U : PowerSeries R}
    (hFU : F * U = 1) (h : IsScalarRational F) : IsScalarRational U := by
  obtain ⟨G, hG, N, hN⟩ := h
  set f := mapRingHom (algebraMap ℂ R)
  have hreg : ∀ P : R[X], N * P = 0 → P = 0 := fun P hP => by
    refine eq_zero_of_scalar_mul hG (Polynomial.coe_inj.1 ?_)
    have := congrArg (fun Q : R[X] => U * (Q : PowerSeries R)) hP
    simp only [Polynomial.coe_mul, ← hN, Polynomial.coe_zero, mul_zero] at this
    rw [Polynomial.coe_mul, Polynomial.coe_zero, ← this]
    linear_combination (-(((G.map (algebraMap ℂ R) : R[X]) : PowerSeries R) *
      (P : PowerSeries R))) * hFU
  obtain ⟨q, hq, hqN⟩ := isIntegralElem_mapRingHom N
  obtain ⟨q', hq', hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq.ne_zero 0
  rw [map_zero, sub_zero] at hq' hnd
  have hq0 : q'.coeff 0 ≠ 0 := fun h0 => hnd (X_dvd_iff.2 h0)
  have hker : q'.eval₂ f N = 0 := by
    have hz : N ^ q.rootMultiplicity 0 * q'.eval₂ f N = 0 := by
      rw [← hqN]
      conv_rhs => rw [hq', eval₂_mul, eval₂_X_pow]
    generalize q.rootMultiplicity 0 = v at hz
    induction v with
    | zero => simpa using hz
    | succ v ih => exact ih (hreg _ (by rw [← mul_assoc, ← pow_succ']; exact hz))
  rw [← X_mul_divX_add q', eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at hker
  set M := q'.divX.eval₂ f N
  refine ⟨q'.coeff 0, hq0, -(G.map (algebraMap ℂ R) * M), ?_⟩
  have hcast := congrArg (fun Q : R[X] => (Q : PowerSeries R)) hker
  simp only [Polynomial.coe_add, Polynomial.coe_mul, ← hN, Polynomial.coe_zero, f,
    coe_mapRingHom] at hcast
  rw [Polynomial.coe_neg, Polynomial.coe_mul]
  linear_combination U * hcast -
    (((G.map (algebraMap ℂ R) : R[X]) : PowerSeries R) * (M : PowerSeries R)) * hFU

/-! ### Rational exponentials -/

/-- The exponential of `∑ e m t ^ m` is the expansion of a rational function with a scalar
denominator. -/
def IsRationalExp (e : ℕ → R) : Prop :=
  ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n => QuantumAffine.expCoeff e (n + 1)

/-- The product of a series with the reversed polynomial. -/
theorem coeff_mul_reflect (S : ℕ → R) {g : ℂ[X]} {k : ℕ} (hg : g.natDegree ≤ k) (i : ℕ) :
    PowerSeries.coeff (i + k + 1)
        (PowerSeries.mk S * (((g.reflect k).map (algebraMap ℂ R) : R[X]) : PowerSeries R)) =
      evalSeq (fun n => S (n + 1)) (X ^ i * g) := by
  conv_rhs => rw [g.as_sum_range' (k + 1) (by omega)]
  simp only [mul_sum, map_sum, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm,
    map_smul, ← pow_add, evalSeq_X_pow]
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_subset (range_mono (show k + 1 ≤ i + k + 1 + 1 by omega)) fun l _ hl => by
      have hl' : (g.reflect k).natDegree < l := by
        have := Polynomial.natDegree_reflect_le (N := k) (p := g)
        simp only [mem_range, not_lt] at hl
        omega
      simp only [Prod.swap_prod_mk, Polynomial.coeff_coe, Polynomial.coeff_map,
        coeff_eq_zero_of_natDegree_lt hl', map_zero, mul_zero],
    ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [Prod.swap_prod_mk]
  rw [show i + k + 1 - (k + 1 - 1 - j) = i + j + 1 by omega, PowerSeries.coeff_mk,
    Polynomial.coeff_coe, Polynomial.coeff_map, coeff_reflect, revAt_le (by omega),
    Nat.add_sub_cancel, Nat.sub_sub_self (by omega), Algebra.smul_def, mul_comm]

/-- A series has a scalar denominator exactly when its coefficients from the first one on are
linearly recurrent. -/
theorem isScalarRational_mk_iff {S : ℕ → R} : IsScalarRational (PowerSeries.mk S) ↔
    ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n => S (n + 1) := by
  constructor
  · rintro ⟨G, hG, N, hN⟩
    set k := max G.natDegree N.natDegree
    refine ⟨G.reflect k, reflect_eq_zero_iff.not.2 hG, fun i => ?_⟩
    have hk : (G.reflect k).natDegree ≤ k :=
      le_trans Polynomial.natDegree_reflect_le (max_le le_rfl (le_max_left _ _))
    rw [← evalSeq_apply, ← coeff_mul_reflect _ hk,
      show (G.reflect k).reflect k = G from reflect_reflect]
    rw [hN, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)]
  · rintro ⟨g, hg, hgen⟩
    set P : PowerSeries R := PowerSeries.mk S *
      (((g.reflect g.natDegree).map (algebraMap ℂ R) : R[X]) : PowerSeries R)
    refine ⟨g.reflect g.natDegree, reflect_eq_zero_iff.not.2 hg,
      PowerSeries.trunc (g.natDegree + 1) P, ?_⟩
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [show n = n - g.natDegree - 1 + g.natDegree + 1 by omega, coeff_mul_reflect _ le_rfl]
      exact isGeneratingPoly_iff.1 hgen _

/-- **A rational exponential is a rational series.** -/
theorem isRationalExp_iff {e : ℕ → R} : IsRationalExp e ↔ IsScalarRational (expSeries e) :=
  isScalarRational_mk_iff.symm

/-- Only the terms from the first one on matter. -/
theorem IsRationalExp.congr {a b : ℕ → R} (h : IsRationalExp a)
    (hab : ∀ n, a (n + 1) = b (n + 1)) : IsRationalExp b := by
  rw [isRationalExp_iff] at h ⊢
  rwa [← expSeries_congr hab]

/-- The zero sequence has a rational exponential. -/
theorem isRationalExp_zero : IsRationalExp (0 : ℕ → R) :=
  isRationalExp_iff.2 (by rw [expSeries_zero, ← Polynomial.coe_one]; exact isScalarRational_coe 1)

/-- The logarithm of `1 - c t` has a rational exponential. -/
theorem isRationalExp_linearLog (c : R) : IsRationalExp (linearLog c) := by
  rw [isRationalExp_iff, expSeries_linearLog,
    show 1 - PowerSeries.C c * PowerSeries.X = ((1 - C c * X : R[X]) : PowerSeries R) by
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]]
  exact isScalarRational_coe _

/-- Sums of rational exponentials. -/
theorem IsRationalExp.add {a b : ℕ → R} (ha : IsRationalExp a) (hb : IsRationalExp b) :
    IsRationalExp (a + b) := by
  rw [isRationalExp_iff] at ha hb ⊢
  rw [expSeries_add]
  exact ha.mul hb

/-- An algebra map keeps exponentials rational. -/
theorem IsRationalExp.map {S : Type*} [CommRing S] [Algebra ℂ S] {e : ℕ → R}
    (h : IsRationalExp e) (φ : R →ₐ[ℂ] S) : IsRationalExp fun n => φ (e n) := by
  obtain ⟨g, hg, hgen⟩ := h
  refine ⟨g, hg, isGeneratingPoly_iff.2 fun p => ?_⟩
  have := map_evalSeq φ.toLinearMap (fun n => QuantumAffine.expCoeff e (n + 1)) (p * g)
  rw [isGeneratingPoly_iff.1 hgen p, map_zero] at this
  simpa only [AlgHom.toLinearMap_apply, QuantumAffine.map_expCoeff] using this.symm

/-- Rationality of an exponential descends along injective algebra maps. -/
theorem IsRationalExp.of_map {S : Type*} [CommRing S] [Algebra ℂ S] {e : ℕ → R}
    {φ : R →ₐ[ℂ] S} (hφ : Function.Injective φ) (h : IsRationalExp fun n => φ (e n)) :
    IsRationalExp e := by
  obtain ⟨g, hg, hgen⟩ := h
  refine ⟨g, hg, isGeneratingPoly_iff.2 fun p => hφ ?_⟩
  rw [map_zero, ← isGeneratingPoly_iff.1 hgen p, ← AlgHom.toLinearMap_apply, map_evalSeq]
  simp only [AlgHom.toLinearMap_apply, QuantumAffine.map_expCoeff]

variable [FiniteDimensional ℂ R] {a b : ℕ → R}

/-- The opposite of a rational exponential. -/
theorem IsRationalExp.neg (h : IsRationalExp a) : IsRationalExp (-a) := by
  rw [isRationalExp_iff] at h ⊢
  exact h.inv (expSeries_mul_neg a)

/-- Differences of rational exponentials. -/
theorem IsRationalExp.sub (ha : IsRationalExp a) (hb : IsRationalExp b) :
    IsRationalExp (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

/-- Integer multiples of rational exponentials. -/
theorem IsRationalExp.zsmul (h : IsRationalExp a) (k : ℤ) : IsRationalExp (k • a) := by
  induction k using Int.induction_on with
  | zero => simpa using isRationalExp_zero
  | succ n ih => rw [add_smul, one_smul]; exact ih.add h
  | pred n ih => rw [sub_smul, one_smul]; exact ih.sub h

end QuantumGroup.GTL
