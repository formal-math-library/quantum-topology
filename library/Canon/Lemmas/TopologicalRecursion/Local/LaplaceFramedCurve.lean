/-
The Laplace transforms of the framed curve are exponentials of Bernoulli numbers.
-/
import Canon.Lemmas.TopologicalRecursion.Local.LaplaceRecursion
import Canon.Lemmas.TopologicalRecursion.Local.StirlingSeries
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Translation and propagator of the framed curve

The transform and the series of Stirling obey the same recursions in `a` and `b`, so their ratio
is, coefficient by coefficient, a polynomial in `(a, b)` that is invariant under unit steps, hence
a constant.  The shift of `z` then makes this constant series invariant under
`z ↦ z / (1 + z)`, hence a number, the value at `z = 0`.

At `a = b = -1` this is the transform of `dy` for `y` linear in `log s` or `log (1 - s)`; the
transform of the regular part of `σ'(0) σ'(u) / σ(u)²`, the pullback of the bidifferential with
one point at the ramification point, follows by integration by parts.

## Main results

* `TopologicalRecursion.Local.IsFramedCoordinate.framedTransform_eq`: the transforms.
* `TopologicalRecursion.Local.IsFramedCoordinate.X_mul_gauss_regularPart`: the propagator.
-/

noncomputable section

open PowerSeries SymmetricFunction

namespace TopologicalRecursion.Local

variable {K : Type*} [Field K] [CharZero K]
variable {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra K R]
variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- Homomorphisms commute with Newton's series. -/
theorem map_completeSeries (φ : R →+* S) (p : ℕ → R) :
    PowerSeries.map φ (completeSeries p) = completeSeries fun k => φ (p k) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_completeSeries, coeff_completeSeries, ringHom_completeOfPowerSum]

omit [CharZero K] in
/-- The power family commutes with homomorphisms. -/
theorem map_powerFamily [Algebra K S] (φ : R →ₐ[K] S) (P : K⟦X⟧) (a : R) :
    PowerSeries.map (φ : R →+* S) (powerFamily P a) = powerFamily P (φ a) := by
  rw [powerFamily, powerFamily, map_completeSeries]
  refine congrArg completeSeries (funext fun k => ?_)
  simp

omit [Algebra K R] in
/-- Homomorphisms commute with the values of the Bernoulli polynomials. -/
theorem map_stirlingPowerSum (φ : R →+* S) (x : R) (k : ℕ) :
    φ (stirlingPowerSum x k) = stirlingPowerSum (φ x) k := by
  have h : ∀ n, φ (bernoulliValue x n) = bernoulliValue (φ x) n := fun n =>
    (Polynomial.aeval_algHom_apply φ.toRatAlgHom x (Polynomial.bernoulli n)).symm
  simp [stirlingPowerSum, h, Algebra.smul_def, RingHom.map_rat_algebraMap]

/-- The regular part of `σ'(0) σ'(u)/σ(u)²`, whose polar part is `1/u²`: minus the derivative of
the regular part of `σ'(0)/σ(u)`. -/
def regularPart (σ : K⟦X⟧) : K⟦X⟧ :=
  -(d⁄dX K (PowerSeries.mk fun n =>
    coeff (n + 1) (C (coeff 1 σ) * (PowerSeries.mk fun m => coeff (m + 1) σ)⁻¹)))

namespace IsFramedCoordinate

/-- The ratio of the transform and the series of Stirling. -/
def stirlingRatio (f c : K) (σ : K⟦X⟧) (a b : R) : R⟦X⟧ :=
  framedTransform f c σ a b * completeSeries
    (-framedPowerSum (algebraMap K R f⁻¹) (algebraMap K R (1 + f)⁻¹) a b)

omit [CharZero K] in
/-- The transform is the ratio times the series of Stirling. -/
theorem stirlingRatio_mul (f c : K) (σ : K⟦X⟧) (a b : R) :
    stirlingRatio f c σ a b *
        framedStirling (algebraMap K R f⁻¹) (algebraMap K R (1 + f)⁻¹) a b =
      framedTransform f c σ a b := by
  rw [stirlingRatio, framedStirling, mul_assoc, mul_comm (completeSeries _) (completeSeries _),
    completeSeries_mul_neg, mul_one]

variable {f c : K} {σ : K⟦X⟧} (hσ : IsFramedCoordinate f c σ)
include hσ

omit [CharZero K] in
/-- The ratio is invariant under `a ↦ a + 1`. -/
theorem stirlingRatio_succ_left (a b : R) :
    stirlingRatio f c σ (a + 1) b = stirlingRatio f c σ a b := by
  have hs := framedStirling_succ_left (algebraMap K R f⁻¹) (algebraMap K R (1 + f)⁻¹) a b
  have hg := hσ.framedTransform_succ_left a b
  have hu : IsUnit (framedStirling (algebraMap K R f⁻¹) (algebraMap K R (1 + f)⁻¹) (a + 1) b *
      (1 + C ((a + b + 2) * algebraMap K R (1 + f)⁻¹) * X)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [framedStirling]
  refine hu.mul_right_cancel ?_
  rw [← mul_assoc, stirlingRatio_mul, hg, ← stirlingRatio_mul, hs]
  ring

omit [CharZero K] in
/-- The ratio is invariant under `b ↦ b + 1`. -/
theorem stirlingRatio_succ_right (a b : R) :
    stirlingRatio f c σ a (b + 1) = stirlingRatio f c σ a b := by
  have hs := framedStirling_succ_right (algebraMap K R f⁻¹) (algebraMap K R (1 + f)⁻¹) a b
  have hg := hσ.framedTransform_succ_right a b
  have hu : IsUnit (framedStirling (algebraMap K R f⁻¹) (algebraMap K R (1 + f)⁻¹) a (b + 1) *
      (1 + C ((a + b + 2) * algebraMap K R (1 + f)⁻¹) * X)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [framedStirling]
  refine hu.mul_right_cancel ?_
  rw [← mul_assoc, stirlingRatio_mul, hg, ← stirlingRatio_mul, hs]
  ring

omit [CharZero K] hσ in
/-- The ratio commutes with specialisation of the exponents. -/
theorem map_stirlingRatio [Algebra K S] (φ : R →ₐ[K] S) (a b : R) :
    PowerSeries.map (φ : R →+* S) (stirlingRatio f c σ a b) =
      stirlingRatio f c σ (φ a) (φ b) := by
  have hgauss : ∀ (v : R) (h : R⟦X⟧), PowerSeries.map (φ : R →+* S) (gauss v h) =
      gauss ((φ : R →+* S) v) (PowerSeries.map (φ : R →+* S) h) := fun v h => by
    ext n
    simp
  have hD : PowerSeries.map (φ : R →+* S) (PowerSeries.map (algebraMap K R) (d⁄dX K σ)) =
      PowerSeries.map (algebraMap K S) (d⁄dX K σ) := by
    ext n
    simp
  rw [stirlingRatio, stirlingRatio, map_mul (PowerSeries.map (φ : R →+* S)), map_completeSeries,
    framedTransform, framedTransform, hgauss, framedDifferential, framedDifferential,
    map_mul (PowerSeries.map (φ : R →+* S)), map_mul (PowerSeries.map (φ : R →+* S)),
    map_powerFamily, map_powerFamily, hD, RingHom.coe_coe, AlgHom.commutes]
  congr 1
  refine congrArg completeSeries (funext fun k => ?_)
  simp only [Pi.neg_apply, framedPowerSum, map_neg, map_sub, map_add, map_mul, map_pow]
  have h : ∀ x k, φ (stirlingPowerSum x k) = stirlingPowerSum (φ x) k :=
    map_stirlingPowerSum (φ : R →+* S)
  rw [h, h, h, AlgHom.commutes, AlgHom.commutes]
  simp only [map_add, map_one, map_ofNat]

variable [Algebra ℚ K]

/-- The ratio does not depend on the exponents. -/
theorem stirlingRatio_eq_zero_zero (a b : K) :
    stirlingRatio f c σ a b = stirlingRatio f c σ (0 : K) 0 := by
  have hnat : ∀ n m : ℕ, stirlingRatio f c σ (n : K) (m : K) = stirlingRatio f c σ (0 : K) 0 := by
    intro n
    induction n with
    | zero =>
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, hσ.stirlingRatio_succ_right, ih]
    | succ n ih => intro m; rw [Nat.cast_succ, hσ.stirlingRatio_succ_left, ih]
  ext k
  set P : MvPolynomial (Fin 2) K :=
    coeff k (stirlingRatio f c σ (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) (MvPolynomial.X 1))
  have heval : ∀ x : Fin 2 → K,
      MvPolynomial.eval x P = coeff k (stirlingRatio f c σ (x 0) (x 1)) := fun x => by
    have h := congrArg (coeff k) (map_stirlingRatio (f := f) (c := c) (σ := σ)
      (MvPolynomial.aeval (R := K) x) (MvPolynomial.X 0) (MvPolynomial.X 1))
    rw [PowerSeries.coeff_map, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h
    rw [← h]
    simp [P]
  have hP : P = MvPolynomial.C (coeff k (stirlingRatio f c σ (0 : K) 0)) := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => ?_
    obtain ⟨n, hn⟩ := hx 0 (Set.mem_univ _)
    obtain ⟨m, hm⟩ := hx 1 (Set.mem_univ _)
    rw [MvPolynomial.eval_C, heval, ← hn, ← hm, hnat]
  have h := heval ![a, b]
  rw [hP, MvPolynomial.eval_C] at h
  simpa using h.symm

omit [CharZero K] hσ in
/-- The transform begins with the derivative of the coordinate. -/
theorem constantCoeff_stirlingRatio (a b : K) :
    constantCoeff (stirlingRatio f c σ a b) = coeff 1 σ := by
  rw [stirlingRatio, map_mul, constantCoeff_completeSeries, mul_one, framedTransform,
    ← coeff_zero_eq_constantCoeff_apply, coeff_gauss, framedDifferential]
  simp only [Nat.mul_zero, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, one_mul, pow_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_powerFamily]
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_derivative]
  simp

/-- **The Laplace transforms of the framed curve**: for all exponents `a`, `b` the transform of
`(s/s₀)^a ((1-s)/(1-s₀))^b ds` is `σ'(0)` times the series of Stirling. -/
theorem framedTransform_eq (a b : K) :
    framedTransform f c σ a b = C (coeff 1 σ) * framedStirling f⁻¹ (1 + f)⁻¹ a b := by
  set Q := stirlingRatio f c σ (0 : K) 0 with hQ
  have hmul : ∀ a b : K, Q * framedStirling f⁻¹ (1 + f)⁻¹ a b = framedTransform f c σ a b :=
    fun a b => by
      have h := stirlingRatio_mul f c σ a b
      rw [hσ.stirlingRatio_eq_zero_zero a b] at h
      simpa using h
  have hshift : Q.subst (shiftVar : K⟦X⟧) = Q := by
    have h := hσ.framedTransform_shift (0 : K) 0
    rw [← hmul, ← hmul, subst_mul hasSubst_shiftVar, mul_assoc,
      subst_framedStirling (f := f) (inv_mul_cancel₀ hσ.framing_ne_zero)
        (inv_mul_cancel₀ hσ.one_add_ne_zero), Algebra.algebraMap_self, RingHom.id_apply] at h
    refine IsUnit.mul_right_cancel ?_ h
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [framedStirling]
  have hconst : Q = C (coeff 1 σ) := by
    ext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hQ,
          constantCoeff_stirlingRatio, constantCoeff_C]
      · have h := coeff_subst_shiftVar_mul (0 : K) Q (n + 1 + 1)
        rw [onePlusPow_zero, mul_one, hshift, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_eq_zero, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
          constantCoeff_onePlusPow, mul_one, Nat.add_sub_cancel_left] at h
        · rw [coeff_C, if_neg n.succ_ne_zero]
          have h1 := succ_mul_coeff_onePlusPow (0 - ((n + 1 : ℕ) : K)) 0
          simp only [Nat.cast_zero, zero_add, one_mul, sub_zero, coeff_zero_eq_constantCoeff_apply,
            constantCoeff_onePlusPow, mul_one] at h1
          rw [h1] at h
          have h2 : coeff (n + 1) Q * ((n + 1 : ℕ) : K) = 0 := by linear_combination h
          exact (mul_eq_zero.1 h2).resolve_right (Nat.cast_ne_zero.2 n.succ_ne_zero)
        · intro j hj
          have hj' := Finset.mem_range.1 hj
          rw [ih j hj', coeff_C]
          rcases eq_or_ne j 0 with rfl | hj0
          · rw [if_pos rfl, Nat.cast_zero, sub_zero, onePlusPow_zero, coeff_one,
              if_neg (by omega), mul_zero]
          · rw [if_neg hj0, zero_mul]
  rw [← hmul, hconst]

omit [CharZero K] [Algebra ℚ K] in
/-- The regular part is what it should be: `u² σ'(0) σ' = σ² (1 + u² reg)`. -/
theorem regularPart_spec :
    C (coeff 1 σ) * d⁄dX K σ * X ^ 2 = σ ^ 2 * (1 + X ^ 2 * regularPart σ) := by
  set τ : K⟦X⟧ := PowerSeries.mk fun m => coeff (m + 1) σ
  have hτ : σ = X * τ := by
    ext n
    cases n with
    | zero => simp [hσ.constantCoeff_eq_zero]
    | succ n => rw [coeff_succ_X_mul, coeff_mk]
  have hτ0 : constantCoeff τ = coeff 1 σ := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  have hinv : τ * τ⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hτ0]; exact hσ.coeff_one_ne_zero)
  set L : K⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) (C (coeff 1 σ) * τ⁻¹)
  have hL : C (coeff 1 σ) * τ⁻¹ = 1 + X * L := by
    ext n
    cases n with
    | zero =>
      simp [hτ0, mul_inv_cancel₀ hσ.coeff_one_ne_zero]
    | succ n => rw [map_add, coeff_one, if_neg n.succ_ne_zero, zero_add, coeff_succ_X_mul, coeff_mk]
  have hL' : C (coeff 1 σ) = τ * (1 + X * L) := by
    rw [← hL, mul_left_comm, hinv, mul_one]
  have hd := congrArg (d⁄dX K) hL'
  rw [derivative_C, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, Derivation.leibniz,
    derivative_X, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, zero_add] at hd
  rw [show regularPart σ = -(d⁄dX K L) from rfl, hτ, Derivation.leibniz, derivative_X,
    smul_eq_mul, smul_eq_mul, mul_one, ← hτ, hL', hτ]
  linear_combination -(X ^ 3 * τ) * hd

/-- **The propagator of the framed curve**: `(z/c) L[regular part] = 1 - R`, with `R` the series
of Stirling at `a = b = -1`. -/
theorem X_mul_gauss_regularPart :
    C c⁻¹ * X * gauss c⁻¹ (regularPart σ) = 1 - framedStirling f⁻¹ (1 + f)⁻¹ (-1) (-1) := by
  set τ : K⟦X⟧ := PowerSeries.mk fun m => coeff (m + 1) σ
  have hτ : σ = X * τ := by
    ext n
    cases n with
    | zero => simp [hσ.constantCoeff_eq_zero]
    | succ n => rw [coeff_succ_X_mul, coeff_mk]
  have hτ0 : constantCoeff τ = coeff 1 σ := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  set L : K⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) (C (coeff 1 σ) * τ⁻¹)
  have hL : C (coeff 1 σ) * τ⁻¹ = 1 + X * L := by
    ext n
    cases n with
    | zero => simp [hτ0, mul_inv_cancel₀ hσ.coeff_one_ne_zero]
    | succ n => rw [map_add, coeff_one, if_neg n.succ_ne_zero, zero_add, coeff_succ_X_mul, coeff_mk]
  set ω : K⟦X⟧ := framedDifferential f σ (-1 : K) (-1) with hω
  have hmap : PowerSeries.map (algebraMap K K) (d⁄dX K σ) = d⁄dX K σ := by
    rw [Algebra.algebraMap_self, PowerSeries.map_id]; rfl
  have hkey : τ * ω = C (coeff 1 σ ^ 2) := by
    have h := hσ.scale_mul_X_mul_one_mul_one (R := K)
    have hl := hσ.left_one_sub_right_one (R := K)
    rw [hl, hmap, Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.map_id] at h
    change C (c * ((1 + f)⁻¹ * (f / (1 + f)))) * X * _ = C (1 + f) * σ * d⁄dX K σ at h
    rw [← hσ.mul_coeff_one_sq] at h
    have hel : powerFamily (logDerivLeft f σ) (-1 : K) * powerFamily (logDerivLeft f σ) 1 = 1 := by
      rw [← powerFamily_add, neg_add_cancel]
      refine (eq_completeSeries (by simp) ?_).symm
      ext n
      simp [powerSumSeries]
    have her : powerFamily (logDerivRight f σ) (-1 : K) * powerFamily (logDerivRight f σ) 1 = 1 :=
      by
      rw [← powerFamily_add, neg_add_cancel]
      refine (eq_completeSeries (by simp) ?_).symm
      ext n
      simp [powerSumSeries]
    have hu : IsUnit (C (1 + f) * (X : K⟦X⟧) ^ 0) := by
      rw [pow_zero, mul_one]
      exact (isUnit_iff_ne_zero.2 hσ.one_add_ne_zero).map _
    refine hu.mul_left_cancel ((mul_right_inj' (X_ne_zero (R := K))).1 ?_)
    rw [hω, framedDifferential, hmap]
    rw [map_mul, map_pow] at h
    rw [map_pow]
    set El := powerFamily (logDerivLeft f σ) (-1 : K)
    set Er := powerFamily (logDerivRight f σ) (-1 : K)
    rw [hτ] at h hel her ⊢
    linear_combination -(El * Er) * h +
      C (1 + f) * C (coeff 1 (X * τ)) ^ 2 * X *
        (powerFamily (logDerivRight f (X * τ)) 1 * Er) * hel +
      C (1 + f) * C (coeff 1 (X * τ)) ^ 2 * X * her
  have hω' : C (coeff 1 σ) * τ⁻¹ = C (coeff 1 σ)⁻¹ * ω := by
    have hinv := PowerSeries.inv_mul_cancel τ (by rw [hτ0]; exact hσ.coeff_one_ne_zero)
    have h2 : C (coeff 1 σ)⁻¹ * C (coeff 1 σ) = (1 : K⟦X⟧) := by
      rw [← map_mul, inv_mul_cancel₀ hσ.coeff_one_ne_zero, map_one]
    calc C (coeff 1 σ) * τ⁻¹
        = τ⁻¹ * C (coeff 1 σ)⁻¹ * C (coeff 1 σ ^ 2) := by
          rw [map_pow]; linear_combination -(C (coeff 1 σ) * τ⁻¹) * h2
      _ = C (coeff 1 σ)⁻¹ * ω * (τ⁻¹ * τ) := by rw [← hkey]; ring
      _ = C (coeff 1 σ)⁻¹ * ω := by rw [hinv, mul_one]
  have hT := hσ.framedTransform_eq (-1) (-1)
  rw [framedTransform, Algebra.algebraMap_self, RingHom.id_apply, ← hω] at hT
  have h1 : gauss c⁻¹ (1 : K⟦X⟧) = 1 := by
    ext n
    rcases n with _ | n <;> simp [coeff_one]
  have h2 : C (coeff 1 σ)⁻¹ * C (coeff 1 σ) = (1 : K⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ hσ.coeff_one_ne_zero, map_one]
  have h3 := congrArg (gauss c⁻¹) (hω'.symm.trans hL)
  rw [gauss_C_mul, hT, map_add, h1, gauss_X_mul, ← mul_assoc, h2, one_mul] at h3
  rw [show regularPart σ = -(d⁄dX K L) from rfl, map_neg]
  linear_combination h3

end IsFramedCoordinate

end TopologicalRecursion.Local
