/-
The Laplace transforms of the framed curve at its ramification point: the recursions.
-/
import Canon.Lemmas.TopologicalRecursion.Local.GaussianTransform

/-!
# The framed curve in a normal coordinate

The curve is `x = log s + f log (1 - s)`, ramified at `s₀ = 1/(1+f)`.  A normal coordinate is a
series `σ(u)` with `x(s₀ + σ) - x(s₀) = -c u²/2`, which is written without logarithms as
`(1+f) σ σ' = c u (s₀ + σ)(1 - s₀ - σ)`.  The differentials `(s/s₀)^a ((1-s)/(1-s₀))^b ds` are
then power series in `u` over any algebra over the ground field, for any exponents `a`, `b` in
it.  Integration by parts, `s + (1 - s) = 1` and the shift of `z` give three relations between
their Laplace transforms.

## Main results

* `TopologicalRecursion.Local.IsFramedCoordinate`: the normal coordinate.
* `TopologicalRecursion.Local.framedTransform_succ_left`: the recursion in `a`.
* `TopologicalRecursion.Local.framedTransform_succ_right`: the recursion in `b`.
* `TopologicalRecursion.Local.framedTransform_shift`: the shift of `z`.
-/

noncomputable section

open PowerSeries SymmetricFunction

namespace TopologicalRecursion.Local

variable {K : Type*} [Field K]

/-- `σ` is a coordinate at the ramification point `1/(1+f)` of `log s + f log (1 - s)` in which
this function is its critical value less `c u² / 2`. -/
structure IsFramedCoordinate (f c : K) (σ : K⟦X⟧) : Prop where
  framing_ne_zero : f ≠ 0
  one_add_ne_zero : 1 + f ≠ 0
  constantCoeff_eq_zero : constantCoeff σ = 0
  coeff_one_ne_zero : coeff 1 σ ≠ 0
  ode : C (1 + f) * σ * d⁄dX K σ = C c * X * (C (1 + f)⁻¹ + σ) * (C (f / (1 + f)) - σ)

/-- The logarithmic derivative of `s` in the coordinate. -/
def logDerivLeft (f : K) (σ : K⟦X⟧) : K⟦X⟧ :=
  d⁄dX K σ * (C (1 + f)⁻¹ + σ)⁻¹

/-- The logarithmic derivative of `1 - s` in the coordinate. -/
def logDerivRight (f : K) (σ : K⟦X⟧) : K⟦X⟧ :=
  -(d⁄dX K σ * (C (f / (1 + f)) - σ)⁻¹)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Family

variable [Algebra K R]

/-- The series with the logarithmic derivative `a P` and constant term `1`. -/
def powerFamily (P : K⟦X⟧) (a : R) : R⟦X⟧ :=
  completeSeries fun k => a * algebraMap K R (coeff (k - 1) P)

/-- The differential equation of the family. -/
theorem derivative_powerFamily (P : K⟦X⟧) (a : R) :
    d⁄dX R (powerFamily P a) = C a * PowerSeries.map (algebraMap K R) P * powerFamily P a := by
  rw [powerFamily, derivative_completeSeries]
  congr 1
  ext n
  simp [powerSumSeries]

@[simp] theorem constantCoeff_powerFamily (P : K⟦X⟧) (a : R) :
    constantCoeff (powerFamily P a) = 1 :=
  constantCoeff_completeSeries _

/-- The family is exponential. -/
theorem powerFamily_add (P : K⟦X⟧) (a a' : R) :
    powerFamily P (a + a') = powerFamily P a * powerFamily P a' := by
  rw [powerFamily, powerFamily, powerFamily, ← completeSeries_add]
  exact congrArg completeSeries (funext fun k => add_mul _ _ _)

/-- The member of exponent one. -/
theorem powerFamily_one {P S : K⟦X⟧} (h0 : constantCoeff S = 1) (hS : d⁄dX K S = P * S) :
    powerFamily P (1 : R) = PowerSeries.map (algebraMap K R) S := by
  refine (eq_completeSeries ?_ ?_).symm
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_one]
  · have hd : d⁄dX R (PowerSeries.map (algebraMap K R) S) =
        PowerSeries.map (algebraMap K R) (d⁄dX K S) := by
      ext n
      simp [coeff_derivative]
    rw [hd, hS, map_mul]
    congr 1
    ext n
    simp [powerSumSeries]

/-- The differential `(s/s₀)^a ((1-s)/(1-s₀))^b ds` in the coordinate. -/
def framedDifferential (f : K) (σ : K⟦X⟧) (a b : R) : R⟦X⟧ :=
  powerFamily (logDerivLeft f σ) a * powerFamily (logDerivRight f σ) b *
    PowerSeries.map (algebraMap K R) (d⁄dX K σ)

/-- The Laplace transform of `framedDifferential`. -/
def framedTransform (f c : K) (σ : K⟦X⟧) (a b : R) : R⟦X⟧ :=
  gauss (algebraMap K R c⁻¹) (framedDifferential f σ a b)

end Family

namespace IsFramedCoordinate

variable {f c : K} {σ : K⟦X⟧} (hσ : IsFramedCoordinate f c σ)
include hσ

/-- The constant of the curve. -/
theorem mul_coeff_one_sq : (1 + f) * coeff 1 σ ^ 2 = c * ((1 + f)⁻¹ * (f / (1 + f))) := by
  obtain ⟨τ, hτ⟩ : X ∣ σ := X_dvd_iff.2 hσ.constantCoeff_eq_zero
  have h1 : coeff 1 σ = constantCoeff τ := by
    rw [hτ, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  have h := congrArg (coeff (0 + 1)) hσ.ode
  rw [show C (1 + f) * σ * d⁄dX K σ = X * (C (1 + f) * τ * d⁄dX K σ) by rw [hτ]; ring,
    show C c * X * (C (1 + f)⁻¹ + σ) * (C (f / (1 + f)) - σ) =
      X * (C c * (C (1 + f)⁻¹ + σ) * (C (f / (1 + f)) - σ)) by ring,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply] at h
  have hd : constantCoeff (d⁄dX K σ) = coeff 1 σ := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp
  simp only [map_mul, map_add, map_sub, constantCoeff_C, hσ.constantCoeff_eq_zero, add_zero,
    sub_zero, hd, ← h1] at h
  linear_combination h

theorem scale_ne_zero : c ≠ 0 := fun h => by
  have h2 := hσ.mul_coeff_one_sq
  rw [h, zero_mul] at h2
  exact mul_ne_zero hσ.one_add_ne_zero (pow_ne_zero 2 hσ.coeff_one_ne_zero) h2

theorem point_ne_zero : constantCoeff (C (1 + f)⁻¹ + σ) ≠ 0 := by
  rw [map_add, constantCoeff_C, hσ.constantCoeff_eq_zero, add_zero]
  exact inv_ne_zero hσ.one_add_ne_zero

theorem complement_ne_zero : constantCoeff (C (f / (1 + f)) - σ) ≠ 0 := by
  rw [map_sub, constantCoeff_C, hσ.constantCoeff_eq_zero, sub_zero]
  exact div_ne_zero hσ.framing_ne_zero hσ.one_add_ne_zero

variable [Algebra K R]

/-- The power of exponent one of `s/s₀`. -/
theorem powerFamily_left_one :
    powerFamily (logDerivLeft f σ) (1 : R) =
      PowerSeries.map (algebraMap K R) (1 + C (1 + f) * σ) := by
  refine powerFamily_one (by simp [hσ.constantCoeff_eq_zero]) ?_
  have e : 1 + C (1 + f) * σ = C (1 + f) * (C (1 + f)⁻¹ + σ) := by
    rw [mul_add, ← map_mul, mul_inv_cancel₀ hσ.one_add_ne_zero, map_one]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, derivative_C, smul_zero,
    add_zero, smul_eq_mul, e, logDerivLeft]
  calc C (1 + f) * d⁄dX K σ
      = d⁄dX K σ * ((C (1 + f)⁻¹ + σ)⁻¹ * (C (1 + f)⁻¹ + σ)) * C (1 + f) := by
        rw [PowerSeries.inv_mul_cancel _ hσ.point_ne_zero, mul_one, mul_comm]
    _ = _ := by ring

/-- The power of exponent one of `(1-s)/(1-s₀)`. -/
theorem powerFamily_right_one :
    powerFamily (logDerivRight f σ) (1 : R) =
      PowerSeries.map (algebraMap K R) (1 - C ((1 + f) / f) * σ) := by
  refine powerFamily_one (by simp [hσ.constantCoeff_eq_zero]) ?_
  have hf := hσ.framing_ne_zero
  have hf1 := hσ.one_add_ne_zero
  have e : 1 - C ((1 + f) / f) * σ = C ((1 + f) / f) * (C (f / (1 + f)) - σ) := by
    rw [mul_sub, ← map_mul, show (1 + f) / f * (f / (1 + f)) = 1 by field_simp, map_one]
  rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz, derivative_C, smul_zero,
    add_zero, smul_eq_mul, e, logDerivRight]
  calc -(C ((1 + f) / f) * d⁄dX K σ)
      = -(d⁄dX K σ * ((C (f / (1 + f)) - σ)⁻¹ * (C (f / (1 + f)) - σ))) * C ((1 + f) / f) := by
        rw [PowerSeries.inv_mul_cancel _ hσ.complement_ne_zero, mul_one]
        ring
    _ = _ := by ring

/-- `f s₀ (s/s₀) - (1-s₀) ((1-s)/(1-s₀)) = (1+f) σ`. -/
theorem left_one_sub_right_one :
    C (algebraMap K R (f / (1 + f))) *
        (powerFamily (logDerivLeft f σ) 1 - powerFamily (logDerivRight f σ) 1) =
      PowerSeries.map (algebraMap K R) (C (1 + f) * σ) := by
  have hf := hσ.framing_ne_zero
  have hf1 := hσ.one_add_ne_zero
  rw [hσ.powerFamily_left_one, hσ.powerFamily_right_one, ← map_C (algebraMap K R), ← map_sub,
    ← map_mul]
  congr 1
  rw [show (1 + C (1 + f) * σ - (1 - C ((1 + f) / f) * σ)) = (C (1 + f) + C ((1 + f) / f)) * σ by
    ring, ← map_add, ← mul_assoc, ← map_mul]
  congr 2
  field_simp
  ring

/-- `s + (1 - s) = 1` for the transforms. -/
theorem framedTransform_partition (a b : R) :
    framedTransform f c σ (a + 1) b + C (algebraMap K R f) * framedTransform f c σ a (b + 1) =
      C (algebraMap K R (1 + f)) * framedTransform f c σ a b := by
  have h1 : powerFamily (logDerivLeft f σ) (1 : R) +
      C (algebraMap K R f) * powerFamily (logDerivRight f σ) 1 = C (algebraMap K R (1 + f)) := by
    rw [hσ.powerFamily_left_one, hσ.powerFamily_right_one, ← map_C (algebraMap K R),
      ← map_C (algebraMap K R), ← map_mul, ← map_add]
    congr 1
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul,
      show f * ((1 + f) / f) = 1 + f by field_simp [hσ.framing_ne_zero], map_add C, map_one C]
    ring
  simp only [framedTransform, ← gauss_C_mul, ← map_add (gauss (algebraMap K R c⁻¹))]
  congr 1
  rw [← h1]
  simp only [framedDifferential, powerFamily_add]
  ring

/-- The ordinary differential equation of the coordinate over the algebra. -/
theorem scale_mul_X_mul_one_mul_one :
    C (algebraMap K R (c * ((1 + f)⁻¹ * (f / (1 + f))))) * X *
        (powerFamily (logDerivLeft f σ) 1 * powerFamily (logDerivRight f σ) 1) =
      C (algebraMap K R (f / (1 + f))) *
        (powerFamily (logDerivLeft f σ) 1 - powerFamily (logDerivRight f σ) 1) *
        PowerSeries.map (algebraMap K R) (d⁄dX K σ) := by
  have hf := hσ.framing_ne_zero
  have hf1 := hσ.one_add_ne_zero
  rw [hσ.left_one_sub_right_one, hσ.powerFamily_left_one, hσ.powerFamily_right_one,
    ← map_mul (PowerSeries.map (algebraMap K R)),
    ← map_mul (PowerSeries.map (algebraMap K R)), hσ.ode, ← map_C (algebraMap K R),
    ← map_X (algebraMap K R), ← map_mul, ← map_mul]
  congr 1
  have e1 : C (1 + f)⁻¹ * (1 + C (1 + f) * σ) = C (1 + f)⁻¹ + σ := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hf1, map_one, one_mul]
  have e2 : C (f / (1 + f)) * (1 - C ((1 + f) / f) * σ) = C (f / (1 + f)) - σ := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul,
      show f / (1 + f) * ((1 + f) / f) = 1 by field_simp, map_one, one_mul]
  rw [← e1, ← e2, map_mul, map_mul]
  ring

/-- Integration by parts for the transforms. -/
theorem framedTransform_by_parts (a b : R) :
    C (algebraMap K R f) * (framedTransform f c σ (a + 1) b - framedTransform f c σ a (b + 1)) =
      X * (C ((a + 1) * algebraMap K R f) * framedTransform f c σ a (b + 1) -
        C (b + 1) * framedTransform f c σ (a + 1) b) := by
  set φ := algebraMap K R
  have hf := hσ.framing_ne_zero
  have hf1 := hσ.one_add_ne_zero
  set Pl := PowerSeries.map φ (logDerivLeft f σ)
  set Pr := PowerSeries.map φ (logDerivRight f σ)
  set D := PowerSeries.map φ (d⁄dX K σ)
  set g := powerFamily (logDerivLeft f σ) (a + 1) * powerFamily (logDerivRight f σ) (b + 1)
  have hl : Pl * powerFamily (logDerivLeft f σ) (1 : R) = C (φ (1 + f)) * D := by
    rw [hσ.powerFamily_left_one, ← map_C φ, ← map_mul, ← map_mul]
    congr 1
    have e : 1 + C (1 + f) * σ = C (1 + f) * (C (1 + f)⁻¹ + σ) := by
      rw [mul_add, ← map_mul, mul_inv_cancel₀ hf1, map_one]
    rw [e, logDerivLeft]
    calc _ = C (1 + f) * d⁄dX K σ * ((C (1 + f)⁻¹ + σ)⁻¹ * (C (1 + f)⁻¹ + σ)) := by ring
      _ = _ := by rw [PowerSeries.inv_mul_cancel _ hσ.point_ne_zero, mul_one]
  have hr : Pr * powerFamily (logDerivRight f σ) (1 : R) = -(C (φ ((1 + f) / f)) * D) := by
    rw [hσ.powerFamily_right_one, ← map_C φ, ← map_mul, ← map_mul, ← map_neg]
    congr 1
    have e : 1 - C ((1 + f) / f) * σ = C ((1 + f) / f) * (C (f / (1 + f)) - σ) := by
      rw [mul_sub, ← map_mul, show (1 + f) / f * (f / (1 + f)) = 1 by field_simp, map_one]
    rw [e, logDerivRight]
    calc _ = -(C ((1 + f) / f) * d⁄dX K σ *
          ((C (f / (1 + f)) - σ)⁻¹ * (C (f / (1 + f)) - σ))) := by ring
      _ = _ := by rw [PowerSeries.inv_mul_cancel _ hσ.complement_ne_zero, mul_one]
  have hXg : C (φ c * φ (1 + f)⁻¹) * (X * g) =
      framedDifferential f σ (a + 1) b - framedDifferential f σ a (b + 1) := by
    refine (IsUnit.map (C : R →+* R⟦X⟧) ((isUnit_iff_ne_zero.2
      (div_ne_zero hf hf1)).map φ)).mul_left_cancel ?_
    have h := hσ.scale_mul_X_mul_one_mul_one (R := R)
    simp only [g, framedDifferential, powerFamily_add, map_mul] at h ⊢
    linear_combination
      powerFamily (logDerivLeft f σ) a * powerFamily (logDerivRight f σ) b * h
  have hdg : C (φ f * φ (1 + f)⁻¹) * d⁄dX R g =
      C ((a + 1) * φ f) * framedDifferential f σ a (b + 1) -
        C (b + 1) * framedDifferential f σ (a + 1) b := by
    have h2 : φ f * φ (1 + f)⁻¹ * φ (1 + f) = φ f := by
      rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hf1, mul_one]
    have h3 : φ f * φ (1 + f)⁻¹ * φ ((1 + f) / f) = 1 := by
      rw [← map_mul, ← map_mul, show f * (1 + f)⁻¹ * ((1 + f) / f) = 1 by field_simp, map_one]
    have h2' := congrArg (C (R := R)) h2
    have h3' := congrArg (C (R := R)) h3
    simp only [g, Derivation.leibniz, smul_eq_mul, derivative_powerFamily, framedDifferential,
      powerFamily_add]
    simp only [map_mul, map_one, map_add] at h2' h3' hl ⊢
    linear_combination
      (C (φ f) * C (φ (1 + f)⁻¹) * (C a + 1) * powerFamily (logDerivLeft f σ) a *
          powerFamily (logDerivRight f σ) b * powerFamily (logDerivRight f σ) 1) * hl +
        (C (φ f) * C (φ (1 + f)⁻¹) * (C b + 1) * powerFamily (logDerivLeft f σ) a *
          powerFamily (logDerivLeft f σ) 1 * powerFamily (logDerivRight f σ) b) * hr +
        ((C a + 1) * powerFamily (logDerivLeft f σ) a * powerFamily (logDerivRight f σ) b *
          powerFamily (logDerivRight f σ) 1 * D) * h2' -
        ((C b + 1) * powerFamily (logDerivLeft f σ) a * powerFamily (logDerivLeft f σ) 1 *
          powerFamily (logDerivRight f σ) b * D) * h3'
  have hg := gauss_X_mul (φ c⁻¹) g
  have hcv : φ c * φ c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hσ.scale_ne_zero, map_one]
  have hcv' : C (φ c) * C (φ c⁻¹) = (1 : R⟦X⟧) := by rw [← map_mul, hcv, map_one]
  have e1 := congrArg (gauss (φ c⁻¹)) hXg
  have e2 := congrArg (gauss (φ c⁻¹)) hdg
  simp only [map_sub, gauss_C_mul] at e1 e2
  simp only [map_mul] at e1 e2
  simp only [framedTransform, map_mul]
  linear_combination -C (φ f) * e1 + C (φ f) * C (φ c) * C (φ (1 + f)⁻¹) * hg + X * e2 +
    C (φ f) * C (φ (1 + f)⁻¹) * X * gauss (φ c⁻¹) (d⁄dX R g) * hcv'

/-- The transforms differ by a rational factor: the first step. -/
theorem framedTransform_parts_mul (a b : R) :
    (C (algebraMap K R f) + C (b + 1) * X) * framedTransform f c σ (a + 1) b =
      C (algebraMap K R f) * (1 + C (a + 1) * X) * framedTransform f c σ a (b + 1) := by
  have h := hσ.framedTransform_by_parts a b
  rw [map_mul] at h
  linear_combination h

/-- **The recursion in `a`.** -/
theorem framedTransform_succ_left (a b : R) :
    framedTransform f c σ (a + 1) b *
        (1 + C ((a + b + 2) * algebraMap K R (1 + f)⁻¹) * X) =
      framedTransform f c σ a b * (1 + C (a + 1) * X) := by
  refine (IsUnit.map (C : R →+* R⟦X⟧) ((isUnit_iff_ne_zero.2 hσ.one_add_ne_zero).map
    (algebraMap K R))).mul_left_cancel ?_
  have h1 := hσ.framedTransform_partition a b
  have h2 := hσ.framedTransform_parts_mul a b
  have h3 : C (algebraMap K R (1 + f)) * C (algebraMap K R (1 + f)⁻¹) = (1 : R⟦X⟧) := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hσ.one_add_ne_zero, map_one, map_one]
  have h4 : C (algebraMap K R (1 + f)) = (1 + C (algebraMap K R f) : R⟦X⟧) := by simp
  simp only [map_add, map_mul, map_one, map_ofNat] at h2 ⊢
  simp only [map_add, map_one] at h1 h3 h4
  linear_combination (1 + (C a + 1) * X) * h1 + h2 +
    framedTransform f c σ (a + 1) b * X * (C a + C b + 2) * h3

/-- **The recursion in `b`.** -/
theorem framedTransform_succ_right (a b : R) :
    framedTransform f c σ a (b + 1) *
        (1 + C ((a + b + 2) * algebraMap K R (1 + f)⁻¹) * X) =
      framedTransform f c σ a b * (1 + C ((b + 1) * algebraMap K R f⁻¹) * X) := by
  refine (IsUnit.map (C : R →+* R⟦X⟧) ((isUnit_iff_ne_zero.2
    (mul_ne_zero hσ.framing_ne_zero hσ.one_add_ne_zero)).map (algebraMap K R))).mul_left_cancel ?_
  have h1 := hσ.framedTransform_partition a b
  have h2 := hσ.framedTransform_parts_mul a b
  have h3 : C (algebraMap K R (1 + f)) * C (algebraMap K R (1 + f)⁻¹) = (1 : R⟦X⟧) := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hσ.one_add_ne_zero, map_one, map_one]
  have h4 : C (algebraMap K R f) * C (algebraMap K R f⁻¹) = (1 : R⟦X⟧) := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hσ.framing_ne_zero, map_one, map_one]
  simp only [map_add, map_mul, map_one, map_ofNat] at h1 h2 h3 ⊢
  linear_combination (C (algebraMap K R f) + (C b + 1) * X) * h1 - h2 +
    framedTransform f c σ a (b + 1) * X * (C a + C b + 2) * C (algebraMap K R f) * h3 -
    framedTransform f c σ a b * X * (C b + 1) * (1 + C (algebraMap K R f)) * h4

/-- **The shift of `z`.** -/
theorem framedTransform_shift (a b : R) :
    (framedTransform f c σ a b).subst (shiftVar : R⟦X⟧) *
        onePlusPow (algebraMap ℚ R (-1 / 2)) =
      framedTransform f c σ (a + 1) (b + algebraMap K R f) := by
  have hf := hσ.framing_ne_zero
  have hf1 := hσ.one_add_ne_zero
  rw [framedTransform, ← gauss_mul_gaussian
    (show algebraMap K R c⁻¹ * algebraMap K R c = 1 by
      rw [← map_mul, inv_mul_cancel₀ hσ.scale_ne_zero, map_one]), framedTransform]
  congr 1
  have hP : logDerivLeft f σ + C f * logDerivRight f σ = -(C c * X) := by
    have hu := PowerSeries.inv_mul_cancel _ hσ.point_ne_zero
    have hw := PowerSeries.inv_mul_cancel _ hσ.complement_ne_zero
    have hone : C (f / (1 + f)) - C f * C (1 + f)⁻¹ = (0 : K⟦X⟧) := by
      rw [← map_mul, ← map_sub, div_eq_mul_inv, sub_self, map_zero]
    have h4 : C (1 + f) = (1 + C f : K⟦X⟧) := by simp
    have hode := hσ.ode
    rw [logDerivLeft, logDerivRight]
    rw [h4] at hode
    set u := C (1 + f)⁻¹ + σ with hu'
    set w := C (f / (1 + f)) - σ with hw'
    linear_combination d⁄dX K σ * u⁻¹ * w⁻¹ * (hw' - C f * hu') -
      u⁻¹ * w⁻¹ * hode + d⁄dX K σ * u⁻¹ * w⁻¹ * hone -
      d⁄dX K σ * u⁻¹ * hw + d⁄dX K σ * C f * w⁻¹ * hu +
      (-C c * X * w * w⁻¹) * hu + (-C c * X) * hw
  have hgauss : gaussian (algebraMap K R c) = powerFamily (logDerivLeft f σ) (1 : R) *
      powerFamily (logDerivRight f σ) (algebraMap K R f) := by
    refine (eq_completeSeries (by simp) ?_).symm
    have h2 : powerSumSeries (fun k : ℕ => if k = 2 then -algebraMap K R c else 0) =
        -(C (algebraMap K R c) * X) := by
      ext n
      rcases n with _ | _ | n <;> simp [powerSumSeries]
    have h3 := congrArg (PowerSeries.map (algebraMap K R)) hP
    rw [map_add, map_mul, map_neg, map_mul, map_C, map_C, map_X] at h3
    rw [h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_powerFamily,
      derivative_powerFamily, map_one, one_mul, ← h3]
    ring
  rw [hgauss, framedDifferential, framedDifferential, powerFamily_add, powerFamily_add]
  ring

end IsFramedCoordinate

end TopologicalRecursion.Local
