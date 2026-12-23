/-
The power maps of the unit circle as closed curves in the complex plane.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Power curves of the unit circle

The map `z ↦ z ^ n` of the unit circle, seen as a closed curve in the complex plane, runs `n`
times around the unit circle: counterclockwise for positive `n`, clockwise for negative `n`.  Its
periodic parametrisation is `t ↦ exp (i n t)`.  These curves serve as explicit smooth regular
closed curves in the plane.

## Main definitions and results

* `Manifold.circlePowerCurve n`: the curve `z ↦ z ^ n`.
* `Manifold.contMDiff_circlePowerCurve`: its periodic parametrisation is smooth.
* `Manifold.mfderiv_circlePowerCurve`: the derivative at time `s` of a parametrisation that
  starts at the point `z` is `n i (z exp (i s)) ^ n`.
* `Manifold.regular_circlePowerCurve`: the derivative vanishes nowhere if `n ≠ 0`.
* `Manifold.contMDiff_circlePowerCurve_inv`, `Manifold.regular_circlePowerCurve_inv`: the same
  for the clockwise parametrisation `t ↦ exp (-i n t)`.
* `Manifold.contMDiff_circleCoe`, `Manifold.regular_circleCoe` and their clockwise versions: the
  unit circle itself, parametrised by `t ↦ exp (i t)` or by `t ↦ exp (-i t)`.
-/

open scoped Manifold ContDiff

namespace Manifold

/-- The power maps of the unit circle, as closed curves in the complex plane: `z ↦ z ^ n` runs
`n` times around the unit circle, counterclockwise for positive `n`. -/
noncomputable def circlePowerCurve (n : ℤ) : Circle → ℂ := fun z => ((z ^ n : Circle) : ℂ)

/-- The value of a power curve is the power of the point, as a complex number. -/
theorem circlePowerCurve_apply (n : ℤ) (z : Circle) :
    circlePowerCurve n z = ((z ^ n : Circle) : ℂ) :=
  rfl

/-- A power curve has no zero. -/
theorem circlePowerCurve_ne_zero (n : ℤ) (z : Circle) : circlePowerCurve n z ≠ 0 :=
  Circle.coe_ne_zero _

/-- The power curve with exponent `n` run backwards is the power curve with exponent `-n`. -/
theorem circlePowerCurve_inv (n : ℤ) (z : Circle) :
    circlePowerCurve n z⁻¹ = circlePowerCurve (-n) z := by
  simp only [circlePowerCurve, inv_zpow, zpow_neg]

/-- The periodic parametrisation of a power curve, starting at the point `z`. -/
theorem circlePowerCurve_mul_exp (n : ℤ) (z : Circle) (t : ℝ) :
    circlePowerCurve n (z * Circle.exp t) =
      circlePowerCurve n z * Complex.exp ((n * t : ℝ) * Complex.I) := by
  have h : (Circle.exp t) ^ n = Circle.exp (n * t) := (Circle.exp_intCast_mul t n).symm
  simp only [circlePowerCurve, mul_zpow, Circle.coe_mul, h, Circle.coe_exp]

/-- The derivative of `t ↦ w exp (i n t)`. -/
theorem hasDerivAt_mul_cexp_int_mul (w : ℂ) (n : ℤ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => w * Complex.exp ((n * t : ℝ) * Complex.I))
      (w * (Complex.exp ((n * s : ℝ) * Complex.I) * (n * Complex.I))) s := by
  have h1 : HasDerivAt (fun t : ℝ => ((n * t : ℝ) : ℂ) * Complex.I) ((n : ℂ) * Complex.I) s := by
    have h0 : HasDerivAt (fun t : ℝ => ((n * t : ℝ) : ℂ)) (n : ℂ) s := by
      have : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) s := by
        simpa using (hasDerivAt_id s).const_mul (n : ℝ)
      simpa using this.ofReal_comp
    exact h0.mul_const Complex.I
  exact (h1.cexp).const_mul w

/-- The periodic parametrisation `t ↦ exp (i n t)` of a power curve is smooth. -/
theorem contMDiff_circlePowerCurve (n : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => circlePowerCurve n (Circle.exp t) := by
  rw [contMDiff_iff_contDiff]
  have h : (fun t : ℝ => circlePowerCurve n (Circle.exp t)) =
      fun t : ℝ => Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) := by
    funext t
    have h1 := circlePowerCurve_mul_exp n 1 t
    rw [one_mul] at h1
    rw [h1]
    simp [circlePowerCurve]
  rw [h]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp

/-- The derivative at time `s` of a function `f` that parametrises the power curve with exponent
`n` from the point `z` on, `f t = (z exp (i t)) ^ n`, is `n i (z exp (i s)) ^ n`. -/
theorem mfderiv_circlePowerCurve (n : ℤ) (z : Circle) (s : ℝ) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t = circlePowerCurve n (z * Circle.exp t)) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f s (1 : ℝ) =
      (n : ℂ) * Complex.I * circlePowerCurve n (z * Circle.exp s) := by
  have e : f = fun t : ℝ => circlePowerCurve n z * Complex.exp ((n * t : ℝ) * Complex.I) := by
    funext t
    rw [hf t]
    exact circlePowerCurve_mul_exp n z t
  have h : HasDerivAt f ((n : ℂ) * Complex.I * circlePowerCurve n (z * Circle.exp s)) s := by
    rw [circlePowerCurve_mul_exp n z s, e]
    convert hasDerivAt_mul_cexp_int_mul (circlePowerCurve n z) n s using 1
    ring
  have h2 : fderiv ℝ f s 1 = (n : ℂ) * Complex.I * circlePowerCurve n (z * Circle.exp s) := by
    rw [h.hasFDerivAt.fderiv]
    simp
  rw [mfderiv_eq_fderiv]
  exact h2

/-- A function `f` that parametrises the power curve with exponent `n ≠ 0`, `f t = exp (i t) ^ n`,
has nowhere vanishing derivative. -/
theorem mfderiv_ne_zero_of_eq_circlePowerCurve {n : ℤ} (hn : n ≠ 0) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t = circlePowerCurve n (Circle.exp t)) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f t ≠ 0 := by
  have h := mfderiv_circlePowerCurve n 1 t f (fun t => by rw [one_mul, hf t])
  have h1 : (n : ℂ) * Complex.I * circlePowerCurve n (1 * Circle.exp t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hn) Complex.I_ne_zero)
      (circlePowerCurve_ne_zero n _)
  intro h0
  rw [h0] at h
  exact h1 h.symm

/-- A function `f` that parametrises a power curve, `f t = exp (i t) ^ n`, is smooth. -/
theorem contMDiff_of_eq_circlePowerCurve (n : ℤ) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t = circlePowerCurve n (Circle.exp t)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ f := by
  have e : f = fun t : ℝ => circlePowerCurve n (Circle.exp t) := funext hf
  rw [e]
  exact contMDiff_circlePowerCurve n

/-- The power curves `z ↦ z ^ n` with `n ≠ 0` are regular: the derivative of the periodic
parametrisation vanishes nowhere. -/
theorem regular_circlePowerCurve {n : ℤ} (hn : n ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => circlePowerCurve n (Circle.exp t)) t ≠ 0 :=
  mfderiv_ne_zero_of_eq_circlePowerCurve hn _ (fun _ => rfl) t

/-- The clockwise parametrisation `t ↦ exp (-i n t)` of a power curve is smooth. -/
theorem contMDiff_circlePowerCurve_inv (n : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => circlePowerCurve n (Circle.exp t)⁻¹ :=
  contMDiff_of_eq_circlePowerCurve (-n) _ (fun _ => circlePowerCurve_inv n _)

/-- The derivative of the clockwise parametrisation of a power curve `z ↦ z ^ n` with `n ≠ 0`
vanishes nowhere. -/
theorem regular_circlePowerCurve_inv {n : ℤ} (hn : n ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => circlePowerCurve n (Circle.exp t)⁻¹) t ≠ 0 :=
  mfderiv_ne_zero_of_eq_circlePowerCurve (neg_ne_zero.2 hn) _
    (fun _ => circlePowerCurve_inv n _) t

/-! ### The unit circle itself -/

/-- The inclusion of the unit circle in the plane is the power curve with exponent `1`. -/
theorem circlePowerCurve_one (z : Circle) : circlePowerCurve 1 z = (z : ℂ) := by
  rw [circlePowerCurve_apply, zpow_one]

/-- The unit circle run through clockwise is the power curve with exponent `-1`. -/
theorem circlePowerCurve_neg_one (z : Circle) : circlePowerCurve (-1) z = ((z⁻¹ : Circle) : ℂ) := by
  rw [circlePowerCurve_apply, zpow_neg_one]

/-- The parametrisation `t ↦ exp (i t)` of the unit circle of the plane is smooth. -/
theorem contMDiff_circleCoe :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => ((Circle.exp t : Circle) : ℂ) :=
  contMDiff_of_eq_circlePowerCurve 1 _ (fun _ => (circlePowerCurve_one _).symm)

/-- The derivative of the parametrisation `t ↦ exp (i t)` of the unit circle vanishes nowhere. -/
theorem regular_circleCoe (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => ((Circle.exp t : Circle) : ℂ)) t ≠ 0 :=
  mfderiv_ne_zero_of_eq_circlePowerCurve one_ne_zero _ (fun _ => (circlePowerCurve_one _).symm) t

/-- The clockwise parametrisation `t ↦ exp (-i t)` of the unit circle of the plane is smooth. -/
theorem contMDiff_circleCoe_inv :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => (((Circle.exp t)⁻¹ : Circle) : ℂ) :=
  contMDiff_of_eq_circlePowerCurve (-1) _ (fun _ => (circlePowerCurve_neg_one _).symm)

/-- The derivative of the clockwise parametrisation `t ↦ exp (-i t)` of the unit circle vanishes
nowhere. -/
theorem regular_circleCoe_inv (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (((Circle.exp t)⁻¹ : Circle) : ℂ)) t ≠ 0 :=
  mfderiv_ne_zero_of_eq_circlePowerCurve (by decide) _
    (fun _ => (circlePowerCurve_neg_one _).symm) t

end Manifold
