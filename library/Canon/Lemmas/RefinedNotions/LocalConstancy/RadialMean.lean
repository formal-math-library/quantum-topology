/-
Weighted means of a function over the segments that start at a point.
-/
import Canon.Lemmas.Analysis.Hadamard

/-!
# Radial means

The mean of a function over the segment from `a` to `x` with the weight `τ ^ j`, and the two
formulas from which Poincaré's homotopy for differential forms is made: its derivative is the mean
of the derivative with one more power of `τ`, and the mean of the radial derivative is computed by
integration by parts.

## Main results

* `BVTheory.contDiff_radialMean`: the means of a smooth family are a smooth family.
* `BVTheory.fderiv_radialMean`: the derivative of a mean.
* `BVTheory.radialMean_zero_radial`, `BVTheory.radialMean_succ_radial`: means of radial derivatives.
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace BVTheory

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The mean of `f` over the segment from `a` to `x` with the weight `τ ^ j`. -/
def radialMean (j : ℕ) (a : V) (f : V → ℝ) (x : V) : ℝ :=
  ∫ τ in (0 : ℝ)..1, τ ^ j * f (a + τ • (x - a))

variable (j : ℕ) (a : V) {f g : V → ℝ}

/-- The means of a smooth family are a smooth family. -/
theorem contDiff_radialMean {Φ : P → V → ℝ} (h : ContDiff ℝ ∞ fun q : P × V => Φ q.1 q.2) :
    ContDiff ℝ ∞ fun q : P × V => radialMean j a (Φ q.1) q.2 :=
  contDiff_intervalIntegral_of_contDiff
    (ψ := fun (q : P × V) τ => τ ^ j * Φ q.1 (a + τ • (q.2 - a)))
    ((contDiff_snd.pow j).mul (h.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_const.add (contDiff_snd.smul ((contDiff_snd.comp contDiff_fst).sub
        contDiff_const))))))

/-- The mean of a smooth function is smooth. -/
theorem contDiff_radialMean' (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radialMean j a f) :=
  (contDiff_radialMean j a (Φ := fun _ : ℝ => f) (hf.comp contDiff_snd)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- A mean of a continuous function is an integral of a continuous function. -/
theorem intervalIntegrable_radialMean (hf : Continuous f) (x : V) :
    IntervalIntegrable (fun τ : ℝ => τ ^ j * f (a + τ • (x - a))) volume 0 1 :=
  ((continuous_id.pow j).mul (hf.comp (continuous_const.add
    (continuous_id.smul continuous_const)))).intervalIntegrable 0 1

/-- The means are additive. -/
theorem radialMean_add (hf : Continuous f) (hg : Continuous g) (x : V) :
    radialMean j a (fun y => f y + g y) x = radialMean j a f x + radialMean j a g x := by
  simp only [radialMean, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_radialMean j a hf x)
    (intervalIntegrable_radialMean j a hg x)

/-- The means commute with scalars. -/
theorem radialMean_const_mul (c : ℝ) (x : V) :
    radialMean j a (fun y => c * f y) x = c * radialMean j a f x := by
  simp only [radialMean, mul_left_comm _ c, intervalIntegral.integral_const_mul]

/-- The means commute with differences. -/
theorem radialMean_sub (hf : Continuous f) (hg : Continuous g) (x : V) :
    radialMean j a (fun y => f y - g y) x = radialMean j a f x - radialMean j a g x := by
  simp only [radialMean, mul_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_radialMean j a hf x)
    (intervalIntegrable_radialMean j a hg x)

/-- The mean of a function that vanishes on the segment. -/
theorem radialMean_eq_zero {x : V} (h : ∀ τ ∈ Icc (0 : ℝ) 1, f (a + τ • (x - a)) = 0) :
    radialMean j a f x = 0 := by
  rw [radialMean, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le zero_le_one] at hτ
  simp [h τ hτ]

/-- **The derivative of a mean** is the mean of the derivative, with one more power. -/
theorem fderiv_radialMean (hf : ContDiff ℝ ∞ f) (x v : V) :
    fderiv ℝ (radialMean j a f) x v = radialMean (j + 1) a (fun y => fderiv ℝ f y v) x := by
  have hd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    (hf.differentiable (by simp) y).hasFDerivAt
  have hc : Continuous fun y => fderiv ℝ f y := hf.continuous_fderiv (by simp)
  have key := hasFDerivWithinAt_intervalIntegral_of_convex (K := (univ : Set V))
    (ψ := fun y (τ : ℝ) => τ ^ j * f (a + τ • (y - a)))
    (D := fun y (τ : ℝ) => τ ^ (j + 1) • fderiv ℝ f (a + τ • (y - a))) convex_univ
    (fun y _ => (((continuous_id.pow j).mul (hf.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const)))).continuousOn))
    (fun y _ τ _ => by
      have h1 : HasFDerivAt (fun y => a + τ • (y - a)) (τ • ContinuousLinearMap.id ℝ V) y :=
        (((hasFDerivAt_id y).sub_const a).const_smul τ).const_add a
      have h2 := ((hd (a + τ • (y - a))).comp y h1).const_mul (τ ^ j)
      refine (h2.congr_fderiv ?_).hasFDerivWithinAt
      ext v
      simp [pow_succ, mul_assoc])
    (((continuous_snd.pow (j + 1)).smul (hc.comp (continuous_const.add
      (continuous_snd.smul (continuous_fst.sub continuous_const))))).continuousOn) (mem_univ x)
  rw [hasFDerivWithinAt_univ] at key
  have hi : IntervalIntegrable
      (fun τ : ℝ => τ ^ (j + 1) • fderiv ℝ f (a + τ • (x - a))) volume 0 1 :=
    ((continuous_id.pow (j + 1)).smul (hc.comp (continuous_const.add
      (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  rw [show radialMean j a f = fun y => ∫ τ in (0 : ℝ)..1, τ ^ j * f (a + τ • (y - a)) from rfl,
    key.fderiv, ContinuousLinearMap.intervalIntegral_apply hi]
  simp [radialMean]

/-- The derivative of a function along the segment. -/
theorem hasDerivAt_comp_segment (hf : ContDiff ℝ ∞ f) (x : V) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => f (a + τ • (x - a))) (fderiv ℝ f (a + τ • (x - a)) (x - a)) τ :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
    (by simpa using ((hasDerivAt_id τ).smul_const (x - a)).const_add a)

/-- The mean of the radial derivative, without weight. -/
theorem radialMean_zero_radial (hf : ContDiff ℝ ∞ f) (x : V) :
    radialMean 0 a (fun y => fderiv ℝ f y (x - a)) x = f x - f a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun τ _ => hasDerivAt_comp_segment a hf x τ)
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_const.add
      (continuous_id.smul continuous_const)) |>.intervalIntegrable 0 1)
  simpa [radialMean] using h

/-- The mean of the radial derivative with a weight, by integration by parts. -/
theorem radialMean_succ_radial (hf : ContDiff ℝ ∞ f) (x : V) :
    (j + 1) * radialMean j a f x + radialMean (j + 1) a (fun y => fderiv ℝ f y (x - a)) x =
      f x := by
  have hc : Continuous fun y => fderiv ℝ f y (x - a) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun τ _ => (hasDerivAt_pow (j + 1) τ).mul (hasDerivAt_comp_segment a hf x τ))
    ((((intervalIntegrable_radialMean j a hf.continuous x).const_mul (j + 1 : ℝ)).add
      (intervalIntegrable_radialMean (j + 1) a hc x)).congr fun τ _ => by simp [mul_assoc])
  rw [radialMean, radialMean, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((intervalIntegrable_radialMean j a hf.continuous x).const_mul _)
    (intervalIntegrable_radialMean (j + 1) a hc x)]
  simpa [mul_assoc] using h

end BVTheory
