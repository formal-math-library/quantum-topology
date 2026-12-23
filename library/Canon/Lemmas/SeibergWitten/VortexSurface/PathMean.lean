/-
Norms in mean square on the product of the line with a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Norms in mean square on the product

The norms in mean square of test fields on the product of the line with a closed framed
three-manifold obey the inequalities of Cauchy-Schwarz and Minkowski.

## Main results

* `SeibergWitten.VortexSurface.IsTestField.integral_norm_mul_norm_le`: Cauchy-Schwarz.
* `SeibergWitten.VortexSurface.IsTestField.pathMean_le_add`: Minkowski.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {W : Type*} [NormedAddCommGroup W] {W' : Type*} [NormedAddCommGroup W']
  {W'' : Type*} [NormedAddCommGroup W''] {Ω : Set (ℝ × Y)}

theorem pathMean_nonneg (f : ℝ → Y → W) : 0 ≤ pathMean e f :=
  Real.sqrt_nonneg _

/-- The square of the norm. -/
theorem pathMean_sq (f : ℝ → Y → W) :
    pathMean e f ^ 2 = ∫ p : ℝ × Y, ‖f p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

variable [NormedSpace ℝ W] [NormedSpace ℝ W'] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- The square of the length of a test field, with a continuous weight. -/
theorem IsTestField.integrable_mul_norm_sq {f : ℝ → Y → W} (hf : IsTestField Ω f) {h : ℝ × Y → ℝ}
    (hh : Continuous h) :
    Integrable (fun p : ℝ × Y => h p * ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  exact (hh.mul (hf.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    (hf.2.1.mono fun p hp h0 => hp (by simp [show f p.1 p.2 = 0 from h0]))

/-- The square of the length of a test field. -/
theorem IsTestField.integrable_norm_sq {f : ℝ → Y → W} (hf : IsTestField Ω f) :
    Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) := by
  simpa using hf.integrable_mul_norm_sq he (continuous_const (y := (1 : ℝ)))

omit [NormedSpace ℝ W'] in
/-- Products of the lengths of a test field and a continuous function. -/
theorem IsTestField.integrable_norm_mul_norm {f : ℝ → Y → W} {g : ℝ → Y → W'}
    (hf : IsTestField Ω f) (hg : Continuous fun p : ℝ × Y => g p.1 p.2) :
    Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ * ‖g p.1 p.2‖) (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  exact (hf.1.continuous.norm.mul hg.norm).integrable_of_hasCompactSupport
    (hf.2.1.mono fun p hp h0 => hp (by simp [show f p.1 p.2 = 0 from h0]))

/-- **The inequality of Cauchy-Schwarz.** -/
theorem IsTestField.integral_norm_mul_norm_le {f : ℝ → Y → W} {g : ℝ → Y → W'}
    (hf : IsTestField Ω f) (hg : IsTestField Ω g) :
    ∫ p : ℝ × Y, ‖f p.1 p.2‖ * ‖g p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤
      pathMean e f * pathMean e g := by
  have h1 := hf.integrable_norm_mul_norm he hg.1.continuous
  set I := ∫ p : ℝ × Y, ‖f p.1 p.2‖ * ‖g p.1 p.2‖ ∂(volume.prod (frameVolume e))
  have h2 (x : ℝ) : 0 ≤ pathMean e f ^ 2 * (x * x) + -(2 * I) * x + pathMean e g ^ 2 := by
    have h3 : 2 * x * I ≤ x ^ 2 * pathMean e f ^ 2 + pathMean e g ^ 2 := by
      rw [pathMean_sq, pathMean_sq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hf.integrable_norm_sq he).const_mul _) (hg.integrable_norm_sq he)]
      refine integral_mono (h1.const_mul _) (((hf.integrable_norm_sq he).const_mul _).add
        (hg.integrable_norm_sq he)) fun p => ?_
      simp only
      nlinarith [sq_nonneg (x * ‖f p.1 p.2‖ - ‖g p.1 p.2‖)]
    linarith
  have h3 := discrim_le_zero h2
  rw [discrim] at h3
  exact le_of_sq_le_sq (by linarith [mul_pow (pathMean e f) (pathMean e g) 2])
    (mul_nonneg (pathMean_nonneg f) (pathMean_nonneg g))

/-- The inequality of Cauchy-Schwarz for a test field and its derivatives. -/
theorem IsTestField.integral_norm_mul_sum_le {f : ℝ → Y → W} (hf : IsTestField Ω f) :
    ∫ p : ℝ × Y, ‖f p.1 p.2‖ * ∑ l, ‖VortexSurface.pathDeriv e f p.1 p.2 (unit l)‖
      ∂(volume.prod (frameVolume e)) ≤
        pathMean e f * ∑ l, pathMean e fun t y => VortexSurface.pathDeriv e f t y (unit l) := by
  have h (l : Fin 4) := hf.integrable_norm_mul_norm he
    (g := fun t y => VortexSurface.pathDeriv e f t y (unit l))
      (hf.pathDeriv he (unit l)).1.continuous
  simp only [Finset.mul_sum]
  refine (integral_finsetSum _ fun l _ => h l).trans_le (Finset.sum_le_sum fun l _ => ?_)
  exact hf.integral_norm_mul_norm_le he (hf.pathDeriv he (unit l))

/-- **The inequality of Minkowski**, for functions that are not larger than a sum. -/
theorem IsTestField.pathMean_le_add {F : ℝ → Y → W''} {f : ℝ → Y → W} {g : ℝ → Y → W'} {b c : ℝ}
    (hf : IsTestField Ω f) (hg : IsTestField Ω g) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t y, ‖F t y‖ ≤ b * ‖f t y‖ + c * ‖g t y‖) :
    pathMean e F ≤ b * pathMean e f + c * pathMean e g := by
  refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg hb (pathMean_nonneg f))
    (mul_nonneg hc (pathMean_nonneg g)))
  have h1 := mul_le_mul_of_nonneg_left (hf.integral_norm_mul_norm_le he hg) (mul_nonneg hb hc)
  have i1 := (hf.integrable_norm_sq he).const_mul (b ^ 2)
  have i2 := (hg.integrable_norm_sq he).const_mul (c ^ 2)
  have i3 := (hf.integrable_norm_mul_norm he hg.1.continuous).const_mul (2 * (b * c))
  have h2 : pathMean e F ^ 2 ≤ ∫ p : ℝ × Y, (b ^ 2 * ‖f p.1 p.2‖ ^ 2 +
      2 * (b * c) * (‖f p.1 p.2‖ * ‖g p.1 p.2‖) + c ^ 2 * ‖g p.1 p.2‖ ^ 2)
        ∂(volume.prod (frameVolume e)) := by
    rw [pathMean_sq]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((i1.add i3).add i2)
      (ae_of_all _ fun p => ?_)
    refine (pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2).trans (le_of_eq ?_)
    simp only
    ring
  have h5 := (integral_add (i1.add i3) i2).trans (congrArg₂ (· + ·) ((integral_add i1 i3).trans
    (congrArg₂ _ (integral_const_mul _ _) (integral_const_mul _ _))) (integral_const_mul _ _))
  simp only [← pathMean_sq] at h5
  refine h2.trans (h5.le.trans ?_)
  linarith [add_sq (b * pathMean e f) (c * pathMean e g), mul_pow c (pathMean e g) 2,
    mul_pow b (pathMean e f) 2]

omit [NormedSpace ℝ W] in
/-- Functions with smaller values have smaller norm. -/
theorem pathMean_le_mul {f : ℝ → Y → W} {g : ℝ → Y → W'} {c : ℝ} (hc : 0 ≤ c)
    (hg : IsTestField Ω g) (h : ∀ t y, ‖f t y‖ ≤ c * ‖g t y‖) :
    pathMean e f ≤ c * pathMean e g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (pathMean_nonneg g))
  rw [mul_pow, pathMean_sq, pathMean_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hg.integrable_norm_sq he).const_mul _) (ae_of_all _ fun p => ?_)
  simp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2

end SeibergWitten.VortexSurface
