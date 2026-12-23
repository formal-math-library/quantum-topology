/-
Rules for the norms of paths of functions on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Parity
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Norms of paths of functions

The norms with exponents two and four on the product `ℝ × Y` are norms of Lebesgue spaces. We write
down the rules for continuous functions with compact support.

## Main definition

* `SeibergWitten.VortexSurface.IsCompactPath`: continuous functions with compact support.

## Main results

They are in the namespace `SeibergWitten.VortexSurface.IsCompactPath`.

* `pathMean_eq_lpNorm`, `windowFour_eq_lpNorm`, `pathFour_eq_lpNorm`: norms of Lebesgue spaces.
* `pathMean_sum_le`, `pathFour_sum_le`: the inequality of Minkowski.
* `pathMean_le_mul`, `pathFour_le_mul`: functions that are bounded by another one.
* `integral_norm_mul_norm_le`: the inequality of Cauchy and Schwarz.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F]

/-- A continuous path of functions with compact support. -/
def IsCompactPath (f : ℝ → Y → E) : Prop :=
  Continuous (fun p : ℝ × Y => f p.1 p.2) ∧ HasCompactSupport fun p : ℝ × Y => f p.1 p.2

theorem IsTestField.isCompactPath [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [NormedSpace ℝ E]
    {Ω : Set (ℝ × Y)} {f : ℝ → Y → E} (hf : IsTestField Ω f) : IsCompactPath f :=
  ⟨hf.1.continuous, hf.2.1⟩

namespace IsCompactPath

variable {f g : ℝ → Y → E}

/-- Continuous functions with smaller support. -/
theorem of_eq_zero (hf : IsCompactPath f) {g : ℝ → Y → F}
    (hg : Continuous fun p : ℝ × Y => g p.1 p.2) (h : ∀ t y, f t y = 0 → g t y = 0) :
    IsCompactPath g :=
  ⟨hg, hf.2.mono fun p hp h0 => hp (h p.1 p.2 h0)⟩

theorem add (hf : IsCompactPath f) (hg : IsCompactPath g) :
    IsCompactPath fun t y => f t y + g t y := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem sub (hf : IsCompactPath f) (hg : IsCompactPath g) :
    IsCompactPath fun t y => f t y - g t y := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem sum {ι : Type*} {f : ι → ℝ → Y → E} (s : Finset ι) (hf : ∀ i ∈ s, IsCompactPath (f i)) :
    IsCompactPath fun t y => ∑ i ∈ s, f i t y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, HasCompactSupport.zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- Continuous functions with compact support belong to the spaces of Lebesgue. -/
theorem memLp (hf : IsCompactPath f) (p : ℝ≥0∞) :
    MemLp (fun p : ℝ × Y => f p.1 p.2) p (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  exact hf.1.memLp_of_hasCompactSupport hf.2

theorem pathMean_eq_lpNorm (hf : IsCompactPath f) :
    pathMean e f = lpNorm (fun p : ℝ × Y => f p.1 p.2) 2 (volume.prod (frameVolume e)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hf.memLp he 2).aestronglyMeasurable, pathMean, Real.sqrt_eq_rpow]
  norm_num

theorem windowFour_eq_lpNorm (hf : IsCompactPath f) (s : ℝ) :
    windowFour e f s = lpNorm (fun p : ℝ × Y => f p.1 p.2) 4
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal four_ne_zero ENNReal.ofNat_ne_top
    ((hf.memLp he 4).restrict _).aestronglyMeasurable, windowFour, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun p => by positivity)]
  norm_num

/-- The norms on intervals are a continuous function of the interval, with compact support. -/
theorem continuous_windowFour (hf : IsCompactPath f) :
    Continuous (windowFour e f) ∧ HasCompactSupport (windowFour e f) := by
  have := isFiniteMeasure_frameVolume he
  have h1 : Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 4) (volume.prod (frameVolume e)) :=
    (hf.1.norm.pow 4).integrable_of_hasCompactSupport
      (hf.2.mono fun p hp h0 => hp (by simp [show f p.1 p.2 = 0 from h0]))
  have h2 := h1.integral_prod_left
  constructor
  · have h3 (s : ℝ) : ∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, ‖f p.1 p.2‖ ^ 4
        ∂(volume.prod (frameVolume e)) = (∫ t in 0..s + 1, ∫ y, ‖f t y‖ ^ 4 ∂(frameVolume e)) -
          ∫ t in 0..s, ∫ y, ‖f t y‖ ^ 4 ∂(frameVolume e) := by
      rw [setIntegral_prod _ h1.integrableOn, Measure.restrict_univ, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      exact (intervalIntegral.integral_interval_sub_left h2.intervalIntegrable
        h2.intervalIntegrable).symm
    have h4 := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => h2.intervalIntegrable (a := a) (b := b)) 0
    have h5 : windowFour e f = _ := funext fun s => congrArg (fun x => √√x) (h3 s)
    rw [h5]
    exact ((h4.comp (continuous_id.add_const 1)).sub h4).sqrt.sqrt
  · refine HasCompactSupport.intro
      ((hf.2.isCompact.image continuous_fst).add (isCompact_Icc (a := (-1 : ℝ)) (b := 0)))
      fun s hs => ?_
    have h3 : ∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, ‖f p.1 p.2‖ ^ 4
        ∂(volume.prod (frameVolume e)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
      by_contra h4
      refine hs (Set.mem_add.2 ⟨p.1, ⟨p, subset_tsupport _ fun h5 => h4 ?_, rfl⟩, s - p.1, ?_,
        by ring⟩)
      · rw [show f p.1 p.2 = 0 from h5]
        simp
      · exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    rw [windowFour, h3, Real.sqrt_zero, Real.sqrt_zero]

theorem pathFour_eq_lpNorm (hf : IsCompactPath f) :
    pathFour e f = lpNorm (windowFour e f) 2 volume := by
  obtain ⟨h1, h2⟩ := hf.continuous_windowFour he
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    h1.aestronglyMeasurable, pathFour, Real.sqrt_eq_rpow]
  norm_num

/-! ### The inequality of Minkowski -/

theorem pathMean_add_le (hf : IsCompactPath f) (hg : IsCompactPath g) :
    pathMean e (fun t y => f t y + g t y) ≤ pathMean e f + pathMean e g := by
  rw [hf.pathMean_eq_lpNorm he, hg.pathMean_eq_lpNorm he, (hf.add hg).pathMean_eq_lpNorm he]
  exact lpNorm_add_le (hf.memLp he 2) one_le_two

theorem pathMean_sum_le {ι : Type*} {f : ι → ℝ → Y → E} (s : Finset ι)
    (hf : ∀ i ∈ s, IsCompactPath (f i)) :
    pathMean e (fun t y => ∑ i ∈ s, f i t y) ≤ ∑ i ∈ s, pathMean e (f i) := by
  rw [(sum s hf).pathMean_eq_lpNorm he,
    Finset.sum_congr rfl fun i hi => (hf i hi).pathMean_eq_lpNorm he]
  refine Eq.trans_le ?_ (lpNorm_sum_le (fun i hi => (hf i hi).memLp he 2) one_le_two)
  exact congrArg (lpNorm · 2 _) (funext fun p => by simp)

theorem windowFour_add_le (hf : IsCompactPath f) (hg : IsCompactPath g) (s : ℝ) :
    windowFour e (fun t y => f t y + g t y) s ≤ windowFour e f s + windowFour e g s := by
  rw [hf.windowFour_eq_lpNorm he, hg.windowFour_eq_lpNorm he, (hf.add hg).windowFour_eq_lpNorm he]
  exact lpNorm_add_le ((hf.memLp he 4).restrict _) (by norm_num)

theorem pathFour_add_le (hf : IsCompactPath f) (hg : IsCompactPath g) :
    pathFour e (fun t y => f t y + g t y) ≤ pathFour e f + pathFour e g := by
  rw [hf.pathFour_eq_lpNorm he, hg.pathFour_eq_lpNorm he, (hf.add hg).pathFour_eq_lpNorm he]
  obtain ⟨h1, h2⟩ := hf.continuous_windowFour he
  obtain ⟨h3, h4⟩ := hg.continuous_windowFour he
  have h5 : MemLp (windowFour e f) 2 volume := h1.memLp_of_hasCompactSupport h2
  refine (lpNorm_mono_real (h5.add (h3.memLp_of_hasCompactSupport h4)) fun s => ?_).trans
    (lpNorm_add_le h5 one_le_two)
  exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hf.windowFour_add_le he hg s)

theorem pathFour_sum_le {ι : Type*} {f : ι → ℝ → Y → E} (s : Finset ι)
    (hf : ∀ i ∈ s, IsCompactPath (f i)) :
    pathFour e (fun t y => ∑ i ∈ s, f i t y) ≤ ∑ i ∈ s, pathFour e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pathFour, windowFour]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact ((hf i (Finset.mem_insert_self i s)).pathFour_add_le he (sum s h1)).trans
      (add_le_add_right (ih h1) _)

/-! ### Functions that are bounded by another one -/

theorem pathMean_le_mul {g : ℝ → Y → F} (hg : IsCompactPath g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t y, ‖f t y‖ ≤ c * ‖g t y‖) : pathMean e f ≤ c * pathMean e g := by
  rw [pathMean, pathMean, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun p => by positivity)
    ((hg.memLp he 2).integrable_norm_pow two_ne_zero |>.const_mul _) (.of_forall fun p => ?_))
  exact (pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2).trans_eq (mul_pow _ _ _)

theorem windowFour_le_mul {g : ℝ → Y → F} (hg : IsCompactPath g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t y, ‖f t y‖ ≤ c * ‖g t y‖) (s : ℝ) : windowFour e f s ≤ c * windowFour e g s := by
  have h1 : c = √√(c ^ 4) := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c), Real.sqrt_sq hc]
  rw [windowFour, windowFour, h1, ← Real.sqrt_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (by positivity), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (.of_forall fun p => by positivity) ((((hg.memLp he 4).restrict _).integrable_norm_pow
    four_ne_zero).const_mul _) (.of_forall fun p => ?_)))
  exact (pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 4).trans_eq (mul_pow _ _ _)

theorem pathFour_le_mul {g : ℝ → Y → F} (hg : IsCompactPath g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t y, ‖f t y‖ ≤ c * ‖g t y‖) : pathFour e f ≤ c * pathFour e g := by
  obtain ⟨h1, h2⟩ := hg.continuous_windowFour he
  rw [pathFour, pathFour, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun s => sq_nonneg _)
    (((h1.pow 2).integrable_of_hasCompactSupport (h2.comp_left (zero_pow two_ne_zero))).const_mul _)
    (.of_forall fun s => ?_))
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hg.windowFour_le_mul he hc h s) 2).trans_eq
    (mul_pow _ _ _)

/-- Functions that are bounded by the sum of two others. -/
theorem norm_le_add {F' : Type*} [NormedAddCommGroup F'] {h : ℝ → Y → F'} (hf : IsCompactPath f)
    {g : ℝ → Y → F} (hg : IsCompactPath g) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : ∀ t y, ‖h t y‖ ≤ b * ‖f t y‖ + c * ‖g t y‖) :
    pathMean e h ≤ b * pathMean e f + c * pathMean e g ∧
      pathFour e h ≤ b * pathFour e f + c * pathFour e g := by
  have h1 : IsCompactPath fun t y => b * ‖f t y‖ :=
    hf.of_eq_zero (continuous_const.mul hf.1.norm) fun t y h => by rw [h, norm_zero, mul_zero]
  have h2 : IsCompactPath fun t y => c * ‖g t y‖ :=
    hg.of_eq_zero (continuous_const.mul hg.1.norm) fun t y h => by rw [h, norm_zero, mul_zero]
  have h3 (t : ℝ) (y : Y) : ‖h t y‖ ≤ 1 * ‖b * ‖f t y‖ + c * ‖g t y‖‖ := by
    rw [one_mul]
    exact (hh t y).trans (le_abs_self _)
  have h4 (t : ℝ) (y : Y) : ‖b * ‖f t y‖‖ ≤ b * ‖f t y‖ := by
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hb]
  have h5 (t : ℝ) (y : Y) : ‖c * ‖g t y‖‖ ≤ c * ‖g t y‖ := by
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hc]
  have h6 := (h1.add h2).pathMean_le_mul he zero_le_one h3
  have h7 := (h1.add h2).pathFour_le_mul he zero_le_one h3
  rw [one_mul] at h6 h7
  exact ⟨h6.trans ((h1.pathMean_add_le he h2).trans (add_le_add (hf.pathMean_le_mul he hb h4)
    (hg.pathMean_le_mul he hc h5))), h7.trans ((h1.pathFour_add_le he h2).trans
    (add_le_add (hf.pathFour_le_mul he hb h4) (hg.pathFour_le_mul he hc h5)))⟩

/-! ### Products -/

/-- Products of the lengths of two functions. -/
theorem integrable_norm_mul_norm (hf : IsCompactPath f) {g : ℝ → Y → F} (hg : IsCompactPath g) :
    Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ * ‖g p.1 p.2‖) (volume.prod (frameVolume e)) :=
  (hf.memLp he 2).norm.integrable_mul (hg.memLp he 2).norm

/-- **The inequality of Cauchy and Schwarz.** -/
theorem integral_norm_mul_norm_le (hf : IsCompactPath f) {g : ℝ → Y → F} (hg : IsCompactPath g) :
    ∫ p : ℝ × Y, ‖f p.1 p.2‖ * ‖g p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤
      pathMean e f * pathMean e g := by
  have h1 := integral_mul_norm_le_Lp_mul_Lq (μ := volume.prod (frameVolume e))
    Real.HolderConjugate.two_two (f := fun p : ℝ × Y => ‖f p.1 p.2‖)
    (g := fun p : ℝ × Y => ‖g p.1 p.2‖) (by simpa using (hf.memLp he 2).norm)
    (by simpa using (hg.memLp he 2).norm)
  rw [pathMean, pathMean, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa using h1

theorem integrable_inner [InnerProductSpace ℝ E] (hf : IsCompactPath f) (hg : IsCompactPath g) :
    Integrable (fun p : ℝ × Y => ⟪f p.1 p.2, g p.1 p.2⟫) (volume.prod (frameVolume e)) :=
  (hf.integrable_norm_mul_norm he hg).mono'
    ((hf.memLp he 2).aestronglyMeasurable.inner (hg.memLp he 2).aestronglyMeasurable)
    (.of_forall fun _ => abs_real_inner_le_norm _ _)

theorem abs_integral_inner_le [InnerProductSpace ℝ E] (hf : IsCompactPath f)
    (hg : IsCompactPath g) : |∫ p : ℝ × Y, ⟪f p.1 p.2, g p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      pathMean e f * pathMean e g :=
  (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hf.integrable_norm_mul_norm he hg) (.of_forall fun _ => abs_real_inner_le_norm _ _))).trans
    (hf.integral_norm_mul_norm_le he hg)

end IsCompactPath

theorem pathMeanOne_nonneg [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    [NormedSpace ℝ E] (f : ℝ → Y → E) : 0 ≤ pathMeanOne e f :=
  add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

end SeibergWitten.VortexSurface
