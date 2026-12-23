/-
Norms of continuous functions on intervals of unit length.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Norms of continuous functions on intervals

The norms of continuous functions on the part of the product `ℝ × Y` over an interval of unit length
are norms of Lebesgue spaces. We write down the rules, and compare them with the norm on the
product.

## Main results

* `SeibergWitten.VortexSurface.windowMean_le_add`, `SeibergWitten.VortexSurface.windowFour_le_add`:
  the inequality of Minkowski.
* `SeibergWitten.VortexSurface.pathMean_le_of_windowMean_le`: functions with compact support.
* `SeibergWitten.VortexSurface.windowMean_le_pathMean`: functions with integrable square.
-/

open Manifold MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.VortexSurface

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- The inequality of Minkowski for functions that are bounded by a sum. -/
private theorem lpNorm_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → E}
    {g : X → F} {q : ℝ≥0∞} (hf : MemLp f q μ) (hg : MemLp g q μ) (hq : 1 ≤ q) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) {h : X → G} (hh : ∀ x, ‖h x‖ ≤ b * ‖f x‖ + c * ‖g x‖) :
    lpNorm h q μ ≤ b * lpNorm f q μ + c * lpNorm g q μ := by
  have h1 := hf.norm.const_smul b
  refine (lpNorm_mono_real (h1.add (hg.norm.const_smul c)) hh).trans
    ((lpNorm_add_le h1 hq).trans_eq ?_)
  rw [lpNorm_const_smul, lpNorm_const_smul]
  simp [lpNorm_norm hf.1, lpNorm_norm hg.1, abs_of_nonneg hb, abs_of_nonneg hc]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {f : ℝ → Y → E} {g : ℝ → Y → F} {h : ℝ → Y → G}

/-- The square of the length. -/
theorem windowMean_norm_sq (f : ℝ → Y → E) (s : ℝ) :
    windowMean e (fun t y => ‖f t y‖ ^ 2) s = windowFour e f s ^ 2 := by
  rw [windowFour, Real.sq_sqrt (Real.sqrt_nonneg _), windowMean]
  refine congrArg Real.sqrt (integral_congr_ae (.of_forall fun p => ?_))
  simp only [norm_pow, norm_norm]
  ring

/-- Functions with integrable square. -/
theorem windowMean_le_pathMean
    (hf : Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e))) (s : ℝ) :
    windowMean e f s ≤ pathMean e f :=
  Real.sqrt_le_sqrt (setIntegral_le_integral hf (.of_forall fun p => by positivity))

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- Continuous functions on an interval. -/
theorem memLp_window (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (s : ℝ) (q : ℝ≥0∞) :
    MemLp (fun p : ℝ × Y => f p.1 p.2) q
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 : IsFiniteMeasure
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    infer_instance
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc s (s + 1) ×ˢ (Set.univ : Set Y)) hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_Icc.prod .univ)).2 (.of_forall hC))

/-- The norm in mean square on an interval. -/
theorem windowMean_eq_lpNorm (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (s : ℝ) :
    windowMean e f s = lpNorm (fun p : ℝ × Y => f p.1 p.2) 2
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    (memLp_window he hf s 2).aestronglyMeasurable, windowMean, Real.sqrt_eq_rpow]
  norm_num

/-- The norm with exponent four on an interval. -/
theorem windowFour_eq_lpNorm (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (s : ℝ) :
    windowFour e f s = lpNorm (fun p : ℝ × Y => f p.1 p.2) 4
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal four_ne_zero ENNReal.ofNat_ne_top
    (memLp_window he hf s 4).aestronglyMeasurable, windowFour, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun p => by positivity)]
  norm_num

variable (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (hg : Continuous fun p : ℝ × Y => g p.1 p.2)
  (hh : Continuous fun p : ℝ × Y => h p.1 p.2)

include hf hg hh

/-- **The inequality of Minkowski** on an interval, in mean square. -/
theorem windowMean_le_add {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h' : ∀ t y, ‖h t y‖ ≤ b * ‖f t y‖ + c * ‖g t y‖) (s : ℝ) :
    windowMean e h s ≤ b * windowMean e f s + c * windowMean e g s := by
  rw [windowMean_eq_lpNorm he hf, windowMean_eq_lpNorm he hg, windowMean_eq_lpNorm he hh]
  exact lpNorm_le_add (memLp_window he hf s 2) (memLp_window he hg s 2) one_le_two hb hc
    fun p => h' p.1 p.2

/-- **The inequality of Minkowski** on an interval, with exponent four. -/
theorem windowFour_le_add {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h' : ∀ t y, ‖h t y‖ ≤ b * ‖f t y‖ + c * ‖g t y‖) (s : ℝ) :
    windowFour e h s ≤ b * windowFour e f s + c * windowFour e g s := by
  rw [windowFour_eq_lpNorm he hf, windowFour_eq_lpNorm he hg, windowFour_eq_lpNorm he hh]
  exact lpNorm_le_add (memLp_window he hf s 4) (memLp_window he hg s 4) (by norm_num) hb hc
    fun p => h' p.1 p.2

omit hg hh

/-- **Functions with compact support** are small in mean square if they are so on all intervals. -/
theorem pathMean_le_of_windowMean_le {n : ℕ} (h0 : ∀ t y, (n : ℝ) < |t| → f t y = 0) {B : ℝ}
    (hB : ∀ s, windowMean e f s ≤ B) : pathMean e f ≤ √(2 * n) * B := by
  have := isFiniteMeasure_frameVolume he
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB 0)
  have hf2 : Continuous fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2 := hf.norm.pow 2
  have hc : HasCompactSupport fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2 :=
    HasCompactSupport.intro' ((isCompact_Icc (a := -(n : ℝ)) (b := n)).prod isCompact_univ)
      (isClosed_Icc.prod isClosed_univ) fun p hp => by
        rw [h0 p.1 p.2 (not_le.1 fun h => hp ⟨abs_le.1 h, trivial⟩), norm_zero, sq, zero_mul]
  have hi := hf2.integrable_of_hasCompactSupport hc (μ := volume.prod (frameVolume e))
  set g : ℝ → ℝ := fun t => ∫ y, ‖f t y‖ ^ 2 ∂frameVolume e
  have hg : Integrable g := hi.integral_prod_left
  have hw (s : ℝ) : ∫ t in s..s + 1, g t ≤ B ^ 2 := by
    refine Eq.trans_le ?_ (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB s) 2)
    rw [Real.sq_sqrt (integral_nonneg fun p => by positivity), setIntegral_prod _ hi.integrableOn,
      Measure.restrict_univ, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ t, g t = ∫ t in -(n : ℝ)..n, g t := by
    rw [intervalIntegral.integral_of_le (by linarith [n.cast_nonneg (α := ℝ)]),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    simp [g, h0 t _ (not_le.1 fun h => ht (abs_le.1 h))]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun k => -(n : ℝ) + k) (n := 2 * n) fun k _ => hg.intervalIntegrable
  have h3 : ∫ t, g t ≤ 2 * n * B ^ 2 := by
    rw [h1]
    have h4 : ∑ k ∈ Finset.range (2 * n), ∫ t in -(n : ℝ) + k..-n + (k + 1 : ℕ), g t ≤
        ∑ k ∈ Finset.range (2 * n), B ^ 2 := Finset.sum_le_sum fun k _ => by
      push_cast
      rw [← add_assoc]
      exact hw _
    rw [h2] at h4
    simpa [two_mul] using h4
  rw [pathMean, integral_prod _ hi, ← Real.sqrt_sq hB0, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h3

end SeibergWitten.VortexSurface
