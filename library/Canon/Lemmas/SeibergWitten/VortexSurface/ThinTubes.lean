/-
Integrals over thin tubes around a holomorphic curve, over bounded intervals of times.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeNorm
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Thin tubes over bounded intervals of times

Let `w` be a spinor on a holomorphic curve. Its norm in mean square on the curve is comparable to
that of the function on the product that is constant on normal discs. So the integral of `|w|` over
the discs of radius `ρ⁻¹` with centres in a bounded interval of times is at most `C ρ⁻²` times this
norm.

## Main results

* `SeibergWitten.VortexSurface.exists_curveMean_le`,
  `SeibergWitten.VortexSurface.exists_sqrt_curveIntegral_le`: the norms are comparable.
* `SeibergWitten.VortexSurface.exists_integral_exp_mul_norm_le`: thin tubes.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section Interval

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (a : ℝ) {l : ℝ}
  (hl : 0 ≤ l)

include he hl

/-- The volume of a bounded interval of times. -/
theorem measure_Icc_prod_univ : (volume.prod (frameVolume e)) (Icc (a - l) (a + l) ×ˢ univ) ≠ ⊤ ∧
    (volume.prod (frameVolume e)).real (Icc (a - l) (a + l) ×ˢ univ) =
      2 * l * (frameVolume e).real univ := by
  have := isFiniteMeasure_frameVolume he
  constructor
  · rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith)]
    ring

/-- The integral of a function over a bounded interval of times. -/
theorem IsCompactPath.setIntegral_norm_le {W : Type*} [NormedAddCommGroup W] {f : ℝ → Y → W}
    (hf : IsCompactPath f) :
    ∫ p in Icc (a - l) (a + l) ×ˢ univ, ‖f p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤
      √(2 * l * (frameVolume e).real univ) * pathMean e f := by
  obtain ⟨h1, h2⟩ := measure_Icc_prod_univ he a hl
  have hS : MeasurableSet (Icc (a - l) (a + l) ×ˢ (univ : Set Y)) := measurableSet_Icc.prod .univ
  have h3 := integral_mul_norm_le_Lp_mul_Lq (μ := volume.prod (frameVolume e))
    Real.HolderConjugate.two_two (f := (Icc (a - l) (a + l) ×ˢ univ).indicator
      fun _ : ℝ × Y => (1 : ℝ)) (g := fun p : ℝ × Y => ‖f p.1 p.2‖)
    (by simpa using memLp_indicator_const 2 hS 1 (.inr h1)) (by simpa using (hf.memLp he 2).norm)
  have h4 (p : ℝ × Y) : ‖(Icc (a - l) (a + l) ×ˢ univ).indicator (fun _ => (1 : ℝ)) p‖ ^ (2 : ℝ) =
      (Icc (a - l) (a + l) ×ˢ univ).indicator 1 p := by
    by_cases hp : p ∈ Icc (a - l) (a + l) ×ˢ univ
    · simp only [indicator_of_mem hp, norm_one, Real.one_rpow, Pi.one_apply]
    · simp only [indicator_of_notMem hp, norm_zero, Real.zero_rpow two_ne_zero]
  simp only [h4, integral_indicator_one hS, h2, ← Real.sqrt_eq_rpow, norm_norm,
    Real.rpow_ofNat] at h3
  rw [← integral_indicator hS]
  refine (integral_congr_ae (.of_forall fun p => ?_)).trans_le h3
  by_cases hp : p ∈ Icc (a - l) (a + l) ×ˢ univ
  · simp only [indicator_of_mem hp, norm_one, one_mul]
  · simp only [indicator_of_notMem hp, norm_zero, zero_mul]

/-- The norm of a bounded function that vanishes off a bounded interval of times. -/
theorem pathMean_le_of_forall_eq_zero {W : Type*} [NormedAddCommGroup W] {f : ℝ → Y → W} {K : ℝ}
    (hK : 0 ≤ K) (hf : ∀ t y, ‖f t y‖ ≤ K)
    (h0 : ∀ p ∉ Icc (a - l) (a + l) ×ˢ univ, f p.1 p.2 = 0) :
    pathMean e f ≤ K * √(2 * l * (frameVolume e).real univ) := by
  obtain ⟨h1, h2⟩ := measure_Icc_prod_univ he a hl
  rw [pathMean, ← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg K), ← h2]
  refine Real.sqrt_le_sqrt ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (a - l) (a + l) ×ˢ (univ : Set Y))
    fun p hp => by rw [h0 p hp, norm_zero, zero_pow two_ne_zero]]
  refine (Real.le_norm_self _).trans
    (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 h1) fun p _ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf _ _) 2

end Interval

variable [T2Space Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hv1 hσ hd hc

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The centre of a normal disc is close to its points in time. -/
theorem exists_abs_time_sub_le : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Ω →
    |p.1 - (foot p).1| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc 1
  refine ⟨C * d, mul_nonneg hC hd.pos.le, fun p hp hf => ?_⟩
  have h1 := h (fun t _ => t • (1 : ℍ[ℝ])) (contMDiff_fst.smul contMDiff_const) (fun t y k => ?_)
    p hp hf
  · rw [← sub_smul, norm_smul, norm_one, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hp.le hC)
  · have h2 : deriv (fun s : ℝ => s • (1 : ℍ[ℝ])) t = 1 := by
      rw [deriv_smul_const differentiableAt_id, deriv_id'', one_smul]
    simp only [pathDeriv, frameDeriv_fun_const, smul_zero, add_zero, h2]
    fin_cases k <;> simp [unit]

include hvl

/-- The mean over normal discs of a spinor on the curve. -/
theorem exists_curveMean_le : ∃ C, 0 ≤ C ∧ ∀ w : ℝ → Y → ℍ[ℝ], IsTestField univ w →
    IsTestField Ω (spread σ d foot w) →
      curveMean e σ d foot w ≤ C * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  obtain ⟨K, hK, h1⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  have hd0 := hd.pos
  refine ⟨√(Real.pi * d ^ 2 + K * d ^ 3) / d, by positivity, fun w hw hW => ?_⟩
  have h2 := (abs_le.1 ((h1 w hw hW).2 d hd0)).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_] at h2
  · rw [curveMean, div_mul_eq_mul_div, pathMean, ← Real.sqrt_mul (by positivity)]
    gcongr
    linarith
  · by_contra h
    exact hp (hW.foot_mem hd fun h0 => h (by rw [h0, norm_zero, zero_pow two_ne_zero])).2.1

/-- The integral over the curve of the square of the length of a spinor. -/
theorem exists_sqrt_curveIntegral_le : ∃ C, 0 ≤ C ∧ ∀ w : ℝ → Y → ℍ[ℝ], IsTestField univ w →
    IsTestField Ω (spread σ d foot w) →
      √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ≤ C * pathMean e (spread σ d foot w) := by
  obtain ⟨K, hK, h1⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨r, hr, hrK⟩ : ∃ r > 0, K * r ≤ 1 := ⟨(K + 1)⁻¹, by positivity, by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith⟩
  refine ⟨r⁻¹, by positivity, fun w hw hW => (Real.sqrt_le_left (by
    exact mul_nonneg (by positivity) (pathMean_nonneg _))).2 ?_⟩
  obtain ⟨h2, h3⟩ := h1 w hw hW
  have h4 := (abs_le.1 (h3 r hr)).1
  have h5 := setIntegral_le_integral (s := {p : ℝ × Y | ‖σ p.1 p.2‖ < r})
    (hW.integrable_norm_sq he) (.of_forall fun _ => sq_nonneg _)
  rw [← pathMean_sq] at h5
  generalize curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) = A at *
  rw [mul_pow, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have h6 : K * r ^ 3 * A ≤ r ^ 2 * A := by
    nlinarith [mul_le_mul_of_nonneg_right hrK (mul_nonneg (sq_nonneg r) h2)]
  have h7 : 3 * r ^ 2 * A ≤ Real.pi * r ^ 2 * A := by
    gcongr
    exact Real.pi_gt_three.le
  nlinarith [mul_nonneg (sq_nonneg r) h2]

/-- **Integrals over thin tubes** of the length of a spinor, over a bounded interval of times. -/
theorem exists_integral_exp_mul_norm_le {b : ℝ} (hb : 0 < b) (l : ℝ) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ (ρ a : ℝ) (w : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) →
      ∫ p in Icc (a - l) (a + l) ×ˢ univ, Real.exp (-(b * ρ * ‖σ p.1 p.2‖)) *
        ‖spread σ d foot w p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤
          C / ρ ^ 2 * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_abs_time_sub_le hn hn1 hv hv1 hσ hd hc
  obtain ⟨C₁, ρ₀, h1⟩ := exists_integral_spread_le hn hn1 hv hvl hv1 hσ hd hc hb
  obtain ⟨C₂, hC₂, h2⟩ := exists_curveMean_le hn hn1 hv hvl hv1 hσ hd hc
  have hd0 := hd.pos
  set L := |l| + C₀ + 1 + C₀ with hL
  refine ⟨|C₁| * (√(2 * L * (frameVolume e).real univ) * (C₂ * d)), ρ₀, by positivity,
    fun ρ a w hρ hw hW => ?_⟩
  let T (t : ℝ) : ℝ := max 0 (min 1 (|l| + C₀ + 1 - |t - a|))
  have hT : Continuous T := continuous_const.max (continuous_const.min (by fun_prop))
  have hT0 (t : ℝ) : 0 ≤ T t := le_max_left _ _
  have hT1 (t : ℝ) : T t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hf : Continuous fun p : ℝ × Y => T p.1 * ‖w p.1 p.2‖ :=
    (hT.comp continuous_fst).mul hw.1.continuous.norm
  obtain ⟨h3, h4⟩ := hW.isCompactPath_spread hσ hd (f := fun t y => T t * ‖w t y‖) hf
    fun t y h => by rw [h, norm_zero, mul_zero]
  have h5 := (h1 ρ hρ (fun t y => T t * ‖w t y‖) hf (hw.2.1.mono fun p hp h0 => hp (by
    simp [show w p.1 p.2 = 0 from h0])) (fun t y => mul_nonneg (hT0 t) (norm_nonneg _)) h4).1
  have h6 (p : ℝ × Y) : spread σ d foot (fun t y => T t * ‖w t y‖) p.1 p.2 =
      T (foot p).1 * ‖spread σ d foot w p.1 p.2‖ := by
    rw [spread, spread, norm_smul, Real.norm_of_nonneg tubeCutoff_mem_Icc.1, smul_eq_mul]
    ring
  have hE : Continuous fun p : ℝ × Y => Real.exp (-(b * ρ * ‖σ p.1 p.2‖)) :=
    Real.continuous_exp.comp (continuous_const.mul hσ.contMDiff.continuous.norm).neg
  -- the interval of times
  have h7 (p : ℝ × Y) (hp : p ∈ Icc (a - l) (a + l) ×ˢ (univ : Set Y))
      (hp' : spread σ d foot w p.1 p.2 ≠ 0) : T (foot p).1 = 1 := by
    obtain ⟨-, h8, -, h9⟩ := hW.foot_mem hd hp'
    have h10 := h0 p h8 h9
    have h11 : |p.1 - a| ≤ |l| := abs_le.2 ⟨by linarith [hp.1.1, le_abs_self l],
      by linarith [hp.1.2, le_abs_self l]⟩
    have h12 := abs_sub_le (foot p).1 p.1 a
    rw [abs_sub_comm (foot p).1 p.1] at h12
    simp only [T]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have h8 (p : ℝ × Y) (hp : T (foot p).1 ≠ 0) (hp' : spread σ d foot w p.1 p.2 ≠ 0) :
      p ∈ Icc (a - L) (a + L) ×ˢ (univ : Set Y) := by
    obtain ⟨-, h8, -, h9⟩ := hW.foot_mem hd hp'
    have h10 := h0 p h8 h9
    have h11 : |(foot p).1 - a| < |l| + C₀ + 1 := by
      by_contra h11
      exact hp (max_eq_left ((min_le_right _ _).trans (by linarith)))
    have h12 := abs_le.1 ((abs_sub_le p.1 (foot p).1 a).trans (add_le_add h10 h11.le))
    exact ⟨⟨by linarith [h12.1], by linarith [h12.2]⟩, mem_univ _⟩
  have := isFiniteMeasure_frameVolume he
  have hI (x : ℝ) : MeasurableSet (Icc (a - x) (a + x) ×ˢ (univ : Set Y)) :=
    measurableSet_Icc.prod .univ
  have h9 : ∫ p : ℝ × Y, spread σ d foot (fun t y => T t * ‖w t y‖) p.1 p.2
      ∂(volume.prod (frameVolume e)) ≤ √(2 * L * (frameVolume e).real univ) * (C₂ * d) *
        √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
    have h10 := hW.isCompactPath.setIntegral_norm_le he a (l := L) (by positivity)
    have h11 := h2 w hw hW
    rw [curveMean, div_le_iff₀ hd0] at h11
    refine le_trans ?_ (h10.trans ((mul_le_mul_of_nonneg_left h11 (Real.sqrt_nonneg _)).trans_eq
      (by ring)))
    rw [← integral_indicator (hI L)]
    refine integral_mono_of_nonneg (.of_forall fun p => ?_)
      ((memLp_one_iff_integrable.1 (hW.isCompactPath.memLp he 1)).norm.indicator (hI L))
        (.of_forall fun p => ?_)
    · simp only [h6]
      exact mul_nonneg (hT0 _) (norm_nonneg _)
    · simp only [h6]
      by_cases h12 : T (foot p).1 = 0 ∨ spread σ d foot w p.1 p.2 = 0
      · refine le_of_eq_of_le ?_ (indicator_nonneg (fun _ _ => norm_nonneg _) _)
        rcases h12 with h12 | h12
        · rw [h12, zero_mul]
        · rw [h12, norm_zero, mul_zero]
      · obtain ⟨h12, h13⟩ := not_or.1 h12
        rw [indicator_of_mem (h8 p h12 h13)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hT1 _)
  rw [← integral_indicator (hI l)]
  refine (integral_mono_of_nonneg
    (.of_forall fun p => indicator_nonneg (fun p _ => by positivity) p)
    ((hE.mul h3.1).integrable_of_hasCompactSupport h3.2.mul_left) (.of_forall fun p => ?_)).trans
      (h5.trans ?_)
  · simp only [Pi.mul_apply, h6]
    by_cases h12 : p ∈ Icc (a - l) (a + l) ×ˢ (univ : Set Y)
    · rw [indicator_of_mem h12]
      by_cases h13 : spread σ d foot w p.1 p.2 = 0
      · rw [h13, norm_zero, mul_zero, mul_zero, mul_zero]
      · rw [h7 p h12 h13, one_mul]
    · rw [indicator_of_notMem h12]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hT0 _) (norm_nonneg _))
  · have h12 : 0 ≤ ∫ p : ℝ × Y, spread σ d foot (fun t y => T t * ‖w t y‖) p.1 p.2
        ∂(volume.prod (frameVolume e)) := integral_nonneg fun p => by
      simp only [h6]
      exact mul_nonneg (hT0 _) (norm_nonneg _)
    refine (mul_le_mul (div_le_div_of_nonneg_right (le_abs_self C₁) (sq_nonneg ρ)) h9 h12
      (by positivity)).trans_eq ?_
    ring

end SeibergWitten.VortexSurface
