/-
The pairing of a pair with the derivative of a one-form that moves.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.LargeField.Divergence

/-!
# One-forms with a primitive that moves

Let the Chern-Simons-Dirac functional be perturbed by an exact two-form that moves with the time.
The derivative of the functional in the direction of the time is bounded by the speed of a primitive
and the gradient.

## Main results

* `FurtherProofs.MonopoleKnot.exists_integral_starCurvature_sq_le`: the curvature is bounded by
  the gradient.
* `FurtherProofs.MonopoleKnot.exists_fieldInner_timeDeriv_le`: the derivative in the direction of
  the time.
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [T2Space Y] in
/-- The inequality of Cauchy and Schwarz for one-forms. -/
private theorem integral_sum_mul_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {a b : Y → Fin 3 → ℝ} (ha : Continuous a) (hb : Continuous b) :
    ∫ y, ∑ k, a y k * b y k ∂frameVolume e ≤
      √(∫ y, ∑ k, a y k ^ 2 ∂frameVolume e) * √(∫ y, ∑ k, b y k ^ 2 ∂frameVolume e) := by
  have := isFiniteMeasure_frameVolume he
  have h1 {a : Y → Fin 3 → ℝ} (ha : Continuous a) : Continuous fun y => √(∑ k, a y k ^ 2) :=
    (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp ha).pow 2).sqrt
  have h2 {a : Y → Fin 3 → ℝ} (y : Y) : √(∑ k, a y k ^ 2) ^ 2 = ∑ k, a y k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have h3 := integral_mul_le_sqrt_mul_sqrt (μ := frameVolume e)
    ((h1 ha).memLp_of_hasCompactSupport (p := 2) (.of_compactSpace _))
    ((h1 hb).memLp_of_hasCompactSupport (p := 2) (.of_compactSpace _))
  simp only [h2] at h3
  exact (integral_mono (integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp ha).mul ((continuous_apply k).comp hb)))
      (integrable_frameVolume he ((h1 ha).mul (h1 hb))) fun y =>
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans h3

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **The curvature is bounded by the gradient**, in square mean. -/
theorem exists_integral_starCurvature_sq_le : ∃ C, 0 ≤ C ∧ ∀ x : MonopoleFloer.Field Y,
    IsSmoothField x → ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e ≤
      8 * fieldNorm e 0 (gradient he u (fun _ => 0) x) ^ 2 + C := by
  have := isFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu hu0
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => by simpa only [Fin.sum_univ_three] using sum_sq_direction he u (hu0 x)
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder (he := he) hdir
  refine ⟨16 * (3 * K + 14 * K ^ 2) ^ 2 * (frameVolume e).real univ, by positivity, fun x hx => ?_⟩
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun y => ((2 : ℝ) • x.2 y, x.1 y) :=
    ((contMDiff_const (c := (2 : ℝ)) (I' := 𝓘(ℝ, ℝ))).smul hx.2).prodMk_space hx.1
  have hd (i : Fin 3) (y : Y) : frameDeriv e i (fun y => ((2 : ℝ) • x.2 y, x.1 y)) y =
      ((2 : ℝ) • frameDeriv e i x.2 y, frameDeriv e i x.1 y) := by
    have hm := hf.mdifferentiableAt (x := y) (by simp)
    refine Prod.ext ((frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      hm).symm.trans ?_) (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      hm).symm
    exact frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hx.2.mdifferentiableAt (by simp))
  have hda (y : Y) : (fun i => frameDeriv e i x.1 y) =
      fun i j => frameDeriv e i (fun y => x.1 y j) y := funext fun i => funext fun j =>
    (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
      (hx.1.mdifferentiableAt (by simp))).symm
  obtain ⟨c, hc⟩ := exists_configuration_of_contMDiff he hf
  simp only [hd] at hc
  set g := gradient he u (fun _ => 0) x with hg
  have hgs : IsSmoothField g := isSmoothField_gradient he hdir hx
  obtain ⟨-, h1⟩ := integral_le_of_configuration (σ := fun k y => g.1 y k)
    finrank_euclideanSpace_fin hdir hn hK0 hK c fun k => by
      filter_upwards [hc] with y hy
      rw [hy]
      simp only [hg, gradient, im_quadratic_eq_cliffordCLM, starCurvature, hda]
      simp
      ring
  have h2 : ∫ y, ‖dirac he u y (c.1 y).1.2 (c.1 y).1.1
      (fun j => ((c.1 y).2 j).1)‖ ^ 2 ∂frameVolume e = 4 * ∫ y, ‖g.2 y‖ ^ 2 ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hc.mono fun y hy => ?_)
    have h := dirac_smul he u y (x.1 y) 2 (x.2 y) fun j => frameDeriv e j x.2 y
    simp only [hy, hg, gradient, diracOperator, Pi.zero_apply, Prod.snd_zero, add_zero, norm_neg]
    rw [show (fun j => (2 : ℝ) • frameDeriv e j x.2 y) = (2 : ℝ) • fun j => frameDeriv e j x.2 y
      from rfl, h, norm_smul, mul_pow]
    norm_num
  have h3 : ∫ y, ∑ k : Fin 3, curvature he u y (c.1 y).1.2
      (fun m => ((c.1 y).2 m).2) (k + 1) (k + 2) ^ 2 ∂frameVolume e =
      ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e :=
    integral_congr_ae (hc.mono fun y hy => by simp only [hy, starCurvature, hda])
  have h4 : 0 ≤ ∫ y, ∑ k, g.1 y k ^ 2 ∂frameVolume e := integral_nonneg fun y => by positivity
  have h5 : fieldNorm e 0 g ^ 2 =
      ∫ y, ‖g.2 y‖ ^ 2 ∂frameVolume e + ∫ y, ∑ k, g.1 y k ^ 2 ∂frameVolume e :=
    (fieldNorm_zero_sq (x := g)).trans (integral_add
      (integrable_frameVolume he (hgs.2.continuous.norm.pow 2))
      (integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp hgs.1.continuous).pow 2)))
  rw [h2, h3] at h1
  linarith

/-- **One-forms with a primitive that moves.** -/
theorem exists_fieldInner_timeDeriv_le : ∃ C > 0, ∀ {l w : ℝ → Y → Fin 3 → ℝ},
    IsSmoothFunctionFamily l → (∀ t k y, frameCurl he (fun k y => l t y k) k y = w t y k) →
      ∀ t x, IsSmoothField x →
        let L := fieldNorm e 0 (timeDeriv 1 (fun t => (l t, 0)) t)
        fieldInner e x (timeDeriv 1 (fun t => (w t, 0)) t) ≤
          3 * L ^ 2 + L * (fieldNorm e 0 (w t, 0) + C) +
            fieldNorm e 0 (gradient he u (fun _ => (w t, 0)) x) ^ 2 / 16 := by
  have hdir := contMDiff_direction he u hu hu0
  obtain ⟨A, hA, hF⟩ := exists_integral_starCurvature_sq_le (he := he) hu hu0
  set B := ∫ y, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) y ^ 2 ∂frameVolume e
  refine ⟨√A + √B + 1, by positivity, fun {l w} hl hlw t x hx => ?_⟩
  have hls : IsSmoothFamily fun t => ((l t, 0) : MonopoleFloer.Field Y) := ⟨hl, contMDiff_const⟩
  have hw : IsSmoothFunctionFamily w :=
    (LargeField.isSmoothFunctionFamily_frameCurl (he := he) hl).congr fun p =>
      funext fun k => (hlw p.1 k p.2).symm
  have hws : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field Y) := ⟨hw, contMDiff_const⟩
  have h1 (k : Fin 3) (y : Y) :
      (timeDeriv 1 (fun t => ((w t, 0) : MonopoleFloer.Field Y)) t).1 y k = frameCurl he
        (fun i y => (timeDeriv 1 (fun t => ((l t, 0) : MonopoleFloer.Field Y)) t).1 y i) k y := by
    have h1 {l : ℝ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) (y : Y) (k : Fin 3) :
        (timeDeriv 1 (fun t => ((l t, 0) : MonopoleFloer.Field Y)) t).1 y k =
          deriv (fun s => l s y k) t := by
      rw [timeDeriv_one]
      exact ((hasDerivAt_pi.1 (hl.differentiableAt y t).hasDerivAt) k).deriv.symm
    rw [h1 hw]
    simp only [h1 hl, ← hlw]
    exact LargeField.deriv_frameCurl hl k t y
  have h2 (w : ℝ → Y → Fin 3 → ℝ) :
      (timeDeriv 1 (fun t => ((w t, 0) : MonopoleFloer.Field Y)) t).2 = 0 := by
    rw [timeDeriv_one]
    exact funext fun y => deriv_const _ _
  have hm := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hls 1) t
  have h3 := h2 l
  set m := timeDeriv 1 (fun t => ((l t, 0) : MonopoleFloer.Field Y)) t
  intro L
  have hF1 : Continuous (starCurvature he u x.1) := continuous_pi fun k =>
    ((LargeField.isSmoothFunctionFamily_starCurvature hdir
      (LargeField.isSmoothFunctionFamily_const hx.1) k).contMDiff 0).continuous
  have hA1 : Continuous fun y (k : Fin 3) => areaComponent e (direction he u) (k + 1) (k + 2) y :=
    continuous_pi fun k => (contMDiff_areaComponent he hdir _ _).continuous
  have hi {a : Y → Fin 3 → ℝ} (ha : Continuous a) :
      Integrable (fun y => ∑ k, m.1 y k * a y k) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp hm.1.continuous).mul ((continuous_apply k).comp ha))
  have h4 : fieldInner e x (timeDeriv 1 (fun t => ((w t, 0) : MonopoleFloer.Field Y)) t) =
      1 / 4 * (∫ y, ∑ k, m.1 y k * starCurvature he u x.1 y k ∂frameVolume e +
        ∫ y, ∑ k : Fin 3, m.1 y k * areaComponent e (direction he u) (k + 1) (k + 2) y
          ∂frameVolume e) := by
    rw [fieldInner, h2, ← integral_add (hi hF1) (hi hA1)]
    simp only [h1, Pi.zero_apply, inner_zero_right, zero_add]
    rw [integral_const_mul, FrameHodge.integral_sum_mul_frameCurl_comm he hx.1 hm.1]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact congrArg _ (integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun k _ =>
      congrArg _ (sub_add_cancel _ _).symm))
  have h5 : ∫ y, ∑ k, m.1 y k ^ 2 ∂frameVolume e = L ^ 2 := by
    rw [fieldNorm_zero_sq]
    simp [h3]
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have h6 := integral_sum_mul_le he hm.1.continuous hF1
  have h7 : ∫ y, ∑ k : Fin 3, m.1 y k * areaComponent e (direction he u) (k + 1) (k + 2) y
      ∂frameVolume e ≤ √(∫ y, ∑ k, m.1 y k ^ 2 ∂frameVolume e) * √B :=
    integral_sum_mul_le he hm.1.continuous hA1
  rw [h5, Real.sqrt_sq hL] at h6 h7
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hwt := isSmoothField_slice hws t
  have hg := isSmoothField_gradient he hdir hx
  have h8 := fieldNorm_sub_le he (x := gradient he u (fun _ => 0) x + (w t, 0))
    ⟨hg.1.add hwt.1, hg.2.add hwt.2⟩ h0 hwt 0
  rw [add_sub_cancel_right, sub_zero, fieldNorm_sub_comm he h0 hwt, sub_zero,
    ← gradient_eq_add he u (fun _ => (w t, 0))] at h8
  have hN (v : MonopoleFloer.Field Y) : 0 ≤ fieldNorm e 0 v := Real.sqrt_nonneg _
  have hA0 := Real.sqrt_nonneg A
  have h9 : √(∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e) ≤
      3 * fieldNorm e 0 (gradient he u (fun _ => 0) x) + √A := by
    have hg := hN (gradient he u (fun _ => 0) x)
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hF x hx).trans ?_⟩
    nlinarith [Real.sq_sqrt hA, mul_nonneg hg hA0]
  have h10 := h6.trans (mul_le_mul_of_nonneg_left (h9.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left h8 (by norm_num)) _)) hL)
  clear_value L
  rw [h4]
  nlinarith [sq_nonneg (3 / 2 * L - fieldNorm e 0 (gradient he u (fun _ => (w t, 0)) x) / 4),
    mul_nonneg hL (hN (w t, 0)), sq_nonneg L, mul_nonneg hL hA0, mul_nonneg hL (Real.sqrt_nonneg B)]

end FurtherProofs.MonopoleKnot
