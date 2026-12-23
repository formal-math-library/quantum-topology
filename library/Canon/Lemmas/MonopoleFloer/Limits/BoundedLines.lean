/-
Bounded lines in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Limits.GradientLimits

/-!
# Bounded lines

Along a line in Coulomb gauge the mean of the function `ξ` decreases at a positive rate.  So it is
zero if the line is bounded.  The energy of a bounded line with a bounded gradient is finite, since
the functional is bounded along the line.

## Main results

* `MonopoleFloer.IsSmoothLine.integral_eq_zero`: the mean is zero.
* `MonopoleFloer.IsSmoothLine.exists_integral_gradient_le`: the energy is finite.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter Set Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A bounded function which decreases at a positive rate is zero. -/
private theorem eq_zero_of_hasDerivAt_neg {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hf : ∀ t, HasDerivAt f (-(a * f t)) t) (hC : ∀ t, |f t| ≤ C) (t : ℝ) : f t = 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => f t * Real.exp (a * t)) 0 t :=
    ((hf t).mul ((hasDerivAt_id t).const_mul a).exp).congr_deriv (by simp; ring)
  have h2 (s : ℝ) : f s * Real.exp (a * s) = f t * Real.exp (a * t) :=
    is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) s t
  have h3 : Tendsto (fun s => f s * Real.exp (a * s)) atBot (𝓝 0) := by
    have h3 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).const_mul C
    rw [mul_zero] at h3
    refine squeeze_zero_norm (fun s => ?_) h3
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hC s) (Real.exp_pos _).le
  simp only [h2] at h3
  exact (mul_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)).resolve_right
    (Real.exp_pos _).ne'

section Mean

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
  {s : ℝ} {q : Field Y → Field Y} {v : ℝ → FrameFields e.isFrame SpinorPair}
  (hv : IsSmoothLine (fun _ => coulombField e.isFrame u s q) univ v)

include hn hv

/-- **The mean of the function `ξ`** is zero along a bounded line on the blow-up. -/
theorem IsSmoothLine.integral_eq_zero {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C) (t : ℝ) :
    ∫ y, (extendedSection.symm ⇑(v t)).1 y ∂frameVolume e.toFun = 0 := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨h1, h2, h3⟩ := isSmoothLine_iff.1 hv
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  rcases eq_or_ne (frameVolume e.toFun) 0 with h | h
  · rw [h, integral_zero_measure]
  let k : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
    (contMDiff_extendedSection ⟨contMDiff_const, h0⟩)
  have hk (t : ℝ) : ⟪k, v t⟫ = ∫ y, (extendedSection.symm ⇑(v t)).1 y ∂frameVolume e.toFun := by
    rw [inner_eq_integral_add (v := k) rfl]
    simp [fieldInner]
  refine eq_zero_of_hasDerivAt_neg (a := (frameVolume e.toFun).real univ)
    (f := fun t => ∫ y, (extendedSection.symm ⇑(v t)).1 y ∂frameVolume e.toFun)
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 h) (measure_ne_top _ _)) (fun t => ?_)
    (C := ‖k‖ * C) (fun t => ?_) t
  · refine (hasDerivAt_integral e.isFrame h1 t).congr_deriv ?_
    have h4 := fieldInner_orbitDirection (he := e.isFrame) hn h0 (isSmoothField_slice h2 t)
      (contMDiff_const (c := (1 : ℝ)))
    have h5 : orbitDirection e.isFrame u 0 (fun _ => (1 : ℝ)) = 0 := by
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · simp [orbitDirection, frameDeriv_fun_const]
      · simp [orbitDirection, SeibergWitten.spinorSMul]
    rw [h5] at h4
    simp only [one_mul, fieldInner, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, inner_zero_left,
      zero_mul, Finset.sum_const_zero, mul_zero, add_zero, integral_zero] at h4
    have h6 (y : Y) := (h3 t (mem_univ t) y).1.deriv
    simp only [h6, coulombField]
    rw [integral_neg, integral_add, ← h4, zero_add, integral_const, smul_eq_mul]
    · have h7 := (contMDiff_slice (contMDiff_timeDeriv h1) t).continuous
      simp only [h6, coulombField] at h7
      exact integrable_frameVolume e.isFrame ((h7.neg.sub continuous_const).congr fun y =>
        (congrArg (· - _) (neg_neg _)).trans (add_sub_cancel_right _ _))
    · exact integrable_const _
  · rw [← hk]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))

end Mean

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {w : ℝ → FrameFields e.isFrame SpinorPair}
  (hw : IsSmoothLine (fun _ => pairField e.isFrame u q) univ w)

include hu hu0 hq hw

/-- **The energy of a bounded line** with a bounded gradient is finite. -/
theorem IsSmoothLine.exists_integral_gradient_le {C G : ℝ} (hC : ∀ t, ‖w t‖ ≤ C)
    (hG : ∀ t, fieldNorm e.toFun 0 (gradient e.isFrame u q (extendedSection.symm ⇑(w t)).2) ≤ G) :
    ∃ A, ∀ s t, ∫ τ in s..t, fieldNorm e.toFun 0
      (gradient e.isFrame u q (extendedSection.symm ⇑(w τ)).2) ^ 2 ≤ A := by
  borelize Y
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  obtain ⟨B, hB⟩ := hq.linear_bound
  obtain ⟨A, hA⟩ := exists_functional_sub_le (he := e.isFrame) hu hu0 B G (2 * C)
  let D : SliceDatum :=
    ⟨Y, e.toFun, e.isFrame, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  obtain ⟨h1, h2, h3⟩ := isSmoothLine_iff.1 hw
  set x : ℝ → Field Y := fun t => (extendedSection.symm ⇑(w t)).2
  have hx := isSmoothField_slice h2
  have hg := isSmoothFamily_gradient_symm hn hq.smooth hw.isSmoothFamily
  have hxC (t : ℝ) : fieldNorm e.toFun 0 (x t) ≤ 2 * C := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith [norm_nonneg (w t), hC t])).1
      ((fieldNorm_zero_sq_le_fieldInner e.isFrame (hx t)).trans ?_)
    have h4 := inner_eq_integral_add (v := w t) (w := w t)
      (extendedSection.apply_symm_apply ⇑(w t)).symm
    rw [real_inner_self_eq_norm_sq] at h4
    have h5 : 0 ≤ ∫ y, (extendedSection.symm ⇑(w t)).1 y * (extendedSection.symm ⇑(w t)).1 y
        ∂frameVolume e.toFun := integral_nonneg fun y => mul_self_nonneg _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hC t) 2]
  have h4 (t : ℝ) : HasDerivAt (fun s => D.functional (x s))
      (-fieldInner e.toFun (gradient e.isFrame u q (x t)) (gradient e.isFrame u q (x t))) t := by
    refine (D.isGradientOf_functional.hasDerivAt_comp D.isLocalFrameOn
      (isSmoothMap_gradient hn hq.smooth) h2 t).congr_deriv ?_
    have h5 : timeDeriv 1 x t = -(gradient e.isFrame u q (x t) +
        orbitDirection e.isFrame u (x t) (extendedSection.symm ⇑(w t)).1) := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => (h3 t (mem_univ t) y).2.1.deriv)
        (funext fun y => (h3 t (mem_univ t) y).2.2.deriv)
    have hξ := contMDiff_slice h1 t
    rw [h5, fieldInner_neg_right, fieldInner_add_right e.isFrame (isSmoothField_slice hg t)
      (isSmoothField_slice hg t) (isSmoothField_orbitDirection hξ hn (hx t)),
      fieldInner_gradient_orbitDirection hξ hu hu0 hq (hx t), add_zero]
  have hc := (contDiff_fieldInner e.isFrame hg hg).continuous
  refine ⟨max (4 * A) 0, fun s t => ?_⟩
  rcases le_total s t with hst | hst
  · refine le_trans ?_ (le_max_left _ _)
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => h4 τ)
      (hc.neg.intervalIntegrable s t)
    rw [intervalIntegral.integral_neg] at h5
    have h6 := intervalIntegral.integral_mono_on (μ := volume) hst
      ((continuous_fieldNorm_sq e.isFrame hg 0).intervalIntegrable s t)
      ((hc.const_mul 4).intervalIntegrable _ _) fun t _ =>
        fieldNorm_zero_sq_le_fieldInner e.isFrame (isSmoothField_slice hg t)
    rw [intervalIntegral.integral_const_mul] at h6
    have h7 : D.functional (x s) - D.functional (x t) ≤ A :=
      hA q hq hB _ _ (hx s) (hx t) (hG s) (hG t) (hxC s) (hxC t)
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg (μ := volume) hst fun τ _ => sq_nonneg _

end MonopoleFloer
