/-
The energy of rigid solutions by the values of their ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallLimits

/-!
# The energy of rigid solutions by the values of their ends

Let the perturbation of the monopole equations be a moving one-form. The energy of a rigid solution
is the difference of the values of its ends, less a multiple of its dimension, and the flux of the
curvature through the velocity of the one-form, compared with that of the connection zero.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.integral_fieldInner_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} (h : D.IsRigidLine w S b η x y z)
include h

/-- **The energy of a rigid solution** is at most the difference of the values of its ends and the
flux of its curvature, compared with that of the connection zero. -/
theorem IsRigidLine.integral_fieldInner_le {c : MonopoleFloer.Field D.Slice}
    (hD : D.perturbation = fun _ => c) {α : ℝ → D.Slice → Fin 3 → ℝ}
    (hα : IsSmoothFunctionFamily α) (hαS : ∀ t, S ≤ |t| → α t = 0) (hw : ∀ t y k,
      deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y) {k l : ℤ}
    (hk : D.HasDegree x k) (hl : D.HasDegree y l) {s t : ℝ} (hst : s ≤ t) :
    ∫ t in s..t, fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t) ≤
      (D.perturb (h.isTame (-S))).value x k - (D.perturb (h.isTame S)).value y l +
        1 / 4 * ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature D.isLocalFrameOn D.field (z t).1 y -
          starCurvature D.isLocalFrameOn D.field 0 y) ∂frameVolume D.frame := by
  have he := D.isLocalFrameOn
  have hz := h.isMovingLine.smooth
  have hx := h.isNondegenerate_left.1.smooth
  have hy := h.isNondegenerate_right.1.smooth
  have hm : k - l = m := (hk.sub_eq_flow hl hx hy).trans
    ((flow_eq_of_const hD (h.isTame 0) hx hy).symm.trans h.flow_eq)
  have h0 : IsSmoothFamily fun _ : ℝ => (0 : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  set f : ℝ → ℝ := fun t => ∫ y, α t y ⬝ᵥ (starCurvature he D.field (z t).1 y -
    starCurvature he D.field 0 y) ∂frameVolume D.frame
  have hval : (D.perturb (h.isTame (-S))).value x k - (D.perturb (h.isTame S)).value y l =
      h.drop x y - h.drop 0 0 + 2 * Real.pi ^ 2 * m := by
    have hm' : (k : ℝ) - l = m := by exact_mod_cast hm
    simp only [value, drop]
    rw [← hm']
    ring
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  have hdrop : Tendsto (fun T => h.drop (z (-T)) (z T)) atTop (𝓝 (h.drop x y)) :=
    h.tendsto_drop (fun T => ⟨isSmoothField_slice hz (-T), isSmoothField_slice hz T⟩) hx hy
      (fun k => ((tendsToField_iff he (isSmoothField_slice hz) hx).1
        h.isMovingLine.tendsto_atBot k).comp tendsto_neg_atTop_atBot)
      ((tendsToField_iff he (isSmoothField_slice hz) hy).1 h.tendsto_atTop)
  refine ge_of_tendsto ((hdrop.sub_const (h.drop 0 0)).add_const (1 / 4 * ∫ t, f t)) ?_ |>.trans ?_
  · filter_upwards [eventually_ge_atTop (-s), eventually_ge_atTop t, eventually_ge_atTop S]
      with T hs ht hT
    have h1 := h.fall_sub_fall h0 hα hw hT
    have h2 : D.fall w (fun _ => 0) (-T) T = 0 := by
      have h3 (t : ℝ) : timeDeriv 1 (fun _ : ℝ => (0 : MonopoleFloer.Field D.Slice)) t = 0 := by
        rw [timeDeriv_one]
        exact Prod.ext (funext fun _ => deriv_const _ _) (funext fun _ => deriv_const _ _)
      simp [fall, h3, fieldInner]
    have h3 : ∫ t, f t = ∫ t in -T..T, f t := by
      refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm
      have h4 : |t| < T := (lt_of_not_ge fun h4 => ht (by simp [f, hαS t h4])).trans_le hT
      exact ⟨(abs_lt.1 h4).1, (abs_lt.1 h4).2.le⟩
    have h4 (t : ℝ) : ∫ y, α t y ⬝ᵥ (starCurvature he D.field 0 y -
        starCurvature he D.field (z t).1 y) ∂frameVolume D.frame = -f t := by
      rw [← integral_neg]
      simp only [← dotProduct_neg, neg_sub]
    have h5 := fall_of_isFlowOn ⟨hz, fun t _ => h.isMovingLine.flow t⟩ (-T) T
    have h6 := intervalIntegral.integral_mono_interval (by linarith) hst ht
      (ae_of_all _ fun _ => fieldInner_self_nonneg _ _) ((contDiff_fieldInner he hv
        hv).continuous.intervalIntegrable (μ := volume) (-T) T)
    change _ = _ + 1 / 4 * ∫ t in -T..T, ∫ y, α t y ⬝ᵥ (starCurvature he D.field 0 y -
        starCurvature he D.field (z t).1 y) ∂frameVolume D.frame at h1
    simp only [h4, intervalIntegral.integral_neg] at h1
    rw [h2, ← h3] at h1
    linarith
  · rw [hval]
    have := Real.pi_pos
    have : 0 ≤ 2 * Real.pi ^ 2 * (m : ℝ) := by positivity
    linarith

end FurtherProofs.MonopoleKnot.SliceDatum
