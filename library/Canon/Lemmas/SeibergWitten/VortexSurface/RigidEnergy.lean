/-
The energy of solutions for moving one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.MonopoleFloer.Lines.NearEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# The energy of lines for moving one-forms

The energy of a solution for a moving one-form is the drop of the functional and the integral of the
curvature against the derivative of the one-form in the time.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.fall_sub_fall`: the fall of the functional along two
  paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.integral_fieldInner_sub`: the energies of two
  solutions.
-/

open Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {v : ℝ → MonopoleFloer.Field D.Slice}

/-- The functional for a moving one-form. -/
private def movingFunctional (D : SliceDatum) (w : ℝ → D.Slice → Fin 3 → ℝ) (t : ℝ)
    (x : MonopoleFloer.Field D.Slice) : ℝ :=
  chernSimonsDirac D.isLocalFrameOn D.field x + fieldInner D.frame (w t, 0) x

/-- The fall of the functional for a moving one-form. -/
private theorem fall_eq (hw : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field D.Slice))
    (hv : IsSmoothFamily v) (a b : ℝ) :
    D.fall w v a b = D.movingFunctional w a (v a) - D.movingFunctional w b (v b) +
      ∫ t in a..b, fieldInner D.frame (timeDeriv 1 (fun t => (w t, 0)) t) (v t) := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hv' := MonopoleFloer.isSmoothFamily_timeDeriv hv 1
  have h1 (t : ℝ) : HasDerivAt (fun t => D.movingFunctional w t (v t))
      (fieldInner D.frame (gradient he D.field (fun _ => (w t, 0)) (v t)) (timeDeriv 1 v t) +
        fieldInner D.frame (timeDeriv 1 (fun t => (w t, 0)) t) (v t)) t := by
    refine (((isGradientOf_chernSimonsDirac he D.field D.contMDiff_field
      D.field_ne_zero).hasDerivAt_comp he (isSmoothMap_gradient hdir isSmoothMap_zero) hv t).add
        (hasDerivAt_fieldInner_path he hw hv t)).congr_deriv ?_
    rw [gradient_eq_add he D.field fun _ => (w t, 0), fieldInner_add_left he (isSmoothField_apply
      (isSmoothMap_gradient hdir isSmoothMap_zero) (isSmoothField_slice hv t))
        (isSmoothField_slice hw t) (isSmoothField_slice hv' t)]
    ring
  have h2 := (continuous_fieldInner_gradient hw hv).intervalIntegrable (μ := volume) a b
  have h3 := (contDiff_fieldInner he (MonopoleFloer.isSmoothFamily_timeDeriv hw 1)
    hv).continuous.intervalIntegrable (μ := volume) a b
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t) (h2.add h3)
  rw [intervalIntegral.integral_add h2 h3] at h4
  rw [fall]
  linarith

/-- **The fall of the functional for moving one-forms** along two paths. -/
theorem fall_sub_fall (hws : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field D.Slice))
    (ht : ∀ t, IsTame D.isLocalFrameOn D.field fun _ => (w t, 0)) (hv : IsSmoothFamily v)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    {α : ℝ → D.Slice → Fin 3 → ℝ} (hα : IsSmoothFunctionFamily α) (hw : ∀ t y k,
      deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y) (a b : ℝ) :
    D.fall w v a b - D.fall w z a b =
      (D.perturb (ht a)).functional (v a) - (D.perturb (ht b)).functional (v b) -
        ((D.perturb (ht a)).functional (z a) - (D.perturb (ht b)).functional (z b)) +
        1 / 4 * ∫ t in a..b, ∫ y, α t y ⬝ᵥ (starCurvature D.isLocalFrameOn D.field (v t).1 y -
          starCurvature D.isLocalFrameOn D.field (z t).1 y) ∂frameVolume D.frame := by
  have he := D.isLocalFrameOn
  have hw' := MonopoleFloer.isSmoothFamily_timeDeriv hws 1
  -- the drop of the functional
  have hdrop {v : ℝ → MonopoleFloer.Field D.Slice} (hv : IsSmoothFamily v) (t : ℝ) :
      (D.perturb (ht t)).functional (v t) - (D.perturb (ht t)).functional 0 =
        D.movingFunctional w t (v t) :=
    functional_sub_functional_zero (D.perturb (ht t)) (c := (w t, 0)) (fun _ => rfl)
      (isSmoothField_slice hv t)
  -- the curvatures
  have hcurl (t : ℝ) : fieldInner D.frame (timeDeriv 1 (fun t => (w t, 0)) t) (v t) -
      fieldInner D.frame (timeDeriv 1 (fun t => (w t, 0)) t) (z t) = 1 / 4 * ∫ y, α t y ⬝ᵥ
        (starCurvature he D.field (v t).1 y - starCurvature he D.field (z t).1 y)
          ∂frameVolume D.frame := by
    have hvs := isSmoothField_slice hv t
    have hzs := isSmoothField_slice hz t
    have h1 (y : D.Slice) (k : Fin 3) :
        (timeDeriv 1 (fun t => ((w t, 0) : MonopoleFloer.Field D.Slice)) t).1 y k =
          frameCurl he (fun i y => α t y i) k y :=
      (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hws t y).1 k).deriv.symm.trans (hw t y k)
    have h2 (y : D.Slice) :
        (timeDeriv 1 (fun t => ((w t, 0) : MonopoleFloer.Field D.Slice)) t).2 y = 0 :=
      (hasDerivAt_timeDeriv hws t y).2.unique (hasDerivAt_const t 0)
    rw [SeibergWitten.integral_dotProduct_starCurvature_sub (l := α t)
        (hα.comp (contMDiff_const.prodMk contMDiff_id)) (fun y k => (h1 y k).symm) hvs.1 hzs.1,
      fieldInner_comm, fieldInner_comm _ (z t), ← fieldInner_sub_left he hvs hzs
        (isSmoothField_slice hw' t), fieldInner, ← integral_const_mul]
    simp only [h2, inner_zero_right, zero_add]
    rfl
  rw [fall_eq hws hv, fall_eq hws hz, ← intervalIntegral.integral_const_mul]
  simp only [← hcurl, ← hdrop hv, ← hdrop hz]
  rw [intervalIntegral.integral_sub ((contDiff_fieldInner he hw' hv).continuous.intervalIntegrable
    _ _) ((contDiff_fieldInner he hw' hz).continuous.intervalIntegrable _ _)]
  ring

/-- **The energy of a solution** for a moving one-form. -/
theorem fall_of_isFlowOn
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v) (a b : ℝ) :
    D.fall w v a b = ∫ t in a..b, fieldInner D.frame (timeDeriv 1 v t) (timeDeriv 1 v t) := by
  rw [fall, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : gradient D.isLocalFrameOn D.field (fun _ => (w t, 0)) (v t) = -timeDeriv 1 v t :=
    (neg_eq_iff_eq_neg.2 (hv.2 t (mem_univ t))).symm
  simp only [h1]
  rw [fieldInner_comm, fieldInner_neg_right, neg_neg]

variable {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ}
  {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- **The fall of the functional for moving one-forms**, compared with that along a given line. -/
theorem IsRigidLine.fall_sub_fall (h : D.IsRigidLine w S b η x y z) (hv : IsSmoothFamily v)
    {α : ℝ → D.Slice → Fin 3 → ℝ} (hα : IsSmoothFunctionFamily α) (hw : ∀ t y k,
      deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y)
    {T : ℝ} (hT : S ≤ T) :
    D.fall w v (-T) T - D.fall w z (-T) T =
      h.drop (v (-T)) (v T) - h.drop (z (-T)) (z T) + 1 / 4 * ∫ t in -T..T, ∫ y, α t y ⬝ᵥ
        (starCurvature D.isLocalFrameOn D.field (v t).1 y -
          starCurvature D.isLocalFrameOn D.field (z t).1 y) ∂frameVolume D.frame := by
  have h1 {t t' : ℝ} (h' : w t = w t') :
      (D.perturb (h.isTame t)).functional = (D.perturb (h.isTame t')).functional := by
    have h1 {c : D.Slice → Fin 3 → ℝ} (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0))
        (h2 : w t = c) : (D.perturb (h.isTame t)).functional = (D.perturb hc).functional := by
      subst h2
      rfl
    exact h1 _ h'
  rw [SliceDatum.fall_sub_fall ⟨h.contMDiff_form, contMDiff_const⟩ h.isTame hv
    h.isMovingLine.smooth hα hw, h1 (h.eq_left (neg_le_neg hT)), h1 (h.eq_right hT)]
  rfl

/-- **The energy of lines for moving one-forms**, compared with that of a given one. -/
theorem IsRigidLine.integral_fieldInner_sub (h : D.IsRigidLine w S b η x y z)
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
    {α : ℝ → D.Slice → Fin 3 → ℝ} (hα : IsSmoothFunctionFamily α) (hw : ∀ t y k,
      deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y)
    {T : ℝ} (hT : S ≤ T) :
    (∫ t in -T..T, fieldInner D.frame (timeDeriv 1 v t) (timeDeriv 1 v t)) -
        ∫ t in -T..T, fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t) =
      h.drop (v (-T)) (v T) - h.drop (z (-T)) (z T) + 1 / 4 * ∫ t in -T..T, ∫ y, α t y ⬝ᵥ
        (starCurvature D.isLocalFrameOn D.field (v t).1 y -
          starCurvature D.isLocalFrameOn D.field (z t).1 y) ∂frameVolume D.frame := by
  rw [← h.fall_sub_fall hv.1 hα hw hT, fall_of_isFlowOn hv,
    fall_of_isFlowOn ⟨h.isMovingLine.smooth, fun t _ => h.isMovingLine.flow t⟩]

end FurtherProofs.MonopoleKnot.SliceDatum
