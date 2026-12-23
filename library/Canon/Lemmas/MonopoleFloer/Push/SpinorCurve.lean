/-
The spinors of smooth paths of monopole fields as curves in the space of square integrable spinors.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.MonopoleFloer.Push.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OfficialNorm

/-!
# Curves of spinors

The spinors of a smooth path of monopole fields form a smooth curve in the space of smooth spinors
with the scalar product of `L²`, and its size is bounded by that of the path.

## Main definition

* `MonopoleFloer.spinorAt he t`: the spinor at a time.

## Main results

* `MonopoleFloer.contDiff_spinorAt`: the curve is smooth.
* `MonopoleFloer.curveSize_spinorAt_le`: its size.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open MeasureTheory Set Manifold FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The spinor of a smooth path of fields at the time `t`. -/
def spinorAt (t : ℝ) : smoothPaths Y →ₗ[ℝ] FrameFields he ℍ[ℝ] where
  toFun z := .mk he (z.1 t).2 (isSmoothField_slice z.2 t).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The norm is that of `L²`. -/
theorem norm_spinorAt_sq (t : ℝ) (z : smoothPaths Y) :
    ‖spinorAt he t z‖ ^ 2 = ∫ y, ‖(z.1 t).2 y‖ ^ 2 ∂frameVolume e := by
  rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rfl

/-- Smooth families of paths are continuous in the square mean at a time. -/
theorem isContinuousOnFamilies_spinorAt (t : ℝ) : IsContinuousOnFamilies (spinorAt he t) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine isContinuousOnFamilies_of_le (N := fun z => √(∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e))
    (by simp) (fun n w hw => ?_) fun z => ?_
  · refine Real.continuous_sqrt.comp ?_
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := frameVolume e) (f := fun (p : Fin n → ℝ) y => ‖(w p t).2 y‖ ^ 2)
      ((hw.2.continuous.comp (by fun_prop : Continuous fun q : (Fin n → ℝ) × Y =>
        ((q.1, t), q.2))).norm.fun_pow 2) isCompact_univ
  · rw [← norm_spinorAt_sq he, Real.sqrt_sq (norm_nonneg _)]

/-- **The spinors of a smooth family of paths** at varying times are a smooth function. -/
theorem contDiff_spinorAt_family [FiniteDimensional ℝ P] {w : P → smoothPaths Y}
    (hw : IsSmoothFamily fun p : P × ℝ => (w p.1).1 p.2) {s : P → ℝ} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ fun p => spinorAt he (s p) (w p) := by
  let v : P → smoothPaths Y := fun p => ⟨fun t => (w p).1 (t + s p), isSmoothFamily_comp (w p).2
    (contDiff_id.add contDiff_const)⟩
  have h (p : P) : spinorAt he 0 (v p) = spinorAt he (s p) (w p) :=
    FrameFields.ext' (congrArg (fun t => ((w p).1 t).2) (zero_add (s p)))
  simpa only [h] using contDiff_apply_family (isContinuousOnFamilies_spinorAt he 0) (w := v)
    (isSmoothFamily_comp hw (contDiff_fst.prodMk (contDiff_snd.add (hs.comp contDiff_fst))))

/-- **The spinors of a smooth path** form a smooth curve. -/
theorem contDiff_spinorAt (z : smoothPaths Y) : ContDiff ℝ ∞ fun t => spinorAt he t z :=
  contDiff_spinorAt_family he (isSmoothFamily_comp z.2 contDiff_snd) contDiff_id

/-- The velocity of a smooth path. -/
def pathVelocity (z : smoothPaths Y) : smoothPaths Y :=
  ⟨timeDeriv 1 z.1, isSmoothFamily_timeDeriv z.2 1⟩

/-- The derivative of the curve of spinors. -/
theorem deriv_spinorAt (z : smoothPaths Y) :
    deriv (fun t => spinorAt he t z) = fun t => spinorAt he t (pathVelocity z) := by
  funext r
  let γ (z : smoothPaths Y) (r : ℝ) : smoothPaths Y :=
    ⟨fun _ => z.1 r, isSmoothFamily_const (isSmoothField_slice z.2 r)⟩
  have h1 := hasDerivAt_apply_family (isContinuousOnFamilies_spinorAt he r)
    (w := fun s => γ z (s + r)) (w' := γ (pathVelocity z) r)
    (isSmoothFamily_comp z.2 (contDiff_fst.add contDiff_const)) fun _ => by
      have h := timeDeriv_shift z.1 r 0
      rw [zero_add, timeDeriv_one] at h
      exact h.symm
  have h2 := HasDerivAt.comp_sub_const r r (by rwa [sub_self])
  simp only [sub_add_cancel] at h2
  exact h2.deriv

/-- **The size of the curve of spinors** is at most that of the path. -/
theorem curveSize_spinorAt_le (z : smoothPaths Y) (k : ℕ) :
    curveSize k (fun t => spinorAt he t z) ≤
      pathSize e (cylinderMeasure e) Finset.univ k fun t => fieldFunction (z.1 t) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 (z : smoothPaths Y) : ∫⁻ t in Icc (0 : ℝ) 1, ‖spinorAt he t z‖ₑ ^ 2 ≤
      ∫⁻ p, ‖fieldFunction (z.1 p.1) p.2‖ₑ ^ 2 ∂cylinderMeasure e := by
    have hz := (isSmoothFamily_iff.1 z.2).continuous
    rw [lintegral_cylinderMeasure he (hz.enorm.measurable.pow_const 2)]
    refine lintegral_mono fun t => ?_
    have hs := isSmoothField_slice z.2 t
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_spinorAt_sq,
      ofReal_integral_eq_lintegral_ofReal (integrable_frameVolume he
        (hs.2.continuous.norm.fun_pow 2)) (ae_of_all _ fun y => sq_nonneg _)]
    refine lintegral_mono fun y => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_snd_le (fieldFunction (z.1 t) y)) 2)
  induction k generalizing z with
  | zero => exact h0 z
  | succ k ih =>
    rw [curveSize, deriv_spinorAt, pathSize, Fintype.sum_option]
    exact add_le_add (h0 z) (((ih (pathVelocity z)).trans_eq
      (congrArg _ (fieldFunction_timeDeriv (e := e) z.2 1))).trans le_self_add)

end MonopoleFloer
