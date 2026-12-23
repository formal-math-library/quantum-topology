/-
The velocity of a path of fields, as a path of sections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Symbol
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The energy of a path of fields

We compare two integrals of the velocity of a path: of fields, and of sections of the extended
bundle of the Seiberg-Witten equations.

## Main results

* `SeibergWitten.VortexSurface.norm_extendedSection_sq`: the length of one vector.
* `SeibergWitten.VortexSurface.integral_extendedSection_le`: the square integral of the velocity.
* `SeibergWitten.VortexSurface.integral_fieldNorm_sq_le`: the energy is at most four times as large.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The length of a variation. -/
private theorem norm_extendedSection_sq {Y : Type*} (w : MonopoleFloer.Field Y) (y : Y) :
    ‖extendedSection (0, w) y‖ ^ 2 = ‖w.2 y‖ ^ 2 + (∑ i, w.1 y i ^ 2) / 4 := by
  have h1 : extendedSection (0, w) y = WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w.1 y), w.2 y) :=
    congrArg (fun a => WithLp.toLp 2 (a, _)) (sub_zero _)
  have h2 : ‖imQ (w.1 y)‖ ^ 2 = ∑ i, w.1 y i ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
    simp [imQ]
  have h3 : ‖(1 / 2 : ℝ) • imQ (w.1 y)‖ ^ 2 = 1 / 4 * ‖imQ (w.1 y)‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    norm_num
  rw [h1, WithLp.prod_norm_sq_eq_of_L2, add_comm, ← h2]
  change ‖w.2 y‖ ^ 2 + ‖(1 / 2 : ℝ) • imQ (w.1 y)‖ ^ 2 = _
  rw [h3]
  ring

/-- The length of a variation is at most that of its components. -/
theorem norm_extendedSection_sq_le {Y : Type*} (w : MonopoleFloer.Field Y) (y : Y) :
    ‖extendedSection (0, w) y‖ ^ 2 ≤ ‖w.2 y‖ ^ 2 + ∑ i, w.1 y i ^ 2 := by
  rw [norm_extendedSection_sq]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (w.1 y i)]

/-- The energy of a path bounds the square integral of its velocity as a section. -/
theorem integral_extendedSection_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {C : ℝ}
    (h : ∀ s t, s ≤ t → ∫ t in s..t, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ C) (S : ℝ) :
    ∫ t in (-S)..S, ∫ y, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2
      ∂frameVolume e ≤ C := by
  have hd := isSmoothFamily_timeDeriv hz 1
  have h0 (t : ℝ) : 0 ≤ ∫ y, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2
      ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
  rcases le_total 0 S with hS | hS
  · have h4 : -S ≤ S := neg_le_self hS
    refine le_trans ?_ (h _ _ h4)
    rw [intervalIntegral.integral_of_le h4, intervalIntegral.integral_of_le h4]
    refine integral_mono_of_nonneg (.of_forall h0)
      (continuous_fieldNorm_sq he hd 0).integrableOn_Ioc (.of_forall fun t => ?_)
    have h6 := isSmoothField_slice hd t
    beta_reduce
    rw [fieldNorm_zero_sq]
    exact integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _)
      (integrable_frameVolume he ((h6.2.continuous.norm.pow 2).add
        (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h6.1.continuous).pow 2)))
        (.of_forall fun y => norm_extendedSection_sq_le _ y)
  · have h1 := h 0 0 le_rfl
    rw [intervalIntegral.integral_same] at h1
    rw [intervalIntegral.integral_symm]
    exact (neg_nonpos.2 (intervalIntegral.integral_nonneg
        (le_neg_iff_add_nonpos_left.2 (add_le_of_le_of_nonpos hS hS)) fun t _ => h0 t)).trans h1

/-- The square integral of the velocity as a section bounds the energy of a path. -/
theorem integral_fieldNorm_sq_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {C : ℝ} (h : ∀ S : ℝ, ∫ t in (-S)..S, ∫ y,
      ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2 ∂frameVolume e ≤ C) {s t : ℝ}
    (hst : s ≤ t) : ∫ t in s..t, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ 4 * C := by
  have hd := isSmoothFamily_timeDeriv hz 1
  have hc := continuous_fieldNorm_sq he hd 0
  have hc' : Continuous fun t => ∫ y, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2
      ∂frameVolume e := by
    simp only [norm_extendedSection_sq]
    exact continuous_integral_frameVolume he ((hd.2.continuous.norm.pow 2).add
      ((continuous_finsetSum _ fun i _ => (hd.form_apply i).continuous.pow 2).div_const 4))
  have h1 (t : ℝ) : fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤
      4 * ∫ y, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2 ∂frameVolume e := by
    have h2 := isSmoothField_slice hd t
    have h3 := (continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp h2.1.continuous).pow 2)
    rw [fieldNorm_zero_sq, ← integral_const_mul]
    refine integral_mono (integrable_frameVolume he ((h2.2.continuous.norm.pow 2).add h3))
      (integrable_frameVolume he ?_) fun y => ?_
    · simp only [norm_extendedSection_sq]
      exact continuous_const.mul ((h2.2.continuous.norm.pow 2).add (h3.div_const 4))
    · simp only [norm_extendedSection_sq]
      linarith [sq_nonneg ‖(timeDeriv 1 z t).2 y‖]
  have hS : -max |s| |t| ≤ s ∧ t ≤ max |s| |t| :=
    ⟨neg_le.1 ((neg_le_abs s).trans (le_max_left _ _)), (le_abs_self t).trans (le_max_right _ _)⟩
  refine (intervalIntegral.integral_mono_interval hS.1 hst hS.2 (.of_forall fun t => sq_nonneg _)
    (hc.intervalIntegrable _ _)).trans ?_
  refine (intervalIntegral.integral_mono_on (hS.1.trans (hst.trans hS.2))
    (hc.intervalIntegrable _ _) ((hc'.const_mul 4).intervalIntegrable _ _) fun t _ => h1 t).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h (max |s| |t|)) (by norm_num)

end SeibergWitten.VortexSurface
