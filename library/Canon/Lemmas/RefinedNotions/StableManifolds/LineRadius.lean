/-
The radius along lines on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.Limits.Below

/-!
# Lines and the boundary of the blow-up

The radius of a line on the blow-up solves a linear equation.  So a line which is on the blow-up at
time zero is there at the earlier times.

## Main result

* `RefinedNotions.radius_pairPoint_nonneg`: the radius is not negative.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {v : ℝ → FrameFields e.isFrame SpinorPair}

/-- **Lines do not leave the blow-up** backwards in time: if the radius is not negative at time
zero, then it is not negative before. -/
theorem radius_pairPoint_nonneg
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q)
    (hv : IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) (Iic 0) v)
    (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0)
    (hr : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v 0)).2).radius) {t : ℝ} (ht : t ≤ 0) :
    0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius := by
  have hL := (contDiff_rate hu hu0 hq (hv.isSmoothTangentPath h0)).continuous
  set c : ℝ → BlownUp Y := fun t => pairPoint e.toFun (extendedSection.symm ⇑(v t)).2
  set L : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, rate e.isFrame u q (c x)
  have hd (s : ℝ) (hs : s ∈ Iic 0) : HasDerivAt (fun s => (c s).radius * Real.exp (L s)) 0 s := by
    refine ((hv.hasDerivAt_pairPoint h0 hs).1.mul
      (hL.integral_hasStrictDerivAt 0 s).hasDerivAt.exp).congr_deriv ?_
    simp [blownGradient, gaugeDirection]
    ring
  have h1 := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs => (hd s hs).hasDerivWithinAt) (by simp) self_mem_Iic ht
  have h2 : (c t).radius * Real.exp (L t) = (c 0).radius := by
    simpa [L, sub_eq_zero] using h1
  exact nonneg_of_mul_nonneg_left (h2 ▸ hr) (Real.exp_pos _)

end RefinedNotions
