/-
The degree of a gauge transformation in two frames.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame

/-!
# Degrees in two frames

The degree of a gauge transformation is the same in all positive frames, and it changes its sign
with the orientation. So the degrees in two frames of a connected three-manifold are equal up to one
sign.

* `FarTopology.InstantonClosed.exists_gaugeDegree_eq_mul`
-/

open InstantonFloer.Closed Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] {o o' : Manifold.Orientation (𝓡 3) M}

/-- **Degrees in two frames** of a connected manifold are equal, up to one sign. -/
theorem exists_gaugeDegree_eq_mul (e : OrientedFrame o) (e' : OrientedFrame o') :
    ∃ s : ℤˣ, ∀ g ∈ gaugeGroup M, gaugeDegree e' g = (s : ℤ) * gaugeDegree e g := by
  have hc : Continuous fun x => (frameMatrix e.isFrame e'.toFun x).det :=
    (contMDiff_det_frameMatrix e.isFrame e'.isFrame).continuous
  by_cases h : ∃ x, (frameMatrix e.isFrame e'.toFun x).det ≤ 0
  · have hn (x : M) : (frameMatrix e.isFrame e'.toFun x).det < 0 := by
      by_contra hx
      obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc h ⟨x, not_lt.1 hx⟩
      exact (isUnit_det_frameMatrix e.isFrame e'.isFrame y).ne_zero hy
    have hf := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun e'.isFrame
    have hm (x : M) : frameMatrix e.isFrame (fun i y => -e'.toFun i y) x =
        -frameMatrix e.isFrame e'.toFun x := by
      ext i j
      simp [frameMatrix]
    let f : OrientedFrame o := ⟨fun i y => -e'.toFun i y, hf, fun x =>
      (orientation_eq_of_det_frameMatrix_pos _ e.isFrame hf (by
        rw [hm, Matrix.det_neg, Fintype.card_fin]
        linarith [hn x])).trans (e.positive x)⟩
    refine ⟨-1, fun g hg => ?_⟩
    rw [gaugeDegree_frame_eq e f hg, gaugeDegree, gaugeDegree]
    have hv : frameVolume f.toFun = frameVolume e'.toFun :=
      FurtherProofs.PropertyP.frameVolume_neg_frame e'.isFrame
    have hd (i : Fin 3) (x : M) : f.deriv i g x = -e'.deriv i g x :=
      FurtherProofs.PropertyP.frameDeriv_neg_frame i g x
    simp [hv, hd, integral_neg]
  · push Not at h
    let f : OrientedFrame o := ⟨e'.toFun, e'.isFrame, fun x =>
      (orientation_eq_of_det_frameMatrix_pos _ e.isFrame e'.isFrame (h x)).trans (e.positive x)⟩
    exact ⟨1, fun g hg => (gaugeDegree_frame_eq e f hg).symm.trans (by simp)⟩

end FarTopology.InstantonClosed
