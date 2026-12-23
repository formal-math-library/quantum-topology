/-
Non-negative curvature makes the metrics of a flow decrease.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.MetricBound
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ScalarBounds

/-!
# Metrics of a flow with non-negative curvature

* `Riemannian.Coord.IsFlowOn.apply_le_apply`: with non-negative sectional curvature, hence
  `Ric(v, v) ≥ 0`, the metrics of a flow decrease in time.
-/

open scoped ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian.Coord

variable {n : ℕ} {U : Set (Space n)} {y : Space n}

/-- **Non-negative curvature makes the metrics decrease.** -/
theorem IsFlowOn.apply_le_apply {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {b T : ℝ}
    (hG : IsFlowOn G (Icc b T) U) (hy : y ∈ U)
    (h : ∀ r ∈ Icc b T, ∀ u v, 0 ≤ G r y (curvature (G r) y u v v) u) {s t : ℝ}
    (hs : s ∈ Icc b T) (ht : t ∈ Icc b T) (hst : s ≤ t) (v : Space n) :
    G t y v v ≤ G s y v v := by
  let L : (Space n →L[ℝ] Space n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) v)
  have hd : ∀ r ∈ Icc b T, HasDerivWithinAt (fun r => G r y v v)
      (-2 * tensorMap n (ricJetVal (G r) 0 y) v v) (Icc b T) r := fun r hr => by
    refine ((L.hasFDerivAt.comp_hasDerivWithinAt r
      (hG.hasDerivWithinAt_tensor hr hy))).congr_deriv ?_
    simp [L]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b T)
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).mono interior_subset) (fun r hr => ?_) hs ht hst
  have h0 := (hG.isMetricOn r).sum_ric_nonneg_of_apply hy (h r (interior_subset hr)) v
  rw [tensorMap_apply]
  have e : ∀ j k, ricJetVal (G r) 0 y ![j, k] = ric (G r) j k y := fun j k => rfl
  simp only [e]
  linarith

end Riemannian.Coord
