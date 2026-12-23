/-
Piecewise-linear embeddings of positive determinant have local degree one.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.PL.Orientable

/-!
# Piecewise-linear embeddings and local degree one

An embedding of an open part of the plane that is near a point a selection among affine maps of
positive determinant preserves orientation at the point: it does so where it is affine, and the
local degree is constant.
-/

open Set Filter Topology

namespace Published3.PLPositive

/-- A piecewise-linear embedding whose pieces have positive determinant preserves orientation. -/
theorem isOrientationPreservingAt {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) {z : ℂ} (hz : z ∈ U) (h : PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) g z) :
    IsOrientationPreservingAt g z := by
  obtain ⟨u, hu, A, hA, hsel⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hu (hU.mem_nhds hz))
  obtain ⟨a, ha, V, hVB, hV, ⟨w, hw⟩, hVa⟩ := BordismPresentation.StringNets.exists_open_eqOn A
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hr⟩ (hc.mono fun y hy => (hball hy).2)
    fun y hy => hsel y (hball hy).1
  have hw' : IsOrientationPreservingAt g w := by
    let L : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap a.linear
    have hL : 0 < L.det := by simpa [L, ContinuousLinearMap.det] using hA a ha
    have ha' : IsOrientationPreservingAt a w :=
      ((isOrientationPreservingAt_add_right (a 0) (L w)).comp
        (L.isOrientationPreservingAt_of_det_pos hL w)).congr
          (Eventually.of_forall fun y => (congrFun a.decomp y).symm)
    exact ha'.congr (eventually_of_mem (hV.mem_nhds hw) fun y hy => (hVa y hy).symm)
  exact LocalDegree.isOrientationPreservingAt_of_isPreconnected (by simp) hU hc hi
    (convex_ball z r).isPreconnected (fun y hy => (hball hy).2) (hVB hw)
    (Metric.mem_ball_self hr) hw'

end Published3.PLPositive
