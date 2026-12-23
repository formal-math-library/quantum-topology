/-
Bounds for a chart of the strip at a boundary point along the boundary line.
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Skein.Bigon

/-!
# Bounds for a chart at a boundary point along the boundary line

A chart of the strip `[0, 1] × ℝ` at a boundary point carries the side of the standard half-disc
which lies on the boundary line, the segment from `(0, -3)` to `(0, 3)`, to a compact segment of
a wall of the strip: the second coordinates of its points lie between two bounds.  The ends of a
tangle on this wall which have been moved before the lower bound or after the upper bound leave
the half-disc of the chart in a gap (`Skein.Bigon.IsWallGap`).

## Main results

* `Skein.exists_forall_lt_and_lt_of_continuous`: a continuous function on the half-plane is
  bounded on the segment of the boundary line from `(0, -3)` to `(0, 3)`.
* `Skein.Bigon.exists_bounds_snd_of_isOrientedHalfDisc`: the bounds for a chart of the strip.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- A continuous function on the half-plane is bounded on the segment of the boundary line from
the point `(0, -3)` to the point `(0, 3)`, the side of the standard half-disc on the boundary. -/
theorem exists_forall_lt_and_lt_of_continuous {g : EuclideanHalfSpace 2 → ℝ}
    (hg : Continuous g) :
    ∃ Ylo Yhi : ℝ, Ylo ≤ Yhi ∧ ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 →
      x.1 1 ∈ Icc (-3 : ℝ) 3 → Ylo < g x ∧ g x < Yhi := by
  have hc : ContinuousOn (fun u : ℝ => g (HalfPlaneBoundary.bpt u)) (Icc (-3 : ℝ) 3) :=
    (hg.comp HalfPlaneBoundary.continuous_bpt).continuousOn
  have hne : (Icc (-3 : ℝ) 3).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨u₁, hu₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  refine ⟨g (HalfPlaneBoundary.bpt u₀) - 1, g (HalfPlaneBoundary.bpt u₁) + 1, ?_,
    fun x hx hx1 => ?_⟩
  · have := isMaxOn_iff.1 hmax u₀ hu₀
    linarith
  · rw [HalfPlaneBoundary.eq_bpt hx]
    have h1 := isMinOn_iff.1 hmin _ hx1
    have h2 := isMaxOn_iff.1 hmax _ hx1
    constructor <;> linarith

namespace Bigon

/-- The second coordinates of the points of a chart of the strip at a boundary point, on the
side of the standard half-disc which lies on the boundary line, are bounded. -/
theorem exists_bounds_snd_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}
    (hψ : IsOrientedHalfDisc orientation ψ) :
    ∃ Ylo Yhi : ℝ, Ylo ≤ Yhi ∧ ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 →
      x.1 1 ∈ Icc (-3 : ℝ) 3 → Ylo < (ψ x).2 ∧ (ψ x).2 < Yhi :=
  exists_forall_lt_and_lt_of_continuous (continuous_snd.comp hψ.1.continuous)

end Bigon

end Skein
