/-
Every reduced germ of a plane curve has a link.
-/
import Canon.Lemmas.PlaneCurve.Branches
import Canon.Lemmas.PlaneCurve.LinkOfBranches

/-!
# Existence of the link of a singularity

* `PlaneCurve.exists_isSingularityLink`: a non-zero germ through the origin has a link, with at
  least one component.
-/

open scoped Manifold

namespace PlaneCurve

/-- A non-zero convergent series without constant term has a link of its singularity: one
component for each branch. -/
theorem exists_isSingularityLink {f : convergentSeries} (hf : f ≠ 0)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      IsSingularityLink f L := by
  obtain ⟨n, r, z, hr, hz, hz0, hinj, hzero, hcover⟩ := exists_branches hf hf0
  obtain ⟨L, hL⟩ := exists_isSingularityLink_of_branches hr z hz hz0 hinj hzero hcover
  exact ⟨n, L, hL⟩

end PlaneCurve
