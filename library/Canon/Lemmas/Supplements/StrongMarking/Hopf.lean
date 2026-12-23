/-
The marking by a Hopf link with an arc is strong.
-/
import Canon.Lemmas.Supplements.StrongMarking.Circle
import Canon.Lemmas.FurtherProofs.WebHomology.OddRoots
import Canon.Lemmas.FurtherProofs.WebHomology.SharpBall

/-!
# The Hopf link with its arc

The marking of a web by a ball with a Hopf link and an arc that joins its components is strong: an
automorphism of a marked connection on any bifold atlas of this web is the identity.

## Main result

* `Supplements.StrongMarking.eq_one_of_hopf`
-/

open scoped Manifold ContDiff
open Set Metric InstantonWeb
open FurtherProofs.WebHomology

noncomputable section

namespace Supplements.StrongMarking

/-- **The marking by a Hopf link with an arc is strong.** -/
theorem eq_one_of_hopf {K : Web} {r : ℝ} (hr : IsBallRadius K r)
    {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)}
    {c : MarkedConnection A (markedBall r) (hopfArc r)} {τ : FrameZeroForm A} (hτ : c.IsIso c τ)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) : τ i x = 1 := by
  have : PreconnectedSpace ThreeSphere := Subtype.preconnectedSpace
    (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  obtain ⟨φ, hφ, -, -, -, hball, -⟩ := exists_isHopfBall hr
  obtain ⟨Φ, δ, hΦ, hΦb⟩ := exists_isTorusChart hr
  exact eq_one_of_circle hΦ hΦb (fun j y hy hyΦ => card_filter_axes (isWeb_sharpSet hr) hy
    ⟨hyΦ.2, fun h => disjoint_left.1 hφ.disjoint (image_mono ball_subset_closedBall
      (hball.le (hΦb hyΦ.1))) (image_mono K.vertices_subset h)⟩) hτ hx

end Supplements.StrongMarking

end
