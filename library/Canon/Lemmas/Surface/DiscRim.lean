/-
Discs embedded in the plane fill the regions cut out by their rims.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Embedded discs fill the regions cut out by their rims

Let `f` be continuous and injective on the closed unit disc of the plane.  A connected set of the
plane that meets the image of the open disc and misses the image of the rim lies in the image of
the open disc: that image is open by invariance of domain, and the image of the closed disc is
closed.

## Main statements

* `Complex.subset_image_ball_of_disjoint_image_sphere`
-/

open Metric Set

namespace Complex

/-- A preconnected set of the plane that meets the image of the open unit disc under a map
continuous and injective on the closed disc, and misses the image of the unit circle, lies in the
image of the open disc. -/
theorem subset_image_ball_of_disjoint_image_sphere {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1)) {W : Set ℂ}
    (hW : IsPreconnected W) (hne : (W ∩ f '' ball 0 1).Nonempty)
    (hdisj : Disjoint W (f '' sphere 0 1)) : W ⊆ f '' ball 0 1 := by
  have hopen : IsOpen (f '' ball 0 1) :=
    isOpen_image_of_continuousOn_of_injOn isOpen_ball (hf.mono ball_subset_closedBall)
      (hinj.mono ball_subset_closedBall)
  have hclosed : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hf).isClosed
  have hcover : W ⊆ f '' ball 0 1 ∪ (f '' closedBall 0 1)ᶜ := by
    intro x hx
    by_cases hxc : x ∈ f '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hxc
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact Or.inl ⟨z, mem_ball_zero_iff.2 h, rfl⟩
      · exact absurd ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩ (disjoint_left.1 hdisj hx)
    · exact Or.inr hxc
  intro x hx
  rcases hcover hx with h | h
  · exact h
  · obtain ⟨y, -, hy, hy'⟩ := hW _ _ hopen hclosed.isOpen_compl hcover hne ⟨x, hx, h⟩
    exact absurd (image_mono ball_subset_closedBall hy) hy'

end Complex
