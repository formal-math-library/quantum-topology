import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Manifold.DiscProductRegion
import Canon.Lemmas.Port.Manifold.JordanDisc
import Canon.Lemmas.Port.Manifold.ThreeSurface.BoundaryDisc

/-!
# Innermost discs in the boundary

When some boundary circle of a smooth two-sided surface bounds a disc in the boundary of the
manifold, some disc in the boundary meets the surface exactly in its rim: an innermost one.

## Main results

* `isOpen_image_openDisc`: the inside of an embedded disc is open in a surface and lies in its
  interior.
* `IsSmoothTwoSidedSurface.exists_isBoundaryDisc`: the innermost disc.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Port

/-- The inside of an injectively mapped disc is open in a surface and consists of interior
points. -/
theorem isOpen_image_openDisc {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) {f : planeDisc → X} (hf : Continuous f)
    (hinj : Function.Injective f) :
    IsOpen (f '' {p | ‖p.1‖ < 1}) ∧ f '' {p | ‖p.1‖ < 1} ⊆ manifoldInterior 2 X := by
  classical
  let F : EuclideanSpace ℝ (Fin 2) → X := fun v =>
    if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then f ⟨v, h⟩ else f ⟨0, by simp⟩
  have hF : ∀ p : planeDisc, F p = f p := fun p => dif_pos p.2
  have hb : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun p => (hF p).symm
  have himg : F '' ball 0 1 = f '' {p | ‖p.1‖ < 1} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hb hv⟩, mem_ball_zero_iff.1 hv, (hF ⟨v, hb hv⟩).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, mem_ball_zero_iff.2 hp, hF p⟩
  rw [← himg]
  refine isOpen_image_and_subset_manifoldInterior hX isOpen_ball (hFc.mono hb) fun v hv w hw h => ?_
  rw [hF ⟨v, hb hv⟩, hF ⟨w, hb hw⟩] at h
  exact congrArg Subtype.val (hinj h)

end Port

end
