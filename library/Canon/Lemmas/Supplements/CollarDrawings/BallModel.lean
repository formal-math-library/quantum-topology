/-
The solid ball with a disc in its boundary.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.CGP.PositiveLoop
import Canon.Lemmas.HandleCalculus.StandardBall
import Canon.Lemmas.Supplements.CollarDrawings.Charts

/-!
# The solid ball with a disc in its boundary

## Main definitions

* `Supplements.BallModel`: a solid ball, as a filling of a sphere, with a disc in the sphere.
* `Supplements.BallModel.ofStandardBall`: the standard ball.

## Main results

* `Supplements.BallModel.nonempty`: there is one.
-/

open BordismB Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

/-- A solid ball, as a filling of a sphere, with an oriented disc in the sphere. -/
structure BallModel where
  /-- The sphere. -/
  sphere : ExtendedSurface
  /-- The disc. -/
  disc : PlaneDisc sphere.surface
  /-- The ball. -/
  ball : BordismB (ClosedOrientedManifold.empty 2) sphere.surface
  nonempty_sphere : Nonempty (sphere.surface.carrier ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  nonempty_ball : Nonempty (ball.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- There is an oriented disc in the unit sphere. -/
theorem nonempty_planeDisc_sphere : Nonempty (PlaneDisc (ClosedOrientedManifold.sphere 2)) := by
  obtain ⟨e, he, hs, ho, -⟩ := CGP.exists_orientation_preserving_disc
    (ClosedOrientedManifold.sphere 2) isClosed_empty (x := (⟨EuclideanSpace.single 0 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (notMem_empty _)
  exact ⟨⟨e, he.injective, hs, ho⟩⟩

namespace BallModel

/-- The standard ball. -/
def ofStandardBall {W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : IsStandardBall W ι) : BallModel where
  sphere := StereoSphere.extended
  disc := nonempty_planeDisc_sphere.some
  ball := W
  nonempty_sphere := ⟨.refl _⟩
  nonempty_ball := by
    have hι : Topology.IsEmbedding ι := (h.1.2.1.continuous.isClosedEmbedding h.1.1).isEmbedding
    exact ⟨hι.toHomeomorph.trans (.setCongr h.2.1)⟩

/-- There is a solid ball. -/
instance nonempty : Nonempty BallModel :=
  have ⟨_, _, h⟩ := HandleCalculus.exists_standardBall one_le_two
  ⟨ofStandardBall h⟩

end BallModel

end Supplements

end
