/-
The four-ball as a bordism capping the three-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Duality
import Canon.Lemmas.HandleCalculus.StandardBall

/-!
# The ball as a cap

## Main results

* `SimplyConnectedFour.exists_capBall`: a bordism from the three-sphere to the empty manifold
  homeomorphic to the closed four-ball, so connected and without second homology.
-/

open Set AlgebraicTopology
open HandleCalculus.Wall (H₂)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- A bordism from the three-sphere to the empty manifold which is a closed four-ball. -/
theorem exists_capBall :
    ∃ D : BordismB (BordismB.ClosedOrientedManifold.sphere 3)
        (BordismB.ClosedOrientedManifold.empty 3),
      ConnectedSpace D.carrier ∧ Subsingleton (H₂ D.carrier) ∧
        Nonempty (D.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨W, ι, ⟨hinj, hsm, -, -⟩, hrange, -⟩ := HandleCalculus.exists_standardBall (m := 3)
    (by norm_num)
  let e : W.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ((hsm.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hrange)
  have := Metric.contractibleSpace_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) zero_le_one
  have : ContractibleSpace W.reverse.carrier := e.contractibleSpace
  exact ⟨W.reverse, inferInstance,
    ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero (TopCat.of W.reverse.carrier)), ⟨e⟩⟩

end SimplyConnectedFour

end
