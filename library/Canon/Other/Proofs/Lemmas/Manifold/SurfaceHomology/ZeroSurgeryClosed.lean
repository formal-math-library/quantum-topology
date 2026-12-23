import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Zero surgery is a closed connected orientable three-manifold

Zero surgery on a knot is homeomorphic to a smooth closed oriented three-manifold, and it is
connected as the exterior and the new solid torus are connected and meet.

## Main results

* `Canon.IsZeroSurgery.closedOrientable`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- Zero surgery on a knot is a closed connected orientable three-manifold. -/
theorem IsZeroSurgery.closedOrientable {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) :
    IsClosedTopologicalManifold 3 N ∧ IsOrientableManifold 3 N ∧ ConnectedSpace N := by
  obtain ⟨-, M, -, -, -, -, ⟨φ⟩⟩ := hN.exists_smoothModel
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have ho : IsOrientableManifold 3 N :=
    (isOrientableManifold_of_manifoldOrientation M.orientation).of_homeomorph φ.symm
  refine ⟨⟨φ.symm.compactSpace, ho.1.t2Space, ho.1.secondCountable, ?_⟩, ho, ?_⟩
  · rw [← image_manifoldInterior φ.symm, manifoldInterior_eq_univ_of_chartedSpace, image_univ,
      φ.symm.surjective.range_eq]
  · obtain ⟨τ, -, hfr, -, hdehn⟩ := hN
    obtain ⟨hτ, -⟩ := hfr
    obtain ⟨_, j, h, hf⟩ := hdehn
    have : LocallyPathConnectedSpace SphereThree :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    have := hτ.pathConnectedSpace_knotExterior
    have : ConnectedSpace Circle := isConnected_iff_connectedSpace.1
      (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one).isConnected
    have : ConnectedSpace ClosedDisc := isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
    have hmeet : (range j ∩ range (h ())).Nonempty := by
      rw [hf.inter_eq (), ← hf.image_torus ()]
      exact (range_nonempty _).image j
    refine connectedSpace_iff_univ.2 ?_
    rw [← hf.union_eq_univ, show (⋃ i, range (h i)) = range (h ()) from ciSup_unique]
    exact (isConnected_range hf.isClosedEmbedding.continuous).union hmeet
      (isConnected_range (hf.isClosedEmbedding_solidTorus ()).continuous)

end Canon

end
