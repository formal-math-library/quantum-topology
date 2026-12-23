/-
Smooth structures on spheres of dimension at most three.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.HomeomorphInvariance
import Canon.Manifold.Orientation.Sphere
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Spheres of dimension at most three have one smooth structure

A smooth manifold of dimension at most three that is homeomorphic to the unit sphere is
diffeomorphic to it.

## Main result

* `SimplicialCone.nonempty_diffeomorph_sphere`
-/

open Metric Module
open scoped Manifold ContDiff

namespace SimplicialCone

/-- A smooth manifold of dimension at most three that is homeomorphic to the unit sphere is
diffeomorphic to it. -/
theorem nonempty_diffeomorph_sphere {k : ℕ} (hk : k ≤ 3) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [IsManifold (𝓡 k) ∞ M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Nonempty (M ≃ₘ⟮𝓡 k, 𝓡 k⟯ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
  have := e.symm.compactSpace
  have := e.symm.t2Space
  interval_cases k
  · have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
    have := e.discreteTopology
    exact ⟨⟨e.toEquiv, contMDiff_of_discreteTopology, contMDiff_of_discreteTopology⟩⟩
  · have hc : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere
        (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
    have := e.symm.surjective.connectedSpace e.symm.continuous
    have o := Manifold.sphereOrientation 1
    obtain ⟨o'⟩ := Manifold.IsOrientableB.of_homeomorph ⟨o⟩ e.symm
    obtain ⟨φ, -⟩ := Manifold.exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin o
    obtain ⟨ψ, -⟩ := Manifold.exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin o'
    exact ⟨ψ.symm.trans φ⟩
  · exact ⟨(Port.exists_diffeomorph_areIsotopic e).choose⟩
  · have := e.secondCountableTopology
    exact Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e

end SimplicialCone
