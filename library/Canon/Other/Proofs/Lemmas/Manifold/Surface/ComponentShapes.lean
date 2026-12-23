import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The sphere, the disc and the projective plane differ

The three shapes of component that incompressible and essential surfaces single out are pairwise
distinct.
-/

noncomputable section

open Set Metric Topology

namespace Canon

theorem preconnectedSpace_sphere_three :
    PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Subtype.preconnectedSpace (isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one).isConnected.isPreconnected

theorem isEmpty_sphere_homeomorph_closedBall :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨fun φ => by
  have h := image_manifoldBoundary (n := 2) φ
  rw [manifoldBoundary_eq_empty_iff.2
    (isClosedTopologicalManifold_sphere (n := 2)).interior_eq_univ,
    image_empty] at h
  exact h.symm.subset ((mem_manifoldBoundary_closedBall_iff
    (x := (⟨EuclideanSpace.single 0 1, by simp⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))).2 (by simp))⟩

theorem isEmpty_closedBall_homeomorph_realProjectivePlane :
    IsEmpty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ RealProjectivePlane) := ⟨fun φ => by
  have h := image_manifoldBoundary (n := 2) φ
  rw [manifoldBoundary_eq_empty_iff.2
    RealProjectivePlane.isClosedTopologicalManifold.interior_eq_univ, image_eq_empty] at h
  exact h.subset ((mem_manifoldBoundary_closedBall_iff
    (x := (⟨EuclideanSpace.single 0 1, by simp⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))).2 (by simp))⟩

/-- A homeomorphism would make the two-sheeted projection a covering of the simply connected
sphere by itself. -/
theorem isEmpty_sphere_homeomorph_realProjectivePlane :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ RealProjectivePlane) := ⟨fun φ => by
  have := preconnectedSpace_sphere_three
  have := RealProjectivePlane.t2Space
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let q : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun u => φ.symm (RealProjectivePlane.mk u),
      φ.symm.continuous.comp RealProjectivePlane.continuous_mk⟩
  have hloc : IsLocalHomeomorph q :=
    φ.symm.isLocalHomeomorph.comp RealProjectivePlane.isLocalHomeomorph_mk
  have hcov : IsCoveringMap q := fun _ => IsEvenlyCovered.of_openPartialHomeomorph q.continuous
    fun u _ => (hloc u).imp fun _ h => ⟨h.1, h.2.symm⟩
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id _)
    (q u₀) u₀ rfl
  have hid : (s : _ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∘ q = id := by
    refine hcov.eq_of_comp_eq (s.continuous.comp q.continuous) continuous_id ?_ u₀ hs₀
    exact funext fun u => congrFun hs (q u)
  have h1 : -u₀ = u₀ := by
    have e1 : s (q (-u₀)) = -u₀ := congrFun hid _
    have e2 : s (q u₀) = u₀ := congrFun hid _
    rw [← e1]
    conv_rhs => rw [← e2]
    exact congrArg s (congrArg φ.symm (RealProjectivePlane.mk_neg u₀))
  exact ne_neg_of_mem_sphere ℝ one_ne_zero u₀ h1.symm⟩

end Canon
