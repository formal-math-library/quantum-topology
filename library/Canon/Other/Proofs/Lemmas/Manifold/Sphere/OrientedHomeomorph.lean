import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Oriented manifolds that are spheres

The 3-sphere has a reversing symmetry, so an oriented manifold diffeomorphic to it is
oriented-homeomorphic to the standard one, whatever its orientation.

## Main results

* `Canon.ClosedOrientedManifold.areOrientedHomeomorphic_sphere_of_diffeomorph`
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

/-- An oriented manifold diffeomorphic to the 3-sphere is oriented-homeomorphic to the standard
one. -/
theorem areOrientedHomeomorphic_sphere_of_diffeomorph {M : ClosedOrientedManifold 3}
    (f : M.carrier ≃ₘ⟮(𝓡 3), (𝓡 3)⟯ SphereThree) :
    AreOrientedHomeomorphic M.orientation
      orientedSphereThree.orientation := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace M.carrier :=
    f.toHomeomorph.symm.surjective.connectedSpace f.toHomeomorph.symm.continuous
  obtain ⟨x₀⟩ := this.toNonempty
  have hb : ∀ y, Function.Bijective (differential (𝓡 3) (𝓡 3) f y) := fun y =>
    bijective_differential (f.isLocalDiffeomorph y) (by simp)
  have key : ∀ o : ManifoldOrientation (𝓡 3) SphereThree,
      PreservesOrientationAt M.orientation o f x₀ →
        AreOrientedHomeomorphic M.orientation o := fun o ho =>
    ⟨f.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
      (f.mdifferentiable (by simp)) fun y => PreservesOrientationAt.of_isPreconnected
        isPreconnected_univ (fun y _ => f.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hb y)
        (Set.mem_univ x₀) ho (Set.mem_univ y)⟩
  rcases preservesOrientationAt_or_neg (o' := ManifoldOrientation.sphere 3) (hb x₀) with hp | hn
  · exact key _ hp
  · obtain ⟨r, hr⟩ := exists_reversing_homeomorph_sphere (n := 3)
    exact (key _ hn).trans (AreOrientedHomeomorphic.symm ⟨r, hr⟩)

end Canon.ClosedOrientedManifold

end
