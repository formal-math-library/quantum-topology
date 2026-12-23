import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.HomologySphere

/-!
# The 3-sphere is an integral homology sphere

The 3-sphere is closed, connected, orientable and simply connected, so its first homology
vanishes.
-/

namespace Canon

lemma isIntegralHomologySphere_sphereThree : IsIntegralHomologySphere SphereThree := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  refine ⟨⟨isClosedTopologicalManifold_sphere, inferInstance, isOrientableManifold_sphere⟩,
    fun x => ?_⟩
  have : Subsingleton (FundamentalGroup SphereThree x) := inferInstance
  exact Function.Surjective.subsingleton
    (f := fun g : FundamentalGroup SphereThree x => Additive.ofMul (Abelianization.of g))
    (Additive.ofMul.surjective.comp Quot.mk_surjective)

end Canon
