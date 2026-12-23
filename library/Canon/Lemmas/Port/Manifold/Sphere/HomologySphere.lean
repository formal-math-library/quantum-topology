import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Manifold.Sphere.Surface
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Notions.Manifold.HomologySphere

/-!
# The 3-sphere is an integral homology sphere

The 3-sphere is closed, connected, orientable and simply connected, so its first homology
vanishes.
-/

namespace Port

lemma isIntegralHomologySphere_sphereThree : IsIntegralHomologySphere SphereThree := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  refine ⟨⟨isClosedTopologicalManifold_sphere, inferInstance, isOrientableManifold_sphere⟩,
    fun x => ?_⟩
  have : Subsingleton (FundamentalGroup SphereThree x) := inferInstance
  exact Function.Surjective.subsingleton
    (f := fun g : FundamentalGroup SphereThree x => Additive.ofMul (Abelianization.of g))
    (Additive.ofMul.surjective.comp Quot.mk_surjective)

end Port
