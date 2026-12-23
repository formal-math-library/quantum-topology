import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.Surface
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface

/-!
# The round spheres as oriented manifolds and surfaces

Round spheres are closed orientable topological manifolds, the 2-sphere is a surface of genus
zero, and a round sphere in a space is two-sided.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Port

variable {n : ℕ}

theorem isOrientableManifold_sphere [NeZero n] :
    IsOrientableManifold n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere n)

/-- The round 2-sphere is the closed surface of genus zero. -/
theorem isSurfaceOfType_sphere :
    IsSurfaceOfType 0 0 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have hb : manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  refine ⟨isOrientableManifold_sphere, inferInstance, inferInstance, ⟨?_⟩, fun x => ?_⟩
  · have : IsEmpty (manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
      rw [hb]
      infer_instance
    have : IsEmpty (ConnectedComponents
        (manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
      ⟨fun c => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim x⟩
    exact Equiv.equivOfIsEmpty _ _
  · have : Subsingleton (AbelianizedFundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) :=
      Function.Surjective.subsingleton (f := abelianizedClass)
        fun a => by obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul a); exact ⟨b, hb⟩
    have : IsEmpty (Fin (2 * 0 + (0 - 1))) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

end Port

end
