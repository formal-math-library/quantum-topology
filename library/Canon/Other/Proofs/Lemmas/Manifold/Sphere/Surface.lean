import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# The round spheres as oriented manifolds and surfaces

Round spheres are closed orientable topological manifolds, the 2-sphere is a surface of genus
zero, and a round sphere in a space is two-sided.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Canon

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

/-- The unit sphere of a normed space is two-sided there. -/
theorem isTwoSided_unitSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTwoSided (sphere (0 : E) 1) := by
  have hsh : IsOpen {v : E | 1 / 2 < ‖v‖ ∧ ‖v‖ < 3 / 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hn : ∀ (u : sphere (0 : E) 1) (t : Ioo (-1 : ℝ) 1),
      ‖(1 + (t : ℝ) / 2) • (u : E)‖ = 1 + (t : ℝ) / 2 := fun u t => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [t.2.1])]
  have hne : ∀ v : {v : E | 1 / 2 < ‖v‖ ∧ ‖v‖ < 3 / 2}, ‖(v : E)‖ ≠ 0 := fun v h => by
    have h2 := v.2.1
    rw [h] at h2
    norm_num at h2
  let h : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 ≃ₜ {v : E | 1 / 2 < ‖v‖ ∧ ‖v‖ < 3 / 2} :=
    { toFun := fun p => ⟨(1 + (p.2 : ℝ) / 2) • (p.1 : E), by
        simp only [mem_ofPred_eq, hn]
        constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
      invFun := fun v => (⟨‖(v : E)‖⁻¹ • (v : E), mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne v)])⟩,
        ⟨2 * (‖(v : E)‖ - 1), by constructor <;> linarith [v.2.1, v.2.2]⟩)
      left_inv := fun p => by
        have hp : (1 + (p.2 : ℝ) / 2) ≠ 0 := by linarith [p.2.2.1]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp [hn, smul_smul, inv_mul_cancel₀ hp]
        · simp only [hn]
          ring
      right_inv := fun v => Subtype.ext <| by
        change (1 + 2 * (‖(v : E)‖ - 1) / 2) • ‖(v : E)‖⁻¹ • (v : E) = v
        rw [show 1 + 2 * (‖(v : E)‖ - 1) / 2 = ‖(v : E)‖ by ring, smul_smul,
          mul_inv_cancel₀ (hne v), one_smul]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
          (Continuous.subtype_mk (by fun_prop) _)
        exact (continuous_subtype_val.norm.inv₀ hne).smul continuous_subtype_val }
  exact ⟨Subtype.val ∘ h, hsh.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding,
    fun u => by simp [h]⟩

end Canon

end
