import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat

/-!
# Injective edges from retreating discs

A side into whose edge discs retreat from a set around it has injective edge.

## Main results

* `Canon.Sutured.hasInjectiveEdge_of_discsRetreat`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Sutured

/-- A side into whose edge discs retreat from a set containing it has injective edge. -/
theorem hasInjectiveEdge_of_discsRetreat {N : Type} [TopologicalSpace N] {k : N → ℝ}
    {S : Set N} (hr : Chartwise.DiscsRetreat S {x | k x = 0}) (hS : {x | 0 ≤ k x} ⊆ S) :
    Chartwise.HasInjectiveEdge k := fun F γ hF hFk hγ => by
  set L := Complex.orthonormalBasisOneI.repr
  have hc : MapsTo L (closedBall (0 : ℂ) 1) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun z hz => mem_closedBall_zero_iff.2 (by
      rw [L.norm_map]
      exact mem_closedBall_zero_iff.1 hz)
  let r : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun p => ⟨L.symm p, mem_sphere_zero_iff_norm.2 (by
      rw [L.symm.norm_map]
      exact mem_sphere_zero_iff_norm.1 p.2)⟩, by fun_prop⟩
  let s : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨L z, mem_sphere_zero_iff_norm.2 (by rw [L.norm_map, Circle.norm_coe])⟩, by fun_prop⟩
  let γS : C(Circle, S) := ⟨fun z => ⟨(γ (s z)).1, hS (γ (s z)).2.ge⟩,
    (continuous_subtype_val.comp (γ.continuous.comp s.continuous)).subtype_mk _⟩
  have h := hr.nullhomotopic (γ.comp s) γS (fun _ => rfl) (Chartwise.nullhomotopic_of_disc
    (f := F ∘ L) (hF.comp L.continuous.continuousOn hc) (fun z hz => hS (hFk _ (hc hz))) γS
    fun z => hγ (s z))
  rw [show γ = (γ.comp s).comp r from
    ContinuousMap.ext fun p => congrArg γ (Subtype.ext (L.apply_symm_apply p.1).symm)]
  exact h.comp_left r

end Canon.Sutured

end
