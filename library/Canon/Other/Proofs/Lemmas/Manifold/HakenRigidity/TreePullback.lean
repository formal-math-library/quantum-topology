import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.TreeIso

/-!
# The surface of an isomorphism of fundamental groups

An isomorphism of fundamental groups pulls the tree of an incompressible surface back to an action
on a tree. The surface of that action has an isomorphic tree, equivariantly.

## Main results

* `Canon.exists_surface_of_mulEquiv`
-/

noncomputable section

open Set Metric Topology MulAction
open scoped Manifold ContDiff Topology.Homotopy

namespace Canon

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ConnectedSpace N]

/-- An isomorphism from the group of a closed irreducible 3-manifold to that of a 3-manifold with
an incompressible surface gives a surface whose tree is isomorphic, equivariantly, to the tree of
that surface. -/
theorem exists_surface_of_mulEquiv (hbd : manifoldBoundary 3 M = ∅) (hirr : IsIrreducible M)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) (hN : manifoldInterior 3 N = univ)
    (D : TwoSidedCut N) [ConnectedSpace D.surface]
    (hD : manifoldInterior 2 D.surface = univ) (hDi : IsPi1Injective D.surface)
    (hDs : IsEmpty (D.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (s : D.surface)
    [Infinite (FundamentalGroup D.surface s)] {x₀ : M} {y₀ : N}
    (e : FundamentalGroup M x₀ ≃* FundamentalGroup N y₀) :
    ∃ C : TwoSidedCut M, IsSmoothTwoSidedSurface C.surface ∧ IsPathConnected C.surface ∧
      IsPi1Injective C.surface ∧
      IsEmpty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∃ f : Piece x₀ C.surfaceᶜ → Piece y₀ D.surfaceᶜ,
        (∀ g P, f (g • P) = e g • f P) ∧ Function.Bijective f ∧
          ∀ u v, (D.graph y₀).Adj (f u) (f v) ↔ (C.graph x₀).Adj u v := by
  let : MulAction (FundamentalGroup M x₀) (Piece y₀ D.surfaceᶜ) :=
    MulAction.compHom _ e.toMonoidHom
  have hNm : IsTopologicalManifoldWithBoundary 3 N :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hN
  have := hNm.locallyPathConnectedSpace
  have hSm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hD
  have := hSm.locallyPathConnectedSpace
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace D.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : N, ∃ U ∈ 𝓝 x, ∀ (a : N) (l : Path a a), range l ⊆ U →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hNm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  have : CompactSpace D.surface := isCompact_iff_compactSpace.1 D.isCompact
  refine exists_surface_of_action_edgeStabilizer hbd hirr hπ₂ (D.isTree_graph hloc)
    (fun g _ _ h => D.preservesAdj (e g) h) (fun g _ _ h => D.noInversion hloc (e g) h)
    (fun v => ?_) (fun a b c d h h' => ?_) ⟨inferInstance, inferInstance, inferInstance, hD⟩ s
    fun u v h => ?_
  · obtain ⟨k, hk⟩ := D.exists_smul_ne hN hD hDi hDs v
    obtain ⟨g, rfl⟩ := e.surjective k
    exact ⟨g, hk⟩
  · obtain ⟨k, hk⟩ := D.exists_smul_sym2_eq hloc h h'
    obtain ⟨g, rfl⟩ := e.surjective k
    exact ⟨g, hk⟩
  · obtain ⟨w, hw⟩ : ∃ w, stabilizer (FundamentalGroup N y₀) u ⊓ stabilizer _ v =
        stabilizer (FundamentalGroup N y₀) w := by
      rcases (D.graph_adj_iff hloc).1 h with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
      exacts [⟨w, D.stabilizer_ends hloc w⟩,
        ⟨w, (inf_comm _ _).trans (D.stabilizer_ends hloc w)⟩]
    obtain ⟨ι⟩ := D.nonempty_mulEquiv_stabilizer hDi w s
    have hmap : (stabilizer (FundamentalGroup M x₀) u ⊓ stabilizer _ v).map e.toMonoidHom =
        stabilizer (FundamentalGroup N y₀) w := by
      rw [← hw]
      ext k
      obtain ⟨g, rfl⟩ := e.surjective k
      rw [Subgroup.mem_map_equiv, e.symm_apply_apply]
      rfl
    exact ⟨(e.subgroupMap _).trans ((MulEquiv.subgroupCongr hmap).trans ι)⟩

end Canon

end
