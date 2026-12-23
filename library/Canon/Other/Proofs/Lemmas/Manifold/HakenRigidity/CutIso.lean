import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.FrameBand
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.CoreIso
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.HalfSpaceModel
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.TreePullback
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer

/-!
# Corresponding cuts from an isomorphism of fundamental groups

An isomorphism of the fundamental groups of closed irreducible 3-manifolds, the second with a
smooth incompressible surface, gives a surface in the first with the same tree. A homeomorphism
of the surfaces that induces the isomorphism of their groups gives a correspondence of the path
classes of the two cut manifolds; maps that induce the correspondence induce the isomorphism.

## Main results

* `Canon.exists_cutIso`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- An isomorphism of fundamental groups gives corresponding cuts. -/
theorem exists_cutIso
    (M N : ClosedOrientedManifold 3) (hMc : ConnectedSpace M.carrier)
    (hNc : ConnectedSpace N.carrier) (hirr : IsIrreducible M.carrier) :
    letI := spaceHalfCharts M.carrier
    letI := spaceHalfCharts N.carrier
    haveI := isManifold_spaceHalfCharts M.carrier
    haveI := isManifold_spaceHalfCharts N.carrier
    ∀ (S : Set N.carrier) (hS : IsSmoothTwoSidedSurface S), IsConnected S → IsPi1Injective S →
      IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∀ (x : M.carrier) (y : N.carrier)
        (e : FundamentalGroup M.carrier x ≃* FundamentalGroup N.carrier y),
        ∃ (F : Set M.carrier) (hF : IsSmoothTwoSidedSurface F) (D : CutFrame F)
          (D' : CutFrame S) (g : F ≃ₜ S) (ε : F → Bool)
          (b : (D.surfaceBand hF.1).edge ≃ₜ (D'.surfaceBand hS.1).edge),
          IsConnected F ∧ IsPi1Injective F ∧
          IsEmpty (F ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsLocallyConstant ε ∧
          (∀ q, |(q.2 : ℝ)| = 1 →
            ∀ hq : (D.surfaceBand hF.1).band q ∈ (D.surfaceBand hF.1).edge,
            (b ⟨_, hq⟩ : N.carrier) =
              (D'.surfaceBand hS.1).band (g q.1, SurfaceBand.turn (ε q.1) q.2)) ∧
          ∃ Θ : BoundaryPathIso
            (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core)
            (ContinuousMap.inclusion (D'.surfaceBand hS.1).edge_subset_core) (b : C(_, _)),
          ∀ Φ : C(M.carrier, N.carrier),
            (∀ q, |(q.2 : ℝ)| ≤ 1 → Φ ((D.surfaceBand hF.1).band q) =
              (D'.surfaceBand hS.1).band (g q.1, SurfaceBand.turn (ε q.1) q.2)) →
            (∀ (x y : (D.surfaceBand hF.1).edge)
              (γ : Path.Homotopic.Quotient
                (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core x)
                (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core y))
              (hx : Φ x = b x) (hy : Φ y = b y),
              ((γ.map ⟨Subtype.val, continuous_subtype_val⟩).map Φ) =
                ((Θ.toEquiv x y γ).map ⟨Subtype.val, continuous_subtype_val⟩).cast hx hy) →
            InducesOnFundamentalGroup Φ e.toMonoidHom := by
  let := spaceHalfCharts M.carrier
  let := spaceHalfCharts N.carrier
  have := isManifold_spaceHalfCharts M.carrier
  have := isManifold_spaceHalfCharts N.carrier
  intro S hS hSconn hinj hsph x₀ y₀ e
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have : IsManifold (𝓡 3) 1 N.carrier := IsManifold.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have horM := isOrientableManifold_of_manifoldOrientation M.orientation
  have horN := isOrientableManifold_of_manifoldOrientation N.orientation
  have hMi : manifoldInterior 3 M.carrier = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hNi : manifoldInterior 3 N.carrier = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hMb := manifoldBoundary_eq_empty_iff.2 hMi
  have hNb := manifoldBoundary_eq_empty_iff.2 hNi
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSconn
  have hSi : manifoldInterior 2 S = univ := manifoldBoundary_eq_empty_iff.1
    (image_eq_empty.1 (hS.boundary_eq.trans (by rw [hNb, inter_empty])))
  obtain ⟨D'⟩ := hS.nonempty_cutFrame
  -- the surface of the pulled back tree
  obtain ⟨C', hC'⟩ := hS.isTwoSided.exists_twoSidedCut hS.1.isCompact
  subst hC'
  obtain ⟨s⟩ := (inferInstance : Nonempty C'.surface)
  have := C'.infinite_fundamentalGroup horN hSi hsph s
  obtain ⟨C, hF, hFpath, hFinj, hFsph, f, hf, hfb, hfadj⟩ := exists_surface_of_mulEquiv hMb hirr
    (hirr.subsingleton_piTwo horM) hNi C' hSi hinj hsph s e
  obtain ⟨D⟩ := hF.nonempty_cutFrame
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hFpath.isConnected
  have hFi : manifoldInterior 2 C.surface = univ := manifoldBoundary_eq_empty_iff.1
    (image_eq_empty.1 (hF.boundary_eq.trans (by rw [hMb, inter_empty])))
  -- both surfaces are labelled by the tree of the second
  let : MulAction (FundamentalGroup M.carrier x₀) (Piece y₀ C'.surfaceᶜ) :=
    MulAction.compHom _ e.toMonoidHom
  obtain ⟨Lc, Ls, -, hadj, hsides, hfibre⟩ := C.exists_labellings_of_injective
    (T := C'.graph y₀) f hf hfb.injective fun _ _ huv => (hfadj _ _).2 huv
  have : LocallyPathConnectedSpace N.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : PathConnectedSpace N.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := N.carrier)
  have hcores := SurfaceBand.exists_core_boundaryPathIso_of_tree e hMi hNi
    (D.surfaceBand hF.1) (D'.surfaceBand hS.1) hMb hNb hFpath hFinj hinj (fun _ _ => rfl)
    (C'.isTree_graph hloc) hadj hsides hfibre
    (fun z hz q => C'.adj_ends hloc (Piece.of hz q))
    (C'.hasSides (exists_isOpen_isSimplyConnected_of_model (𝓡 3))) (C'.exists_path_of_ends_eq hloc)
    (fun a a' h => C'.exists_ends_eq_of_adj h) fun z w ψ => by
      have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
      have : CompactSpace C'.surface := isCompact_iff_compactSpace.1 C'.isCompact
      have hoF := isOrientableManifold_two_of_prod_real
        (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hFi)
        (horM.of_isOpenEmbedding C.isOpenEmbedding)
      have := hoF.infinite_fundamentalGroup hFi hFsph z
      exact exists_homeomorph_inducing ⟨inferInstance, inferInstance, inferInstance, hFi⟩
        ⟨inferInstance, inferInstance, inferInstance, hSi⟩ hoF
        (isOrientableManifold_two_of_prod_real
          (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hSi)
          (horN.of_isOpenEmbedding C'.isOpenEmbedding)) ψ
  refine hcores.elim fun g h => h.elim fun δ h => h.elim fun b h => ?_
  exact ⟨C.surface, hF, D, D', g, fun _ => δ, b, hFpath.isConnected, hFinj, hFsph,
    IsLocallyConstant.const δ, h.1, h.2⟩

end Canon

end
