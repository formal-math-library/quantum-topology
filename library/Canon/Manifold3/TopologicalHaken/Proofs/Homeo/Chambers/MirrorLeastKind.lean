/-
The components of a mirror surface of least measure with abelian edge groups.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorLeastDisc
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation

/-!
# Annuli and tori

A component of a mirror surface injects its fundamental group into the stabiliser of its edge.
When the stabilisers of edges are abelian, the manifold is orientable and the surface has least
measure, a component is neither a sphere nor a disc, so it is an annulus meeting the boundary in
its two rims or a torus inside.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.commute_component`: the groups of components are abelian.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.exists_annulus_or_torus`: the two kinds.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff unitInterval
open Canon (manifoldBoundary IsPi1Injective planeDisc)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

namespace MirrorSurface

/-- When loops fixing an edge commute, the fundamental group of a component is abelian. -/
theorem commute_component [PathConnectedSpace M] (S : MirrorSurface T B)
    (hab : ∀ e : V × V, T.Adj e.1 e.2 → ∀ g g' : FundamentalGroup M x₀, g • e = e → g' • e = e →
      Commute g g')
    {y₀ : M} (u : connectedComponentIn S.surface y₀)
    (a b : FundamentalGroup (connectedComponentIn S.surface y₀) u) : Commute a b := by
  revert u a b
  set C := connectedComponentIn S.surface y₀ with hC
  intro u a b
  have hCS : C ⊆ S.surface := connectedComponentIn_subset _ _
  obtain ⟨hCcl, hrest⟩ := S.isSurface.isClosed_component y₀
  have hinj : IsPi1Injective C :=
    isPi1Injective_of_isClosed_sdiff S.isPi1Injective hCS hCcl hrest
  let ι : C(C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let p := qmk (PathConnectedSpace.somePath x₀ (u : M))
  let f : FundamentalGroup C u → FundamentalGroup M x₀ := fun c =>
    FundamentalGroup.fromPath ((p.trans (FundamentalGroup.map ι u c).toPath).trans p.symm)
  have hmul : ∀ c d, f (c * d) = f c * f d := fun c d => by
    have hm : FundamentalGroup.map ι u (c * d) =
        FundamentalGroup.map ι u c * FundamentalGroup.map ι u d := map_mul _ c d
    simp only [f]
    rw [hm]
    show (p.trans ((FundamentalGroup.map ι u d).toPath.trans
        (FundamentalGroup.map ι u c).toPath)).trans p.symm =
      ((p.trans (FundamentalGroup.map ι u d).toPath).trans p.symm).trans
        ((p.trans (FundamentalGroup.map ι u c).toPath).trans p.symm)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc p.symm p, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hf : ∀ c, f c • S.edge.toFun u (hCS u.2) p = S.edge.toFun u (hCS u.2) p := fun c => by
    have e : (f c).toPath.trans p = p.trans (FundamentalGroup.map ι u c).toPath := by
      show ((p.trans _).trans p.symm).trans p = _
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have h := S.edge.map_loop (u : M) (hCS u.2) (f c) p
    rw [e] at h
    have h' : S.edge.toFun (u : M) (hCS u.2) (p.trans (FundamentalGroup.map ι u c).toPath) =
        S.edge.toFun u (hCS u.2) p := by
      induction c using Path.Homotopic.Quotient.ind with | mk η => ?_
      exact S.edge.map_path _ _ _ _ p (η.map continuous_subtype_val) fun t => hCS (η t).2
    exact (inv_smul_eq_iff.1 (h.symm.trans h')).symm
  have hcomm := hab _ (S.edge_adj _ _ p) _ _ (hf a) (hf b)
  have hcancel : Function.Injective f := fun c d h => hinj u <| by
    have h' := congrArg (fun q : Path.Homotopic.Quotient x₀ x₀ => p.symm.trans (q.trans p))
      (show (p.trans (FundamentalGroup.map ι u c).toPath).trans p.symm =
        (p.trans (FundamentalGroup.map ι u d).toPath).trans p.symm from h)
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc p.symm p,
      Path.Homotopic.Quotient.refl_trans] using h'
  exact hcancel (by rw [hmul, hmul]; exact hcomm)

/-- A component of a least mirror surface in an orientable irreducible manifold with π₁-injective
boundary is an annulus with its rims on the boundary or a torus off it, when loops fixing an edge
commute. -/
theorem IsLeast.exists_annulus_or_torus [T2Space M] [CompactSpace M] [PathConnectedSpace M]
    {S : MirrorSurface T B} (h : S.IsLeast) (hM : Canon.IsIrreducible M)
    (hor : Canon.IsOrientableManifold 3 M) (hbinj : IsPi1Injective (manifoldBoundary 3 M))
    (hab : ∀ e : V × V, T.Adj e.1 e.2 → ∀ g g' : FundamentalGroup M x₀, g • e = e → g' • e = e →
      Commute g g')
    {y₀ : M} (hy₀ : y₀ ∈ S.surface) :
    (∃ j : C(Circle × I, M), Function.Injective j ∧
        range j = connectedComponentIn S.surface y₀ ∧
        ∀ p, j p ∈ manifoldBoundary 3 M ↔ p.2 = 0 ∨ p.2 = 1) ∨
      (Disjoint (connectedComponentIn S.surface y₀) (manifoldBoundary 3 M) ∧
        Nonempty (connectedComponentIn S.surface y₀ ≃ₜ Circle × Circle)) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set C := connectedComponentIn S.surface y₀ with hC
  have hCs := S.isSurface.component y₀
  have hCconn : IsConnected C := isConnected_connectedComponentIn_iff.2 hy₀
  have : ConnectedSpace C := Subtype.connectedSpace hCconn
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCs.1.isCompact
  have hCman := hCs.isTopologicalManifoldWithBoundary
  obtain ⟨c, hc, -⟩ := hCs.isTwoSided.exists_collar (C := C) subset_rfl
    (by rw [Subtype.coe_preimage_self]; exact isOpen_univ)
  have : Nonempty C := ⟨⟨y₀, mem_connectedComponentIn hy₀⟩⟩
  have horC : Canon.IsOrientableManifold 2 C :=
    Canon.isOrientableManifold_two_of_prod_real hCman (hor.of_isOpenEmbedding hc)
  let u : C := ⟨y₀, mem_connectedComponentIn hy₀⟩
  have hcomm := S.commute_component hab u
  -- the group is not trivial, as there is no sphere and no disc
  have : Nontrivial (FundamentalGroup C u) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hπ
    obtain ⟨g, b, hT, -⟩ := horC.exists_isSurfaceOfType u
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · obtain ⟨φ⟩ := hT.nonempty_homeomorph_sphere hπ
      exact (S.noSphere y₀ hy₀).false φ
    · obtain ⟨φ⟩ := hT.nonempty_homeomorph_closedBall hb hπ
      exact (h.isEmpty_disc hM hbinj y₀).false
        ((Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp :
          closedBall (0 : ℂ) 1 ≃ₜ planeDisc).symm.trans φ.symm)
  rcases (manifoldBoundary 2 C).eq_empty_or_nonempty with hb | hb
  · refine Or.inr ⟨disjoint_left.2 fun z hz hzb => ?_, ?_⟩
    · exact notMem_empty _ (hb.subset ((hCs.mem_boundary_iff ⟨z, hz⟩).2 hzb))
    · exact TorusTheorem.nonempty_homeomorph_torus_of_commute horC
        (Canon.manifoldBoundary_eq_empty_iff.1 hb) hcomm
  · obtain ⟨E⟩ := horC.nonempty_homeomorph_annulus_of_commute hb fun a b => (hcomm a b).eq
    refine Or.inl ⟨⟨fun p => (E p : M), continuous_subtype_val.comp E.continuous⟩,
      Subtype.val_injective.comp E.injective, ?_, fun p => ?_⟩
    · show range (Subtype.val ∘ E) = C
      rw [range_comp, E.surjective.range_eq, image_univ, Subtype.range_coe]
    · show (E p : M) ∈ _ ↔ _
      rw [← hCs.mem_boundary_iff (E p), ← Canon.image_manifoldBoundary E,
        E.injective.mem_set_image, Canon.Annulus.mem_boundary_iff]
      exact or_congr (by simp) (by simp)

end MirrorSurface

end LowDimensionalTopology.Chambers
