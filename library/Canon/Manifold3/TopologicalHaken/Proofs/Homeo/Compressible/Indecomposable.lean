/-
Pieces with injective boundary do not split freely.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.BoundaryTrace
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Vertices
import Canon.Lemmas.GroupTheory.TreeAction.FiniteQuotient
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed

/-!
# Indecomposable pieces

Let an irreducible compact 3-manifold act on a tree with free edges through its fundamental group,
the groups of its boundary components fixing vertices.  The surface dual to the action may be
taken off the boundary, injective and without spheres that bound balls; its groups fix edges, so
are trivial, so its components are spheres, and there are none.  So a vertex is fixed.  In
particular the group fixes a vertex in each such tree when the boundary is injective and the
groups of its components do.

## Main results

* `LowDimensionalTopology.exists_forall_smul_eq_of_boundary`: elliptic boundary gives a fixed vertex.
* `LowDimensionalTopology.fixesVertexInTrees_fundamentalGroup`: pieces with injective boundary.
-/

noncomputable section

open Set Metric TreeAction
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace LowDimensionalTopology

open Canon

variable {M : Type} [TopologicalSpace M]

/-- A labelling of each component is one of the whole set. -/
theorem nonempty_labelling_of_components {x₀ : M} {V : Type*}
    {act : FundamentalGroup M x₀ → V → V} {B : Set M}
    (h : ∀ b ∈ B, Nonempty (Labelling act (connectedComponentIn B b))) :
    Nonempty (Labelling act B) := by
  classical
  let pick : ∀ K : Set M, (∃ b ∈ B, connectedComponentIn B b = K) → Labelling act K :=
    fun K hK => hK.choose_spec.2 ▸ (h _ hK.choose_spec.1).some
  refine ⟨⟨fun x hx p => (pick _ ⟨x, hx, rfl⟩).toFun x (mem_connectedComponentIn hx) p,
    fun x hx g p => (pick _ ⟨x, hx, rfl⟩).map_loop x (mem_connectedComponentIn hx) g p,
    fun x y hx hy p η hη => ?_⟩⟩
  have hxy : ∀ t, η t ∈ connectedComponentIn B x := fun t =>
    (isPreconnected_range η.continuous).subset_connectedComponentIn ⟨0, η.source⟩
      (range_subset_iff.2 hη) (mem_range_self t)
  have hK : connectedComponentIn B x = connectedComponentIn B y :=
    connectedComponentIn_eq (η.target ▸ hxy 1)
  have key : ∀ (K : Set M) (hKe : ∃ b ∈ B, connectedComponentIn B b = K) (hyK : y ∈ K),
      K = connectedComponentIn B x →
      (pick K hKe).toFun y hyK (p.trans (.mk η)) =
        (pick _ ⟨x, hx, rfl⟩).toFun x (mem_connectedComponentIn hx) p := by
    rintro K hKe hyK rfl
    exact (pick _ _).map_path x y _ _ p η hxy
  exact key _ ⟨y, hy, rfl⟩ _ hK.symm

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Elliptic boundary gives a fixed vertex** in a tree with free edges, for an irreducible
compact 3-manifold. -/
theorem exists_forall_smul_eq_of_boundary (hirr : Canon.IsIrreducible M) {x₀ : M} {V : Type}
    [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V}
    (hT : IsFreeOnEdges (FundamentalGroup M x₀) T)
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (manifoldBoundary 3 M)) :
    ∃ v : V, ∀ g : FundamentalGroup M x₀, g • v = v := by
  by_contra! hno
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T := fun g x y h hx hy => by
    have hg := hT.eq_one h (g := g) (by rw [hx, hy]; exact Sym2.eq_swap)
    rw [hg, one_smul] at hx
    exact h.ne hx
  obtain ⟨S, hS, ⟨z, hz⟩, hbd, ⟨-, hinj⟩, hred⟩ :=
    exists_reduced_surface_of_action hT.isTree (fun g _ _ h => hT.adj g h) hinv L₀ (Or.inr rfl)
      hno
  obtain ⟨Ls⟩ := hS.surface
  set C := connectedComponentIn S z
  have hC := hS.smooth.component z
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hprop := hC.isProperlyEmbeddedSurface
  have hCbd : manifoldBoundary 2 C = ∅ := image_eq_empty.1
    (hprop.boundary_eq.trans (eq_empty_of_forall_notMem fun x hx =>
      hbd.le ⟨connectedComponentIn_subset S z hx.1, hx.2⟩))
  have hm := hC.isTopologicalManifoldWithBoundary
  have := isCompact_iff_compactSpace.1 hC.1.isCompact
  have := hm.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 ⟨⟨z, hzC⟩, isPreconnected_connectedComponentIn⟩
  have hp : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  -- the group of the component fixes an edge
  have hπ : Subsingleton (FundamentalGroup C (⟨z, hzC⟩ : C)) := by
    refine subsingleton_of_forall_eq 1 fun γ => (hinj.connectedComponentIn z _) ?_
    rw [map_one]
    induction γ using Path.Homotopic.Quotient.ind with
    | _ ℓ =>
      set p : Quotient x₀ z := .mk (@PathConnectedSpace.somePath M _
        (pathConnectedSpace_iff_connectedSpace.2 inferInstance) x₀ z)
      let l : Path z z := ℓ.map continuous_subtype_val
      set g : FundamentalGroup M x₀ :=
        FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm)
      have hgp : g.toPath.trans p = p.trans (.mk l) := by
        show ((p.trans (.mk l)).trans p.symm).trans p = _
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      have hfix := Ls.map_loop z hz g p
      rw [hgp, Ls.map_path z z hz hz p l fun t => connectedComponentIn_subset S z (ℓ t).2] at hfix
      set e := Ls.toFun z hz p
      have h1 : g⁻¹ = 1 := hT.eq_one e.2
        (congrArg (fun e : {e : V × V // T.Adj e.1 e.2} => s(e.1.1, e.1.2)) hfix.symm)
      rw [inv_eq_one] at h1
      show Path.Homotopic.Quotient.mk l = Path.Homotopic.Quotient.refl z
      have h2 : g.toPath = Quotient.refl x₀ := congrArg FundamentalGroup.toPath h1
      rw [h2, Path.Homotopic.Quotient.refl_trans] at hgp
      calc Path.Homotopic.Quotient.mk l = (p.symm.trans p).trans (.mk l) := by
            rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        _ = p.symm.trans p := by rw [Path.Homotopic.Quotient.trans_assoc, ← hgp]
        _ = _ := Path.Homotopic.Quotient.symm_trans p
  have : SimplyConnectedSpace C := simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ => by
    have : Subsingleton (FundamentalGroup C y) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (hp.somePath (⟨z, hzC⟩ : C) y)).toEquiv.symm.subsingleton
    exact Path.Homotopic.Quotient.eq.1
      (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_simplyConnected (manifoldBoundary_eq_empty_iff.1 hCbd)
  exact (hred z hz).1 ⟨φ⟩ (hirr.2 _ ⟨φ⟩ hC.isTwoSided)

/-- **A piece with injective boundary does not split freely**: its group fixes a vertex in each
tree with free edges when the groups of its boundary components do. -/
theorem fixesVertexInTrees_fundamentalGroup (hirr : Canon.IsIrreducible M)
    (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M))
    (hF : ∀ b (hb : b ∈ manifoldBoundary 3 M), FixesVertexInTrees
      (FundamentalGroup (connectedComponentIn (manifoldBoundary 3 M) b)
        ⟨b, mem_connectedComponentIn hb⟩)) (x₀ : M) :
    FixesVertexInTrees (FundamentalGroup M x₀) := fun V _ T hT => by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hm : TopManifold.IsTopologicalManifold 3 M :=
    .ofOther isTopologicalManifoldWithBoundary_of_chartedSpace
  have hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) :=
    hm.boundary_eq_other ▸ hm.isTopologicalManifold_boundary.toOther
  have := hsur.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨L₀⟩ := nonempty_labelling_of_components
    (act := fun (g : FundamentalGroup M x₀) (v : V) => g • v) fun b hb => by
      have hmem := mem_connectedComponentIn hb
      have hpc : IsPathConnected (connectedComponentIn (manifoldBoundary 3 M) b) := by
        rw [connectedComponentIn_eq_image hb]
        have h : IsPathConnected (connectedComponent (⟨b, hb⟩ : manifoldBoundary 3 M)) :=
          isOpen_connectedComponent.isConnected_iff_isPathConnected.1 isConnected_connectedComponent
        exact h.image continuous_subtype_val
      let γ : Path x₀ b := PathConnectedSpace.somePath x₀ b
      let f : FundamentalGroup (connectedComponentIn (manifoldBoundary 3 M) b) ⟨b, hmem⟩ →*
          FundamentalGroup M x₀ :=
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
            C(connectedComponentIn (manifoldBoundary 3 M) b, M)) ⟨b, hmem⟩)
      have hf : Function.Injective f :=
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp
          (hinj.connectedComponentIn b _)
      obtain ⟨v, hv⟩ := @hF b hb V (MulAction.compHom V f) T (hT.comap f hf)
      refine Manifold3.CyclicSurgery.nonempty_labelling_of_fixed hpc hmem (.mk γ) (v := v)
        fun l hl => ?_
      let l' : Path (⟨b, hmem⟩ : connectedComponentIn (manifoldBoundary 3 M) b) ⟨b, hmem⟩ :=
        ⟨⟨fun t => ⟨l t, hl t⟩, l.continuous.subtype_mk hl⟩, Subtype.ext l.source,
          Subtype.ext l.target⟩
      have := hv (FundamentalGroup.fromPath (.mk l'))
      exact (congrArg (· • v) (congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.trans_assoc _ _ _))).trans this
  exact exists_forall_smul_eq_of_boundary hirr hT L₀

end LowDimensionalTopology

end
