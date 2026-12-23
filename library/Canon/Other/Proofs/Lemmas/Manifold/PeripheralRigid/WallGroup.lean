import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.FreeGroup
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedPunctured
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# The fundamental group of a wall

A compact connected surface with boundary is, once capped and punctured, an open surface, so its
fundamental group is free; so is that of a smooth two-sided surface each component of which meets
the boundary, at every point.

## Main results

* `Canon.IsSmoothTwoSidedSurface.isFreeGroup_fundamentalGroup`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- The fundamental group of a compact connected surface with boundary is free. -/
theorem IsTopologicalManifoldWithBoundary.isFreeGroup_of_manifoldBoundary_nonempty {S : Type}
    [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) (hb : (manifoldBoundary 2 S).Nonempty) (x : S) :
    IsFreeGroup (FundamentalGroup S x) := by
  have := h.t2Space
  have : LocallyPathConnectedSpace S := h.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨κ, _, ⟨B⟩⟩ := h.nonempty_circleBoundary
  have : Nonempty κ := by
    obtain ⟨y, hy⟩ := hb
    obtain ⟨i, -⟩ := mem_iUnion.1 (B.iUnion_circle.ge hy)
    exact ⟨i⟩
  have := B.connectedSpace_cappedSet
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface (B.manifoldInterior_cappedSet h)
  have : SecondCountableTopology B.cappedSet :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) B.cappedSet
  let U : TopologicalSpace.Opens B.cappedSet := ⟨B.puncturedSet, B.isOpen_puncturedSet⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B.puncturedSet :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  have : IsManifold (𝓡 2) ∞ B.puncturedSet := (inferInstance : IsManifold (𝓡 2) ∞ U)
  have := B.noncompactSpace_puncturedSet
  obtain ⟨e⟩ := B.nonempty_homotopyEquiv_puncturedSet
  obtain ⟨H⟩ := e.right_inv
  have : PathConnectedSpace B.puncturedSet := by
    have hj : ∀ p, Joined (e.toFun (e.invFun p)) p := fun p =>
      ⟨(H.evalAt p).cast (by simp) (by simp)⟩
    exact ⟨⟨e.toFun x⟩, fun p q => ((hj p).symm.trans
      ⟨(PathConnectedSpace.somePath (e.invFun p) (e.invFun q)).map e.toFun.continuous⟩).trans
        (hj q)⟩
  have : IsFreeGroup (FundamentalGroup B.puncturedSet (e.toFun x)) :=
    isFreeGroup_of_homotopic_isCompact (isCompact_range e.toFun.continuous)
      (r := e.toFun.comp e.invFun) (range_subset_iff.2 fun p => mem_range_self (e.invFun p))
      e.right_inv.symm _
  obtain ⟨c⟩ := e.nonempty_fundamentalGroup_mulEquiv x
  exact IsFreeGroup.ofMulEquiv c.symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- The fundamental group of a smooth two-sided surface, each component of which meets the
boundary, is free at every point. -/
theorem IsSmoothTwoSidedSurface.isFreeGroup_fundamentalGroup (hS : IsSmoothTwoSidedSurface S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) (y : S) :
    IsFreeGroup (FundamentalGroup S y) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hC := hS.component (y : M)
  set C := connectedComponentIn S (y : M)
  have : CompactSpace C := isCompact_iff_compactSpace.1 (hS.isClosed_component _).1.isCompact
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 y.2)
  have hb : (manifoldBoundary 2 C).Nonempty := by
    obtain ⟨z, hzC, hz⟩ := hmeet y y.2
    exact ⟨⟨z, hzC⟩, (hC.mem_boundary_iff _).2 hz⟩
  let y' : C := ⟨y, mem_connectedComponentIn y.2⟩
  have := hC.isTopologicalManifoldWithBoundary.isFreeGroup_of_manifoldBoundary_nonempty hb y'
  -- loops at a point stay in its component
  let ι : C(C, S) := ⟨fun z => ⟨z, connectedComponentIn_subset S y z.2⟩, by fun_prop⟩
  have hin : ∀ {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (g : C(T, S)) (t₀ : T),
      g t₀ = y → ∀ t, (g t : M) ∈ C := fun g t₀ h0 t =>
    (isPreconnected_range (continuous_subtype_val.comp g.continuous)).subset_connectedComponentIn
      ⟨t₀, congrArg Subtype.val h0⟩ (range_subset_iff.2 fun s => (g s).2) (mem_range_self t)
  let φ := FundamentalGroup.map ι y'
  refine IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective φ ⟨fun α β h => ?_, fun γ => ?_⟩)
  · induction α using Path.Homotopic.Quotient.ind with | mk a => ?_
    induction β using Path.Homotopic.Quotient.ind with | mk b => ?_
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 h
    exact Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun q => ⟨F q, hin F.toContinuousMap (0, 0) (F.source 0) q⟩
        continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
        map_zero_left := fun t => Subtype.ext (congrArg (fun z : S => (z : M)) (F.apply_zero t))
        map_one_left := fun t => Subtype.ext (congrArg (fun z : S => (z : M)) (F.apply_one t))
        prop' := fun t s hs => Subtype.ext (congrArg (fun z : S => (z : M)) (F.prop' t s hs)) }⟩
  · induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ⟨⟨fun t => ⟨a t, hin a.toContinuousMap 0 a.source t⟩,
        (continuous_subtype_val.comp a.continuous).subtype_mk _⟩,
        Subtype.ext (congrArg (fun z : S => (z : M)) a.source),
          Subtype.ext (congrArg (fun z : S => (z : M)) a.target)⟩),
      congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)⟩

end Canon

end
