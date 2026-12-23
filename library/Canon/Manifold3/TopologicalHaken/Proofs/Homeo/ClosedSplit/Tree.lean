/-
The models and the code of a closed splitting.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Finiteness
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.FibredModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Lattice
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Models
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Extend

/-!
# Codes of split closed manifolds

A closed manifold with a least torus decomposition, not empty, without commutative vertex groups
and adjacent small vertices has a finitely presented group acting on the tree of the cut with
standard models of the kinds of vertices.  So it has a modelled code whose vertices are of these
kinds.

## Main results

* `LowDimensionalTopology.ClosedSplit.exists_kindModels`
* `LowDimensionalTopology.ClosedSplit.exists_modelledCode_of_decomposition`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.Chambers LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter LowDimensionalTopology.Splitting

namespace LowDimensionalTopology.ClosedSplit

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
  (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
  (hnc : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g k : FundamentalGroup M x₀,
    g • v = v ∧ k • v = v ∧ ¬ Commute g k)
  (hadj : ∀ v w, (C.graph x₀).Adj v w → v ∈ smallVertices C x₀ → w ∉ smallVertices C x₀)
  (hO : Group.IsFinitelyPresented (FundamentalGroup M x₀))
include hM hirr hbdM h hne hC hleast hnc hadj hO

/-- **Standard models of the kinds at all vertices.** -/
theorem exists_kindModels :
    ∃ N : ∀ v, VertexModel (C.graph x₀)
        (1 : FundamentalGroup M x₀ →* Multiplicative (ZMod 2)) v,
      HasStandardModels N (smallVertices C x₀) (smallVertices C x₀) ∧
      ∀ v, IsKindModel (N v) (smallVertices C x₀) (smallVertices C x₀) := by
  classical
  obtain ⟨F⟩ : Nonempty (FibrationChoice M) := ⟨fun _ hP => hP.some⟩
  obtain ⟨fibre, hsp, hfib⟩ := exists_isRigidSplitting hM hirr hbdM h hne hC hleast F hnc hadj
  have hmark : ∀ v a, (C.graph x₀).Adj v a → ∃ ι : TorusEnd →* FundamentalGroup M x₀,
      Injective ι ∧ ∀ g, g ∈ ι.range ↔ g • v = v ∧ g • a = a :=
    fun v a hva => exists_edge_mark hM hirr hbdM h hne hC hva
  have hfin := exists_finite_edges (x₀ := x₀) h hC
  -- the fibre moves by conjugation
  have hequiv : ∀ (g : FundamentalGroup M x₀) v, v ∉ smallVertices C x₀ →
      fibre (g • v) = g * fibre v * g⁻¹ ∨ fibre (g • v) = (g * fibre v * g⁻¹)⁻¹ := fun g v _ => by
    rcases hfib v with ht | ⟨h1, hnone⟩
    · rcases hfib (g • v) with ht' | ⟨-, hnone'⟩
      · exact (ht.smul g).eq_or_inv hM hirr hbdM h hne hC ht'
      · exact absurd (ht.smul g) (hnone' _)
    · rcases hfib (g • v) with ht' | ⟨h1', -⟩
      · refine absurd ?_ (hnone (g⁻¹ * fibre (g • v) * g⁻¹⁻¹))
        have := ht'.smul g⁻¹
        rwa [inv_smul_smul] at this
      · exact .inl (by rw [h1', h1, mul_one, mul_inv_cancel])
  have hlattice : ∀ v ∉ smallVertices C x₀, fibre v = 1 →
      ∃ N : VertexModel (C.graph x₀) (1 : FundamentalGroup M x₀ →* Multiplicative (ZMod 2)) v,
        N.glued = N.vertex.ends ∧ N.vertex.fibre = 1 ∧ N.vertex.mirrors = [] ∧
        (∀ e ∈ N.vertex.ends, (N.vertex.mark e).isLeft = true) ∧ IsLatticeModel N.vertex ∧
        ∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm := by
    intro v hv hf
    have hnone : ∀ t, ¬ IsVertexFibre C F v t := by
      rcases hfib v with ht | ⟨-, hnone⟩
      · exact absurd hf fun h1 => one_ne_zero (ht.zpow_eq_one hM hirr hbdM h hne hC (m := 1)
          (by rw [h1, one_zpow]))
      · exact hnone
    obtain ⟨ρ, c, hρ⟩ := exists_latticeVertex_closed hM hirr hbdM h hne hC hsp hv hf hnone
    exact exists_lattice_model hsp hmark hfin hO hv hf ⟨ρ, c, hρ⟩
  have hfibred : ∀ v ∉ smallVertices C x₀, fibre v ≠ 1 →
      ∃ N : VertexModel (C.graph x₀) (1 : FundamentalGroup M x₀ →* Multiplicative (ZMod 2)) v,
        (∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm) ∧
        (∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ N.fibreVal ^ i = fibre v ^ j) ∧ IsVerticalKindModel N := by
    intro v hv hf
    have ht : IsVertexFibre C F v (fibre v) := (hfib v).resolve_right fun h1 => hf h1.1
    obtain ⟨c, N, ψ, -, hmodel, hfibN, hnd, hglued, hstd, hcomm⟩ :=
      exists_fibred_model hM hirr hbdM h hne hC ht hv
    exact ⟨N, hstd, hcomm, c, ψ, hmodel, hfibN, hnd, hglued⟩
  obtain ⟨N, hstd, hsmall, hlat, hvert⟩ := exists_models hsp hmark
    (fun g v hv => (hsp.smul_mem_small_iff g).2 hv) hequiv (fun s _ => hnc s) hlattice
    (Fib := fun v N => IsVerticalKindModel N) hfibred
  refine ⟨N, hstd, fun v => ?_⟩
  by_cases hv : v ∈ smallVertices C x₀
  · obtain ⟨hends, -, hf, hmir, ι, a, t, hι, hK, ha, ht⟩ := hsmall v hv
    exact .inl ⟨hv, hf, 0, hends, .inl ⟨hv, hmir, ι, a, t, hι, hK, ha, ht,
      fun g => ((N v).parity_eq g).trans rfl⟩⟩
  by_cases hf : fibre v = 1
  · obtain ⟨hge, hf', hmir, hlatM⟩ := hlat v hv hf
    exact .inr ⟨hv, .inl
      { fibre := hf'
        lattice := hlatM
        evenEnd := fun e he => (hstd.standard v).evenEnd e (hge.symm ▸ he)
        torsionFree := (hstd.standard v).torsionFree
        allMirrors := fun g _ hodd => absurd (((N v).parity_eq g).trans rfl) hodd
        mirrorsOdd := fun j hj => absurd (hmir ▸ hj) List.not_mem_nil }⟩
  · exact .inr ⟨hv, .inr (.inl (hvert v hv hf))⟩

/-- **A code modelled on the kinds of vertices.** -/
theorem exists_modelledCode_of_decomposition :
    ∃ (N : ∀ v, VertexModel (C.graph x₀)
        (1 : FundamentalGroup M x₀ →* Multiplicative (ZMod 2)) v)
      (c : PieceCode) (χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
      (Ψ : listedGroup c.1.toGraphCode.presentation ≃* FundamentalGroup M x₀)
      (pos : Fin c.1.toGraphCode.numVertices → Piece x₀ C.surfaceᶜ),
      IsModelledCode N (smallVertices C x₀) (smallVertices C x₀) c χc m Ψ pos ∧
      ∀ v, IsKindModel (N v) (smallVertices C x₀) (smallVertices C x₀) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨N, hstd, hkind⟩ := exists_kindModels hM hirr hbdM h hne hC hleast hnc hadj hO
  obtain ⟨c, χc, m, Ψ, pos, hc⟩ := exists_modelledCode
    (C.isTree_graph exists_nhds_loops_null) C.preservesAdj
    (C.noInversion exists_nhds_loops_null) (exists_finite_edges (x₀ := x₀) h hC) hstd
  exact ⟨N, c, χc, m, Ψ, pos, hc, hkind⟩

end LowDimensionalTopology.ClosedSplit

end
