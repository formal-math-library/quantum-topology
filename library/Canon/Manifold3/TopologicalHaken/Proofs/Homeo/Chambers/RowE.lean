/-
The splitting with chambers of the extended group of the double of a manifold.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Finiteness

/-!
# From a torus decomposition of the double to a tree of chambers

The tree of a least torus decomposition of a double, under the conditions that make it a rigid
splitting, gives one of the group extended by the flip, and that one has a tree of chambers.

## Main results

* `LowDimensionalTopology.Chambers.exists_splitting_chamberTree`: the splitting and its chambers.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open LowDimensionalTopology.Splitting (IsRigidSplitting)

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **A least torus decomposition of a double gives a splitting with chambers.** -/
theorem exists_splitting_chamberTree {D : Doubling X M} {a₀ : D.seam}
    (hseam : D.seam = manifoldBoundary 3 X) (hbdM : manifoldBoundary 3 M = ∅)
    (hirrM : Manifold3.IsIrreducible M) (horM : Canon.IsOrientableManifold 3 M)
    (hirr : Canon.IsIrreducible X) (hor : Canon.IsOrientableManifold 3 X)
    (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (hnc : ∀ x : manifoldBoundary 3 X, ¬ IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range)
    {𝒯 : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty)
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) {CM : TwoSidedCut M}
    (hCM : CM.surface = ⋃₀ 𝒯) (F : FibrationChoice M)
    (hncM : ∀ v : Piece (D.base a₀) CM.surfaceᶜ, ∃ g k : FundamentalGroup M (D.base a₀),
      g • v = v ∧ k • v = v ∧ ¬ Commute g k)
    (hadjM : ∀ v w, (CM.graph (D.base a₀)).Adj v w → v ∈ smallVertices CM (D.base a₀) →
      w ∉ smallVertices CM (D.base a₀)) :
    ∃ (W : Type) (_ : MulAction (D.FlipGroup a₀) W) (T : SimpleGraph W) (small : Set W)
      (fibre : W → D.FlipGroup a₀) (ι : Piece (D.base a₀) CM.surfaceᶜ → W),
      IsRigidSplitting
          (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
          T small fibre ∧ Injective ι ∧
        (∀ v, ι v ∈ small ↔ v ∈ smallVertices CM (D.base a₀)) ∧
        (∀ w, (w ∉ small ∨ ∃ g z, T.Adj w z ∧ (SemidirectProduct.inl g : D.FlipGroup a₀) • w = w ∧
          (SemidirectProduct.inl g : D.FlipGroup a₀) • z ≠ z) → ∃ v, ι v = w) ∧
        (∀ g v, (SemidirectProduct.inl g : D.FlipGroup a₀) • ι v = ι v ↔ g • v = v) ∧
        (∀ v, ∃ t, fibre (ι v) = SemidirectProduct.inl t ∧
          (IsVertexFibre CM F v t ∨ t = 1 ∧ ∀ t', ¬ IsVertexFibre CM F v t')) ∧
        (∃ s : Set W, s.Finite ∧ ∀ x : W, ∃ g : D.FlipGroup a₀, g • x ∈ s) ∧
        (∃ s : Set (W × W), s.Finite ∧
          ∀ x y : W, T.Adj x y → ∃ g : D.FlipGroup a₀, (g • x, g • y) ∈ s) ∧
        (∀ v, ∃ ν : Piece (D.base a₀) CM.surfaceᶜ → W,
          (∀ a, (CM.graph (D.base a₀)).Adj v a → T.Adj (ι v) (ν a)) ∧
          (∀ a b, (CM.graph (D.base a₀)).Adj v a → (CM.graph (D.base a₀)).Adj v b →
            ν a = ν b → a = b) ∧
          (∀ z, T.Adj (ι v) z → ∃ a, (CM.graph (D.base a₀)).Adj v a ∧ ν a = z) ∧
          ∀ g a, g • v = v →
            (SemidirectProduct.inl g : D.FlipGroup a₀) • ν a = ν (g • a)) ∧
        Nonempty (ChamberTree D a₀ T) := by
  have hM : Manifold.IsOrientableB (𝓡∂ 3) M :=
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold horM
  have hbd : (𝓡∂ 3).boundary M = ∅ := by rw [← Canon.manifoldBoundary_eq_boundary]; exact hbdM
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨fib, hsp, hfib⟩ :=
    exists_isRigidSplitting hM hirrM hbd h hne hCM hleast F hncM hadjM
  obtain ⟨sE, hsE⟩ := exists_finite_edges (x₀ := D.base a₀) h hCM
  -- the graph has an edge, so each vertex has one
  obtain ⟨S, hS⟩ := hne
  obtain ⟨p, hp⟩ :=
    (NormalSurfaces.TorusFamily.nonempty_homeomorph
      (NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hS)).map fun e => e (1, 1)
  have hpC : p ∈ CM.surface := hCM.ge ⟨S, hS, hp⟩
  let e : Piece (D.base a₀) CM.surface :=
    Piece.of hpC (.mk (PathConnectedSpace.somePath (D.base a₀) p))
  have hedge := CM.adj_ends exists_nhds_loops_null e
  have : Nontrivial (Piece (D.base a₀) CM.surfaceᶜ) := ⟨_, _, hedge.ne⟩
  have hV : ∃ s : Set (Piece (D.base a₀) CM.surfaceᶜ), s.Finite ∧
      ∀ v, ∃ g : FundamentalGroup M (D.base a₀), g • v ∈ s := by
    refine ⟨_, sE.finite_toSet.image Prod.fst, fun v => ?_⟩
    obtain ⟨b, hb⟩ := hsp.isTree.connected.preconnected.exists_adj_of_nontrivial v
    obtain ⟨g, hg⟩ := hsE v b hb
    exact ⟨g, _, hg, rfl⟩
  obtain ⟨W, act, T, small, fibre, ι, hW, hι, hsmall, hrep, hstab, hfibre, hfinV, hfinE, hν⟩ :=
    exists_rigidSplitting_flipGroup hsp hV ⟨sE, sE.finite_toSet, hsE⟩
  have : Nontrivial W := ⟨_, _, hι.ne hedge.ne⟩
  refine ⟨W, act, T, small, fibre, ι, hW, hι, hsmall, hrep, hstab,
    fun v => ⟨fib v, hfibre v, hfib v⟩, hfinV, hfinE, hν, ?_⟩
  obtain ⟨b, hb⟩ := hW.isTree.connected.preconnected.exists_adj_of_nontrivial
    (ι (CM.minus e))
  exact exists_chamberTree hW hfinV ⟨_, b, hb⟩ hseam hbdM hirrM horM hirr hor hbinj hnc

end LowDimensionalTopology.Chambers

end
