/-
The tree of the doubled cut of a least mirror surface is the tree of the splitting.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubleFolding
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MinimalTree
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The tree of the doubled cut

The map of the regions is an injective map of trees.  When the target has no leaf and finitely
many orbits its image, an invariant subtree, is everything, so it is an isomorphism.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.IsRegionMap.exists_iso`: the isomorphism.
-/

noncomputable section

open Set Topology MulAction SimpleGraph
open scoped Manifold ContDiff
open Canon (Labelling Piece TwoSidedCut manifoldBoundary)
open Canon.TreeSplitting (NoInversion PreservesAdj)
open NormalSurfaces.TorusUniqueness (IsToralPiece cutSet)

namespace LowDimensionalTopology.Chambers

/-- An injective map of trees reflects adjacency. -/
theorem adj_of_adj_map {V W : Type*} {G : SimpleGraph V} {T : SimpleGraph W} (hG : G.Connected)
    (hT : T.IsAcyclic) (f : G →g T) (hf : Function.Injective f) {u v : V}
    (h : T.Adj (f u) (f v)) : G.Adj u v := by
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  have h1 : (p.map f).IsPath := hp.map hf
  have h2 : (h.toWalk).IsPath := Walk.IsPath.of_adj h
  have h3 := congrArg Walk.length (congrArg Subtype.val
    ((hT.subsingleton_path _ _).elim ⟨_, h1⟩ ⟨_, h2⟩))
  simp only [Walk.length_map, Walk.length_cons, Walk.length_nil] at h3
  exact Walk.adj_of_length_eq_one h3

variable {X : Type} {M : Type} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {D : Doubling X M} {a₀ : D.seam} {V : Type*} [MulAction (FundamentalGroup M (D.base a₀)) V]
  [MulAction (FundamentalGroup X (a₀ : X)) V] {T : SimpleGraph V} {φ : TreeFlip D a₀ T}
  {hseam : D.seam = manifoldBoundary 3 X}
  {hcopy : ∀ (g : FundamentalGroup X (a₀ : X)) (v : V),
    g • v = FundamentalGroup.map (D.copy false) a₀ g • v}
  {S : MirrorSurface T (φ.fixedSets hseam hcopy)} {C : TwoSidedCut X} {hC : C.surface = S.surface}
  {hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam}
  {f : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → V}

namespace MirrorSurface.IsRegionMap

variable [PathConnectedSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  (hf : S.IsRegionMap hC hCs f) (hS : S.IsLeast)
  (hinv : NoInversion (FundamentalGroup M (D.base a₀)) T)
  (hadj : PreservesAdj (FundamentalGroup M (D.base a₀)) T)
  (hcomm : ∀ ⦃a b : V⦄, T.Adj a b → ∀ g k : FundamentalGroup M (D.base a₀),
    g • a = a → g • b = b → k • a = a → k • b = b → Commute g k)
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hpiece : S.surface.Nonempty → ∀ x ∈ cutSet (D.doubledCut hCs).collar,
    IsToralPiece ↥(piece (D.doubledCut hCs) x) ∧
      manifoldBoundary 3 ↥(piece (D.doubledCut hCs) x) =
        Subtype.val ⁻¹' ((D.doubledCut hCs).collar '' {p | p.2 = 1 ∨ p.2 = -1}) ∧
      Canon.IsPi1Injective (piece (D.doubledCut hCs) x))
include hf hS hinv hadj hcomm hloc hpiece

/-- **The map of the regions is an isomorphism of trees**, when the tree has finitely many orbits
of vertices and no leaf. -/
theorem exists_iso (hT : T.IsTree)
    (hfin : ∃ s : Set V, s.Finite ∧ ∀ x, ∃ g : FundamentalGroup M (D.base a₀), g • x ∈ s)
    (hdeg : ∀ ⦃v a⦄, T.Adj v a → ∃ b, b ≠ a ∧ T.Adj v b) :
    ∃ F : (D.doubledCut hCs).graph (D.base a₀) ≃g T, ⇑F = f := by
  have hG := (D.doubledCut hCs).isTree_graph (x₀ := D.base a₀) hloc
  let F : (D.doubledCut hCs).graph (D.base a₀) →g T := ⟨f, fun {a b} hab => by
    obtain ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ := ((D.doubledCut hCs).graph_adj_iff hloc).1 hab
    · exact h1 ▸ h2 ▸ hf.adj hS hadj e
    · exact h1 ▸ h2 ▸ (hf.adj hS hadj e).symm⟩
  have hinj : Function.Injective f := by
    rcases S.surface.eq_empty_or_nonempty with he | hne
    · intro u v _
      obtain ⟨p⟩ := hG.1.preconnected u v
      cases p with
      | nil => rfl
      | cons h _ =>
        exfalso
        obtain ⟨e, -, -⟩ | ⟨e, -, -⟩ := ((D.doubledCut hCs).graph_adj_iff hloc).1 h <;>
        · obtain ⟨y, hy, -⟩ := e.exists_of
          have hy' : D.fold y ∈ S.surface := hC.subset hy
          simp [he] at hy'
    · exact hf.injective hS hinv hadj hcomm hloc (hpiece hne) hT hG.1
  have : Nonempty (Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ) := hG.1.nonempty
  have hsurj : Function.Surjective f := by
    rw [← range_eq_univ]
    refine eq_univ_of_invariant hT hadj hfin hdeg (range_nonempty f) ?_ ?_
    · rintro g _ ⟨P, rfl⟩
      exact ⟨g • P, hf.map_smul g P⟩
    · rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
      obtain ⟨p⟩ := hG.1.preconnected P Q
      refine ⟨p.map F, fun z hz => ?_⟩
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨R, -, rfl⟩ := hz
      exact ⟨R, rfl⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩,
    fun {u v} => ⟨adj_of_adj_map hG.1 hT.isAcyclic F hinj, fun h => F.map_adj h⟩⟩, rfl⟩

end MirrorSurface.IsRegionMap

end LowDimensionalTopology.Chambers

end
