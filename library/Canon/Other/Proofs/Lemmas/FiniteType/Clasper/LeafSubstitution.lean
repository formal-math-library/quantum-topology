import Canon.Other.Proofs.FiniteType.Clasper.Surgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TreeOfADegree

/-!
# Disk-leaves read as leaves

A chart of a disk-leaf, restricted to the complement of its axis, is the chart of a leaf. So
disk-leaves may be read as leaves: the region becomes smaller and the associated framed link
stays, and a map that tames the new clasper tames the old one.

## Main definitions

* `Canon.GraphClasper.asLeaves`

## Main results

* `Canon.GraphClasper.IsTamingMap.of_asLeaves`
* `Canon.GraphClasper.IsTree.asLeaves`, `Canon.GraphClasper.IsTree.asLeaves_aDegree`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} (G : GraphClasper o)
  {s : Finset (Fin G.numConstituents)}

/-- The kinds when the disk-leaves in `s` are read as leaves. -/
def asLeavesKind (s : Finset (Fin G.numConstituents)) (v : Fin G.numConstituents) :
    Constituent :=
  if v ∈ s then .leaf else G.kind v

variable (hs : ∀ v ∈ s, G.kind v = .diskLeaf)
include hs

theorem numEnds_asLeavesKind (v : Fin G.numConstituents) :
    (G.asLeavesKind s v).numEnds = (G.kind v).numEnds := by
  by_cases h : v ∈ s
  · rw [asLeavesKind, if_pos h, hs v h]
    rfl
  · rw [asLeavesKind, if_neg h]

theorem turn_asLeavesKind (v : Fin G.numConstituents) (j : Fin (G.asLeavesKind s v).numEnds) :
    (G.asLeavesKind s v).turn j =
      (G.kind v).turn (j.cast (G.numEnds_asLeavesKind hs v)) := by
  rw [Constituent.turn_eq, Constituent.turn_eq]
  exact congrArg nodeTurn (Fin.ext rfl)

theorem region_asLeavesKind_subset (v : Fin G.numConstituents) :
    (G.asLeavesKind s v).region ⊆ (G.kind v).region := by
  by_cases h : v ∈ s
  · rw [asLeavesKind, if_pos h, hs v h]
    exact inter_subset_left
  · rw [asLeavesKind, if_neg h]

/-- The clasper with the disk-leaves in `s` read as leaves. -/
def asLeaves : GraphClasper o where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.asLeavesKind s
  endEquiv := (Equiv.sigmaCongrRight fun v =>
    finCongr (G.numEnds_asLeavesKind hs v)).trans G.endEquiv
  constituentChart := G.constituentChart
  edgeChart := G.edgeChart
  constituentChart_isPositiveEmbeddingOn v := by
    by_cases h : v ∈ s
    · obtain ⟨he, hc, hd, hf⟩ := G.constituentChart_isPositiveEmbeddingOn v
      rw [hs v h] at he hc hf
      rw [asLeavesKind, if_pos h]
      refine ⟨he.comp (IsOpenEmbedding.inclusion (subset_univ _)
        ((Clasper.Constituent.isOpen_chartDomain .leaf).preimage continuous_subtype_val)),
        hc.mono (subset_univ _), hd, fun p _ => hf p (mem_univ p)⟩
    · rw [asLeavesKind, if_neg h]
      exact G.constituentChart_isPositiveEmbeddingOn v
  edgeChart_isPositiveEmbeddingOn := G.edgeChart_isPositiveEmbeddingOn
  constituents_disjoint _ _ hne :=
    (G.constituents_disjoint hne).mono (image_mono (G.region_asLeavesKind_subset hs _))
      (image_mono (G.region_asLeavesKind_subset hs _))
  edges_disjoint := G.edges_disjoint
  joined x := by
    obtain ⟨j, hj⟩ := G.joined ⟨x.1, x.2.cast (G.numEnds_asLeavesKind hs x.1)⟩
    refine ⟨j, fun p hp => ?_⟩
    rw [G.turn_asLeavesKind hs]
    exact hj p hp
  inter_subset v e := by
    refine (inter_subset_inter_left _ (image_mono (G.region_asLeavesKind_subset hs v))).trans
      ((G.inter_subset v e).trans ?_)
    refine iUnion₂_subset fun j hj => ?_
    refine subset_iUnion₂_of_subset (j.cast (G.numEnds_asLeavesKind hs v).symm) hj ?_
    rw [G.turn_asLeavesKind hs]
    rfl

/-- The region becomes smaller. -/
theorem region_asLeaves_subset : (G.asLeaves hs).region ⊆ G.region :=
  union_subset_union (iUnion_mono fun v => image_mono (G.region_asLeavesKind_subset hs v))
    Subset.rfl

/-- The halves of edges stay. -/
theorem halfEdgeImage_asLeaves (i : Fin G.numEdges × Bool)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (G.asLeaves hs).halfEdgeImage i S = G.halfEdgeImage i S := by
  obtain ⟨⟨v, j⟩, rfl⟩ := (G.asLeaves hs).endEquiv.surjective i
  unfold halfEdgeImage
  rw [Equiv.symm_apply_apply, show (G.asLeaves hs).endEquiv ⟨v, j⟩ =
    G.endEquiv ⟨v, j.cast (G.numEnds_asLeavesKind hs v)⟩ from rfl, Equiv.symm_apply_apply]
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) =>
    G.constituentChart v '' (T '' S) ∪ _) (G.turn_asLeavesKind hs v j)

/-- A taming map of the new clasper tames the old one. -/
theorem IsTamingMap.of_asLeaves {ψ : M → M} (h : (G.asLeaves hs).IsTamingMap ψ) :
    G.IsTamingMap ψ := by
  obtain ⟨τ, σ, ⟨hl, hτ⟩, hg, hout⟩ := h
  refine ⟨τ, σ, ⟨hl, fun i => ?_⟩, hg, fun x hx => hout x fun hm =>
    hx (G.region_asLeaves_subset hs hm)⟩
  obtain ⟨h₁, h₂, h₃⟩ := hτ i
  rw [G.halfEdgeImage_asLeaves hs] at h₂
  simp only [G.halfEdgeImage_asLeaves hs] at h₃
  exact ⟨h₁.trans (interior_mono (G.region_asLeaves_subset hs)), h₂, h₃⟩

/-- Adjacency stays. -/
theorem adjacent_asLeaves {v w : Fin G.numConstituents} :
    (G.asLeaves hs).Adjacent v w ↔ G.Adjacent v w :=
  ⟨fun ⟨_, _, e⟩ => ⟨_, _, e⟩, fun ⟨i, j, e⟩ =>
    ⟨i.cast (G.numEnds_asLeavesKind hs v).symm, j.cast (G.numEnds_asLeavesKind hs w).symm, e⟩⟩

/-- A tree stays a tree. -/
theorem IsTree.asLeaves (h : G.IsTree) : (G.asLeaves hs).IsTree :=
  ⟨⟨h.1.1, fun v w => Relation.ReflTransGen.mono
    (fun _ _ => (G.adjacent_asLeaves hs).2) _ _ (h.1.2 v w)⟩, h.2⟩

/-- A tree with a disk-leaf outside `s` stays admissible. -/
theorem IsTree.isAdmissible_asLeaves (h : G.IsTree) {w : Fin G.numConstituents}
    (hw : G.kind w = .diskLeaf) (hws : w ∉ s) : (G.asLeaves hs).IsAdmissible :=
  fun v => ⟨w, (h.asLeaves G hs).1.2 v w, (if_neg hws).trans hw⟩

/-- The new clasper is for a link that misses the rings of the disk-leaves in `s` and that the old
one would be for. -/
theorem isFor_asLeaves {γ : Set M} (he : ∀ e, Disjoint (G.edgeChart e '' edgeRegion) γ)
    (hd : ∀ v ∉ s, G.kind v = .diskLeaf → ∃ P, G.DiskLeafMeets γ v P)
    (hk : ∀ v, G.kind v ≠ .diskLeaf → Disjoint (G.constituentChart v '' (G.kind v).region) γ)
    (hl : ∀ v ∈ s, Disjoint (G.constituentChart v '' Constituent.leaf.region) γ) :
    (G.asLeaves hs).IsFor γ := by
  refine ⟨he, fun (v : Fin G.numConstituents) => ?_⟩
  show (G.asLeavesKind s v = .diskLeaf → ∃ P, G.DiskLeafMeets γ v P) ∧
    (G.asLeavesKind s v ≠ .diskLeaf →
      Disjoint (G.constituentChart v '' (G.asLeavesKind s v).region) γ)
  by_cases hv : v ∈ s
  · rw [asLeavesKind, if_pos hv]
    exact ⟨fun h => absurd h (by decide), fun _ => hl v hv⟩
  · rw [asLeavesKind, if_neg hv]
    exact ⟨hd v hv, hk v⟩

omit hs in
open Classical in
/-- A strict clasper consists of nodes and disk-leaves. -/
theorem IsStrict.card_filter_eq (h : G.IsStrict) :
    (Finset.univ.filter fun v => G.kind v = .node).card +
      (Finset.univ.filter fun v => G.kind v = .diskLeaf).card = G.numConstituents := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun v _ h₁ h₂ => by
    rw [h₁] at h₂; exact absurd h₂ (by decide))]
  refine (congrArg Finset.card (Finset.eq_univ_of_forall fun v => ?_)).trans
    (Finset.card_univ.trans (Fintype.card_fin _))
  rcases hk : G.kind v with _ | _ | _
  · simp [hk]
  · exact absurd hk (h.2 v)
  · simp [hk]

/-- The A-degree of a strict tree drops by one for each disk-leaf read as a leaf. -/
theorem IsTree.asLeaves_aDegree (h : G.IsTree) (hstrict : G.IsStrict) :
    (G.asLeaves hs).aDegree + s.card = G.numConstituents := by
  classical
  rw [(h.asLeaves G hs).1.aDegree_eq]
  show Nat.card {w : Fin G.numConstituents // G.asLeavesKind s w ≠ .leaf} + _ = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ.filter fun w => G.asLeavesKind s w ≠ .leaf) = sᶜ by
      ext w
      by_cases hw : w ∈ s <;> simp [asLeavesKind, hw, hstrict.2 w],
    Finset.card_compl, Fintype.card_fin, Nat.sub_add_cancel]
  exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)

end GraphClasper

end Canon
