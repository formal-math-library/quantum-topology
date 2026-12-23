/-
One step in the construction of a design.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignTree.Basic

/-!
# Splitting a node of a design

A piece is what a design keeps at one node: an interval, a collar, a core and what lies beyond the
upper end of the collar.  A split of a piece cuts finitely many tori in the model, a gap for each,
and gives two pieces at each torus, subject to the axioms of a design that concern a node and its
children.  A tree of splits with small deep pieces is a design.

* `TopologicalFour.Skyscraper.DesignTree.Piece`: pieces.
* `TopologicalFour.Skyscraper.DesignTree.IsSplit`: splits.
* `TopologicalFour.Skyscraper.DesignTree.designOfSplits`: the design of a tree of splits.
-/

open Set Function Metric

namespace TopologicalFour.Skyscraper.DesignTree

universe u v w

/-- What a design keeps at one node. -/
structure Piece (V : Type v) (X : Type w) where
  /-- The lower end of the interval. -/
  lo : ℝ
  /-- The upper end of the interval. -/
  hi : ℝ
  /-- The collar. -/
  collar : V × ℝ → X
  /-- The core, at the lower end of the collar. -/
  core : Set X
  /-- What lies beyond the upper end of the collar. -/
  beyond : Set X

variable {V : Type v} {X : Type w}

/-- The collar of a piece as a set. -/
def Piece.band (p : Piece V X) : Set X :=
  p.collar '' (univ ×ˢ Icc p.lo p.hi)

/-- The region of a piece. -/
def Piece.region (p : Piece V X) : Set X :=
  p.core ∪ p.band ∪ p.beyond

/-- A piece that can be a node of a design. -/
structure Piece.IsSound [TopologicalSpace V] [TopologicalSpace X] (p : Piece V X) : Prop where
  /-- A collar is continuous on the model times the interval. -/
  continuousOn_collar : ContinuousOn p.collar (univ ×ˢ Icc p.lo p.hi)
  /-- A collar is injective on the model times the interval. -/
  injOn_collar : InjOn p.collar (univ ×ˢ Icc p.lo p.hi)
  /-- The core is compact. -/
  isCompact_core : IsCompact p.core
  /-- The region is compact. -/
  isCompact_region : IsCompact p.region
  /-- Core and collar meet at the lower end of the collar only. -/
  core_inter_band : p.core ∩ p.band ⊆ p.collar '' (univ ×ˢ {p.lo})

/-- The pieces `c k b` are the two children of the piece `p` at the torus `pat k` with the gap
`(l k, r k)`. -/
structure IsSplit [TopologicalSpace V] [TopologicalSpace X] (B : Set V) (p : Piece V X) {ι : Type u}
    (pat : ι → V → V) (l r : ι → ℝ) (c : ι → Bool → Piece V X) : Prop where
  /-- The interval below a gap. -/
  lo_bottom : ∀ k, (c k false).lo = p.lo
  /-- The interval below a gap. -/
  hi_bottom : ∀ k, (c k false).hi = l k
  /-- The interval above a gap. -/
  lo_top : ∀ k, (c k true).lo = r k
  /-- The interval above a gap. -/
  hi_top : ∀ k, (c k true).hi = p.hi
  /-- What lies beyond a node is, up to its collar, made of the regions of the children above
  the gaps. -/
  beyond_subset : p.beyond ⊆ p.band ∪ ⋃ k, (c k true).region
  /-- The regions of the children above the gaps lie beyond the node or in its collar. -/
  subset_beyond : ∀ k, (c k true).region ⊆ p.band ∪ p.beyond
  /-- A child lies in the region of the node. -/
  region_subset : ∀ k b, (c k b).region ⊆ p.region
  /-- The region of a child contains its part of the collar of the node. -/
  attach : ∀ k b, p.collar '' (range (pat k) ×ˢ Icc (c k b).lo (c k b).hi) ⊆ (c k b).region
  /-- The lower end of that part lies in the core of the child. -/
  attach_core : ∀ k b, p.collar '' (range (pat k) ×ˢ {(c k b).lo}) ⊆ (c k b).core
  /-- On the boundary the collar of a child is that of the node. -/
  collar_child : ∀ k b, ∀ q ∈ B, ∀ t ∈ Icc (c k b).lo (c k b).hi,
    (c k b).collar (q, t) = p.collar (pat k q, t)
  /-- A child above a gap meets the collar over its torus above the gap. -/
  top_inter_band : ∀ k, (c k true).region ∩ p.band ⊆
    p.collar '' (range (pat k) ×ˢ Icc (r k) p.hi)
  /-- A child below a gap meets the collar over its torus, over the boundary of the torus below
  the lower end of the gap only. -/
  bottom_inter_band : ∀ k, (c k false).region ∩ p.band ⊆
    p.collar '' ((pat k '' Bᶜ) ×ˢ Icc p.lo p.hi ∪ (pat k '' B) ×ˢ Icc p.lo (l k))
  /-- A child above a gap misses the core. -/
  top_inter_core : ∀ k, Disjoint (c k true).region p.core
  /-- A child below a gap meets the core at the end of the collar. -/
  bottom_inter_core : ∀ k, (c k false).region ∩ p.core ⊆
    p.collar '' (range (pat k) ×ˢ {p.lo})
  /-- Different tori give disjoint regions. -/
  disjoint_region : ∀ k k' b b', k ≠ k' → Disjoint (c k b).region (c k' b').region
  /-- The two children at a gap meet only in the core of the upper one, off its collar. -/
  bottom_inter_top : ∀ k,
    (c k false).region ∩ (c k true).region ⊆ (c k true).core \ (c k true).band
  /-- The frontier of the region of a child. -/
  frontier_region : ∀ k b, frontier (c k b).region ⊆
    p.collar '' (range (pat k) ×ˢ {(c k b).lo} ∪ (pat k '' B) ×ˢ Icc (c k b).lo (c k b).hi) ∪
      ((c k b).collar '' (univ ×ˢ {(c k b).hi}) ∪ ((c k b).beyond \ (c k b).band))

variable [TopologicalSpace V] [MetricSpace X] (T : DesignTree.{u} V)
  (P : ∀ n, T.Node n → Piece V X)

/-- A tree of sound pieces, each split into its children, with small deep pieces, is a design. -/
def designOfSplits (hP : ∀ n v, (P n v).IsSound)
    (hiv : ∀ n v, T.iv n v = ((P n v).lo, (P n v).hi))
    (hroot : ∀ v, (P 0 v).region = univ)
    (hsplit : ∀ n v, IsSplit T.boundary (P n v) (fun k : {k // T.par n k = v} => T.pat n k.1)
      (fun k => T.l n k.1) (fun k => T.r n k.1) fun k b => P (n + 1) (T.child k.1 b))
    (hsmall : ∀ δ > 0, ∃ N, ∀ n, N ≤ n → ∀ v, diam (P n v).region ≤ δ) : T.Design X where
  collar n v := (P n v).collar
  core n v := (P n v).core
  region n v := (P n v).region
  continuousOn_collar n v := by rw [hiv]; exact (hP n v).continuousOn_collar
  injOn_collar n v := by rw [hiv]; exact (hP n v).injOn_collar
  isCompact_core n v := (hP n v).isCompact_core
  isCompact_region n v := (hP n v).isCompact_region
  region_zero := hroot
  region_eq n v := by
    rw [hiv]
    refine subset_antisymm (union_subset subset_union_left fun x hx => ?_)
      (union_subset subset_union_left fun x hx => ?_)
    · rcases (hsplit n v).beyond_subset hx with h | h
      · exact Or.inl (Or.inr h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion₂.2 ⟨j.1, j.2, hj⟩)
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
      rcases (hsplit n v).subset_beyond ⟨k, hk⟩ hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  region_child_subset n k b := (hsplit n _).region_subset ⟨k, rfl⟩ b
  attach n k b := by rw [hiv]; exact (hsplit n _).attach ⟨k, rfl⟩ b
  attach_core n k b := by rw [hiv]; exact (hsplit n _).attach_core ⟨k, rfl⟩ b
  collar_child n k b := by rw [hiv]; exact (hsplit n _).collar_child ⟨k, rfl⟩ b
  core_inter_collar n v := by rw [hiv]; exact (hP n v).core_inter_band
  top_inter_collar n k := by
    have := (hsplit n _).top_inter_band ⟨k, rfl⟩
    rw [hiv]
    exact this
  bottom_inter_collar n k := by
    have := (hsplit n _).bottom_inter_band ⟨k, rfl⟩
    rw [hiv]
    exact this
  top_inter_core n k := (hsplit n _).top_inter_core ⟨k, rfl⟩
  bottom_inter_core n k := by
    have := (hsplit n _).bottom_inter_core ⟨k, rfl⟩
    rw [hiv]
    exact this
  disjoint_region n k k' b b' hpar hne :=
    (hsplit n _).disjoint_region ⟨k, hpar⟩ ⟨k', rfl⟩ b b' fun h => hne (congrArg Subtype.val h)
  bottom_inter_top n k := by
    have := (hsplit n _).bottom_inter_top ⟨k, rfl⟩
    rw [hiv (n + 1)]
    exact this
  frontier_region n k b := by
    refine ((hsplit n _).frontier_region ⟨k, rfl⟩ b).trans ?_
    rw [hiv (n + 1)]
    refine union_subset_union_right _ (union_subset_union_right _ ?_)
    rintro x ⟨hx, hb⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1
      (((hsplit (n + 1) (T.child k b)).beyond_subset hx).resolve_left hb)
    exact mem_iUnion₂.2 ⟨j.1, j.2, hj, hb⟩
  small := hsmall

end TopologicalFour.Skyscraper.DesignTree
