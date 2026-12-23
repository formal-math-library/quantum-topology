/-
The tree, intervals and torus patterns shared by all designs.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignGaps

/-!
# The tree of a design

A design follows a tree of tori in a model space `V`: the tori cut at a stage sit in the nodes of
that stage, by embeddings of the model avoiding its boundary, and each torus cuts the interval of
its node, leaving two nodes of the next stage, one below and one above its gap.

* `TopologicalFour.Skyscraper.DesignTree`: the tree with intervals and embeddings.
* `TopologicalFour.Skyscraper.DesignTree.head`: the gap next to a side of a node.
-/

open Set
open scoped Topology

namespace TopologicalFour.Skyscraper

universe u v

/-- The tree of a design: tori, intervals, and the embeddings of the model in itself. -/
structure DesignTree (V : Type v) [TopologicalSpace V] where
  /-- The tori cut at each stage. -/
  S : ℕ → Type u
  /-- A stage has finitely many tori. -/
  finite : ∀ n, Finite (S n)
  /-- The node in which a torus is cut. -/
  par : ∀ n, S n → DesignNode S n
  /-- The lower end of the whole interval. -/
  a : ℝ
  /-- The upper end of the whole interval. -/
  b : ℝ
  /-- The lower end of a gap. -/
  l : ∀ n, S n → ℝ
  /-- The upper end of a gap. -/
  r : ∀ n, S n → ℝ
  /-- The whole interval has positive length. -/
  lt : a < b
  /-- A gap is inside the interval which it cuts. -/
  fst_lt_l : ∀ n k, (nodeInterval par a b l r n (par n k)).1 < l n k
  /-- A gap has positive length. -/
  l_lt_r : ∀ n k, l n k < r n k
  /-- A gap is inside the interval which it cuts. -/
  r_lt_snd : ∀ n k, r n k < (nodeInterval par a b l r n (par n k)).2
  /-- The boundary of the model. -/
  boundary : Set V
  /-- The boundary is closed. -/
  isClosed_boundary : IsClosed boundary
  /-- The interior of the model is dense. -/
  dense_compl : Dense boundaryᶜ
  /-- The torus of `k` in the coordinates of its node. -/
  pat : ∀ n, S n → V → V
  /-- The tori are embedded. -/
  continuous_pat : ∀ n k, Continuous (pat n k)
  /-- The tori are embedded. -/
  injective_pat : ∀ n k, Function.Injective (pat n k)
  /-- The tori avoid the boundary of their node. -/
  pat_notMem : ∀ n k q, pat n k q ∉ boundary
  /-- The tori in one node are disjoint. -/
  disjoint_pat : ∀ n k k', k ≠ k' → par n k = par n k' →
    Disjoint (range (pat n k)) (range (pat n k'))
  /-- The interior of a torus is open in its node. -/
  isOpen_pat : ∀ n k, IsOpen (pat n k '' boundaryᶜ)

namespace DesignTree

variable {V : Type v} [TopologicalSpace V] (T : DesignTree.{u} V)

instance (n : ℕ) : Finite (T.S n) := T.finite n

/-- The nodes of stage `n`. -/
abbrev Node (n : ℕ) : Type u := DesignNode T.S n

/-- The node on the side `b` of the gap of `k`: below for `false`, above for `true`. -/
abbrev child {n : ℕ} (k : T.S n) (b : Bool) : T.Node (n + 1) := (k, b)

theorem exists_child {n : ℕ} (v : T.Node (n + 1)) : ∃ k b, v = T.child k b :=
  ⟨v.1, v.2, rfl⟩

/-- The interval of a node. -/
def iv (n : ℕ) (v : T.Node n) : ℝ × ℝ :=
  nodeInterval T.par T.a T.b T.l T.r n v

/-- The lower end of the interval of a node for `false`, the upper for `true`. -/
def edge (b : Bool) (n : ℕ) (v : T.Node n) : ℝ :=
  bif b then (T.iv n v).2 else (T.iv n v).1

theorem iv_bottom {n : ℕ} (k : T.S n) :
    T.iv (n + 1) (T.child k false) = ((T.iv n (T.par n k)).1, T.l n k) := rfl

theorem iv_top {n : ℕ} (k : T.S n) :
    T.iv (n + 1) (T.child k true) = (T.r n k, (T.iv n (T.par n k)).2) := rfl

theorem fst_lt_snd : ∀ (n : ℕ) (v : T.Node n), (T.iv n v).1 < (T.iv n v).2
  | 0, _ => T.lt
  | n + 1, (k, b) => by
    cases b
    · exact T.fst_lt_l n k
    · exact T.r_lt_snd n k

/-- The interval of a child lies in that of its node. -/
theorem Icc_child_subset {n : ℕ} (k : T.S n) (b : Bool) :
    Icc (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2 ⊆
      Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2 := by
  have h₁ := T.fst_lt_l n k
  have h₂ := T.l_lt_r n k
  have h₃ := T.r_lt_snd n k
  cases b
  · exact Icc_subset_Icc le_rfl (h₂.le.trans h₃.le)
  · exact Icc_subset_Icc (h₁.le.trans h₂.le) le_rfl

theorem edge_mem (b : Bool) (n : ℕ) (v : T.Node n) :
    T.edge b n v ∈ Icc (T.iv n v).1 (T.iv n v).2 := by
  cases b
  · exact left_mem_Icc.2 (T.fst_lt_snd n v).le
  · exact right_mem_Icc.2 (T.fst_lt_snd n v).le

/-- The points of a node outside the interiors of its tori. -/
def nodePattern (n : ℕ) (v : T.Node n) : Set V :=
  (⋃ k ∈ {k | T.par n k = v}, T.pat n k '' T.boundaryᶜ)ᶜ

theorem isClosed_nodePattern (n : ℕ) (v : T.Node n) : IsClosed (T.nodePattern n v) :=
  (isOpen_biUnion fun k _ => T.isOpen_pat n k).isClosed_compl

theorem boundary_subset_nodePattern (n : ℕ) (v : T.Node n) :
    T.boundary ⊆ T.nodePattern n v := by
  intro q hq hq'
  obtain ⟨k, -, x, -, rfl⟩ := mem_iUnion₂.1 hq'
  exact T.pat_notMem n k x hq

theorem pat_mem_nodePattern {n : ℕ} {k : T.S n} {q : V} (hq : q ∈ T.boundary) :
    T.pat n k q ∈ T.nodePattern n (T.par n k) := by
  intro hq'
  obtain ⟨k', hk', x, hx, he⟩ := mem_iUnion₂.1 hq'
  by_cases h : k' = k
  · subst h
    exact hx (T.injective_pat n k' he ▸ hq)
  · exact (T.disjoint_pat n k' k h hk').notMem_of_mem_left (mem_range_self x) ⟨q, he.symm⟩

/-- A point of the pattern in a torus lies on the boundary of the torus. -/
theorem mem_boundary_of_pat_mem_nodePattern {n : ℕ} {k : T.S n} {q : V}
    (h : T.pat n k q ∈ T.nodePattern n (T.par n k)) : q ∈ T.boundary := by
  by_contra hq
  exact h (mem_iUnion₂.2 ⟨k, rfl, q, hq, rfl⟩)

/-- The gap met first when one walks up the tree from a node, having walked along the side `b`
only; none means that the walk ends at the root. -/
def head (b : Bool) : ∀ n, T.Node n → Option (Σ m, T.S m)
  | 0, _ => none
  | n + 1, (k, c) => if c = b then head b n (T.par n k) else some ⟨n, k⟩

theorem head_child_same (b : Bool) {n : ℕ} (k : T.S n) :
    T.head b (n + 1) (T.child k b) = T.head b n (T.par n k) := if_pos rfl

theorem head_child_not (b : Bool) {n : ℕ} (k : T.S n) :
    T.head b (n + 1) (T.child k (!b)) = some ⟨n, k⟩ := if_neg (by simp)

theorem lt_of_head_eq_some (b : Bool) :
    ∀ {n : ℕ} {v : T.Node n} {m : ℕ} {k : T.S m}, T.head b n v = some ⟨m, k⟩ → m < n
  | 0, _, _, _, h => (Option.some_ne_none _ h.symm).elim
  | n + 1, (k', c), m, k, h => by
    rw [head] at h
    split_ifs at h with hc
    · exact (lt_of_head_eq_some b h).trans (Nat.lt_succ_self n)
    · cases h
      exact Nat.lt_succ_self n

end DesignTree

end TopologicalFour.Skyscraper
