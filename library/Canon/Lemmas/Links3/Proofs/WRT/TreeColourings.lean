import Canon.Bridge.Proofs.GilmerMasbaum.TreeColours
import Canon.WRT.Colouring

/-!
# Coloured binary trees are colourings of a graph

`Canon.Bracketing.colourings k τ s c` is the finite set of the admissible colourings, at level `k`,
of the binary tree of a bracketing `τ` with colours `s` on the leaves and `c` at the root.
`WRT.colourings N ends leg colour` is the set of the colourings at the level `N` of a graph with
vertices of degree three and one, given by its incidences.  The tree of `τ` is such a graph: it has
an edge above every leaf and above every vertex of degree three, and its ends of degree one are the
leaves and the root.

## Main results

* `bijOn_tree`: the coloured trees of a bracketing at level `k` are the colourings of its graph at
  the even level `2 (k + 2)`.
* `bijOn_tree_odd`: when the colours of the leaves are even and `k` is odd, they are also its
  colourings at the odd level `k + 2`.
-/

namespace Published3.Links.TreeColourings

open Canon
open Canon.TL (truncatedCG)

/-- The edges of the tree of a bracketing: one above every leaf and one above every vertex of degree
three. -/
inductive Edge : Bracketing → Type
  | leaf : Edge .leaf
  | top (l r : Bracketing) : Edge (.node l r)
  | left {l : Bracketing} (r : Bracketing) (e : Edge l) : Edge (.node l r)
  | right (l : Bracketing) {r : Bracketing} (e : Edge r) : Edge (.node l r)

/-- The vertices of degree three of the tree of a bracketing. -/
inductive Vertex : Bracketing → Type
  | top (l r : Bracketing) : Vertex (.node l r)
  | left {l : Bracketing} (r : Bracketing) (v : Vertex l) : Vertex (.node l r)
  | right (l : Bracketing) {r : Bracketing} (v : Vertex r) : Vertex (.node l r)

/-- The edge at the root. -/
def rootEdge : ∀ τ : Bracketing, Edge τ
  | .leaf => .leaf
  | .node l r => .top l r

/-- The three edges at a vertex of degree three: those to its two subtrees and the one above it. -/
def ends : ∀ {τ : Bracketing}, Vertex τ → Fin 3 → Edge τ
  | _, .top l r => ![.left r (rootEdge l), .right l (rootEdge r), .top l r]
  | _, .left r v => fun i => .left r (ends v i)
  | _, .right l v => fun i => .right l (ends v i)

/-- The edge at the leaf with the number `t`, counted from the left. -/
def leafEdge : ∀ τ : Bracketing, ℕ → Edge τ
  | .leaf, _ => .leaf
  | .node l r, t => if t < l.size then .left r (leafEdge l t) else .right l (leafEdge r (t - l.size))

/-- The edges at the ends of degree one: `none` is the root, `some t` the leaf `t`. -/
def leg (τ : Bracketing) (x : Option (Fin τ.size)) : Edge τ :=
  x.elim (rootEdge τ) fun t => leafEdge τ t

/-- The coloured tree with given colours of the edges. -/
def tree : ∀ τ : Bracketing, (Edge τ → ℕ) → ColourTree
  | .leaf, σ => .leaf (σ .leaf)
  | .node l r, σ =>
    .node (σ (.top l r)) (tree l fun e => σ (.left r e)) (tree r fun e => σ (.right l e))

/-- The tree of a colouring has the bracketing that it started from. -/
theorem shape_tree : ∀ (τ : Bracketing) (σ : Edge τ → ℕ), (tree τ σ).shape = τ
  | .leaf, _ => rfl
  | .node l r, _ => by rw [tree, ColourTree.shape, shape_tree l, shape_tree r]

/-- The colour at the root is that of the edge at the root. -/
theorem root_tree : ∀ (τ : Bracketing) (σ : Edge τ → ℕ), (tree τ σ).root = σ (rootEdge τ)
  | .leaf, _ => rfl
  | .node _ _, _ => rfl

/-- The colour of a leaf is that of the edge at the leaf. -/
theorem leafColour_tree : ∀ (τ : Bracketing) (σ : Edge τ → ℕ) {t : ℕ}, t < τ.size →
    (tree τ σ).leafColour t = σ (leafEdge τ t)
  | .leaf, σ, t, ht => by
    obtain rfl : t = 0 := by simpa [Bracketing.size] using ht
    rfl
  | .node l r, σ, t, ht => by
    rw [Bracketing.size] at ht
    rw [tree, ColourTree.leafColour, shape_tree, leafEdge]
    split_ifs with h
    · exact leafColour_tree l _ h
    · exact leafColour_tree r _ (by omega)

/-- The colours of the edges are determined by the coloured tree. -/
theorem tree_injective : ∀ τ : Bracketing, Function.Injective (tree τ)
  | .leaf, σ, σ', h => by
    funext e
    cases e
    exact ColourTree.leaf.inj h
  | .node l r, σ, σ', h => by
    obtain ⟨h₀, hl, hr⟩ := ColourTree.node.inj h
    funext e
    cases e with
    | top => exact h₀
    | left _ e => exact congrFun (tree_injective l hl) e
    | right _ e => exact congrFun (tree_injective r hr) e

/-- Every coloured tree comes from colours of the edges. -/
theorem exists_tree_eq : ∀ T : ColourTree, ∃ σ, tree T.shape σ = T
  | .leaf c => ⟨fun _ => c, rfl⟩
  | .node c l r => by
    obtain ⟨σ, hσ⟩ := exists_tree_eq l
    obtain ⟨σ', hσ'⟩ := exists_tree_eq r
    refine ⟨fun e => match e with
      | .top _ _ => c
      | .left _ e => σ e
      | .right _ e => σ' e, congrArg₂ (ColourTree.node c) hσ hσ'⟩

/-- A coloured tree is admissible at level `k` when its colours are at most `k` and those at every
vertex of degree three obey the truncated Clebsch–Gordan rule. -/
theorem isAdmissible_tree {k : ℕ} : ∀ (τ : Bracketing) (σ : Edge τ → ℕ),
    (tree τ σ).IsAdmissible k ↔ (∀ e, σ e ≤ k) ∧
      ∀ v, truncatedCG k (σ (ends v 0)) (σ (ends v 1)) (σ (ends v 2)) = 1
  | .leaf, σ => ⟨fun h => ⟨fun e => by cases e; exact h, fun v => by cases v⟩, fun h => h.1 .leaf⟩
  | .node l r, σ => by
    rw [tree, ColourTree.IsAdmissible, isAdmissible_tree l, isAdmissible_tree r, root_tree,
      root_tree]
    constructor
    · rintro ⟨h₀, ⟨hl, hl'⟩, hr, hr'⟩
      refine ⟨fun e => ?_, fun v => ?_⟩
      · cases e with
        | top =>
          rw [truncatedCG] at h₀
          split_ifs at h₀ with h
          omega
        | left _ e => exact hl e
        | right _ e => exact hr e
      · cases v with
        | top => exact h₀
        | left _ v => exact hl' v
        | right _ v => exact hr' v
    · rintro ⟨h, h'⟩
      exact ⟨h' (.top l r), ⟨fun e => h _, fun v => h' (.left r v)⟩, fun e => h _,
        fun v => h' (.right l v)⟩

/-- The admissible triples at the level `k + 2` are the triples of colours up to `k` that obey the
truncated Clebsch–Gordan rule at level `k`. -/
theorem admissible_iff {k a b c : ℕ} : TuraevViro.Admissible (k + 2) a b c ↔
    a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ truncatedCG k a b c = 1 := by
  rw [TuraevViro.Admissible, truncatedCG, Nat.even_iff]
  split_ifs with h
  · omega
  · simp only [and_false, iff_false]
    omega

/-- The colours of the edges whose tree is admissible with colours `s` on the leaves and `c` at the
root. -/
theorem tree_mem_colourings {k : ℕ} {τ : Bracketing} {s : ℕ → ℕ} {c : ℕ} {σ : Edge τ → ℕ} :
    tree τ σ ∈ τ.colourings k s c ↔ (∀ e, σ e ≤ k) ∧
      (∀ v, TuraevViro.Admissible (k + 2) (σ (ends v 0)) (σ (ends v 1)) (σ (ends v 2))) ∧
      ∀ x, σ (leg τ x) = x.elim c fun t => s t := by
  rw [Bracketing.mem_colourings, isAdmissible_tree, root_tree]
  simp only [shape_tree, true_and, admissible_iff, Option.forall]
  constructor
  · rintro ⟨hc, ⟨h, h'⟩, hs⟩
    exact ⟨h, fun v => ⟨h _, h _, h _, h' v⟩, hc, fun t =>
      (leafColour_tree τ σ t.isLt).symm.trans (hs t t.isLt)⟩
  · rintro ⟨h, h', hc, hs⟩
    exact ⟨hc, ⟨h, fun v => (h' v).2.2.2⟩, fun t ht =>
      (leafColour_tree τ σ ht).trans (hs ⟨t, ht⟩)⟩

/-- A set of colourings of the edges that is carried into the coloured trees, and back, is carried
onto them one to one. -/
theorem bijOn_tree_of_iff {k : ℕ} {τ : Bracketing} {s : ℕ → ℕ} {c : ℕ} {S : Set (Edge τ → ℕ)}
    (h : ∀ σ, σ ∈ S ↔ tree τ σ ∈ τ.colourings k s c) :
    Set.BijOn (tree τ) S (τ.colourings k s c) := by
  refine ⟨fun σ => (h σ).1, (tree_injective τ).injOn, fun T hT => ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, tree τ σ = T := by
    obtain ⟨rfl, -⟩ := Bracketing.mem_colourings.1 hT
    exact exists_tree_eq T
  exact ⟨σ, (h σ).2 hT, rfl⟩

/-- **Coloured trees are colourings of a graph**: the admissible colourings of the tree of a
bracketing `τ` at level `k`, with colours `s` on the leaves and `c` at the root, are the colourings
of the graph of `τ` at the level `2 (k + 2)` with these colours at its ends. -/
theorem bijOn_tree (k : ℕ) (τ : Bracketing) (s : ℕ → ℕ) (c : ℕ) :
    Set.BijOn (tree τ) (WRT.colourings (2 * (k + 2)) ends (leg τ) fun x => x.elim c fun t => s t)
      (τ.colourings k s c) := by
  refine bijOn_tree_of_iff fun σ => ?_
  rw [tree_mem_colourings, WRT.colourings, WRT.colourLevel, if_neg (by simp),
    Nat.mul_div_cancel_left _ two_pos]
  simp

/-- When the colours of the leaves are even, so are all the colours of an admissible tree. -/
theorem even_of_admissible {k : ℕ} : ∀ (τ : Bracketing) (σ : Edge τ → ℕ),
    (∀ v, truncatedCG k (σ (ends v 0)) (σ (ends v 1)) (σ (ends v 2)) = 1) →
    (∀ t < τ.size, Even (σ (leafEdge τ t))) → ∀ e, Even (σ e)
  | .leaf, σ, _, hs, e => by
    cases e
    exact hs 0 one_pos
  | .node l r, σ, hv, hs, e => by
    have hl := even_of_admissible l (fun e => σ (.left r e)) (fun v => hv (.left r v))
      fun t ht => by
        have := hs t (ht.trans_le (Nat.le_add_right _ _))
        rwa [leafEdge, if_pos ht] at this
    have hr := even_of_admissible r (fun e => σ (.right l e)) (fun v => hv (.right l v))
      fun t ht => by
        have := hs (l.size + t) (Nat.add_lt_add_left ht _)
        rwa [leafEdge, if_neg (by omega), Nat.add_sub_cancel_left] at this
    cases e with
    | top =>
      have h : truncatedCG k (σ (.left r (rootEdge l))) (σ (.right l (rootEdge r)))
        (σ (.top l r)) = 1 := hv (.top l r)
      have h₁ := hl (rootEdge l)
      have h₂ := hr (rootEdge r)
      rw [truncatedCG] at h
      split_ifs at h with h'
      rw [Nat.even_iff] at h₁ h₂ ⊢
      omega
    | left _ e => exact hl e
    | right _ e => exact hr e

/-- **Coloured trees at an odd level**: when `k` is odd and the colours of the leaves are even, the
admissible colourings of the tree of `τ` at level `k` are the colourings of its graph at the level
`k + 2`, all of whose colours are even. -/
theorem bijOn_tree_odd {k : ℕ} (hk : Odd k) (τ : Bracketing) {s : ℕ → ℕ}
    (hs : ∀ t < τ.size, Even (s t)) (c : ℕ) :
    Set.BijOn (tree τ) (WRT.colourings (k + 2) ends (leg τ) fun x => x.elim c fun t => s t)
      (τ.colourings k s c) := by
  refine bijOn_tree_of_iff fun σ => ?_
  rw [tree_mem_colourings, WRT.colourings, WRT.colourLevel, if_pos (hk.add_even even_two)]
  refine ⟨fun h => ⟨fun e => Nat.le_of_add_le_add_right (h.1 e).1, h.2⟩, fun h =>
    ⟨fun e => ⟨Nat.add_le_add_right (h.1 e) 2, fun _ => ?_⟩, h.2⟩⟩
  refine even_of_admissible τ σ (fun v => (admissible_iff.1 (h.2.1 v)).2.2.2) (fun t ht => ?_) e
  have : σ (leafEdge τ t) = s t := h.2.2 (some ⟨t, ht⟩)
  exact this ▸ hs t ht

end Published3.Links.TreeColourings
