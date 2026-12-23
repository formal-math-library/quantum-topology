/-
The graph of groups of chosen positions and darts of an action on a tree.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Realisation
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Layouts of actions on trees

A layout of an action on a graph chooses a position in each orbit of vertices and an element for
each dart, with the identity at the darts of a spanning tree.  It gives a graph of groups with
the stabilisers of the positions as vertex groups, and the action realises it.

## Main definitions

* `LowDimensionalTopology.GraphGroup.Layout`, `LowDimensionalTopology.GraphGroup.Layout.graph`,
  `LowDimensionalTopology.GraphGroup.Layout.realisation`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

open MulAction

universe u w

/-- **Positions and darts of an action on a graph.** -/
structure Layout (O : Type u) [_root_.Group O] {X : Type w} [MulAction O X] (T : SimpleGraph X)
    (V D : Type) where
  /-- The position of a vertex. -/
  pos : V → X
  /-- The root of the spanning tree. -/
  root : V
  /-- The height in the spanning tree. -/
  rank : V → ℕ
  /-- The start of a dart. -/
  src : D → V
  /-- The opposite dart. -/
  rev : D → D
  /-- The element of a dart. -/
  elem : D → O
  /-- The dart of the tree to a vertex. -/
  parent : ∀ v, v ≠ root → D
  /-- The opposite of the opposite is the dart. -/
  rev_rev : ∀ d, rev (rev d) = d
  /-- No dart is its opposite. -/
  rev_ne : ∀ d, rev d ≠ d
  /-- Opposite darts have inverse elements. -/
  elem_rev : ∀ d, elem (rev d) = (elem d)⁻¹
  /-- A dart of the tree ends at its vertex. -/
  src_rev_parent : ∀ v h, src (rev (parent v h)) = v
  /-- It starts lower. -/
  rank_parent : ∀ v h, rank (src (parent v h)) < rank v
  /-- It has the identity. -/
  elem_parent : ∀ v h, elem (parent v h) = 1
  /-- A dart is at an edge. -/
  adj : ∀ d, T.Adj (pos (src d)) (elem d • pos (src (rev d)))
  /-- Different vertices are in different orbits. -/
  pos_inj : ∀ v w (g : O), g • pos v = pos w → v = w
  /-- Every orbit has a vertex. -/
  pos_cover : ∀ x, ∃ v, ∃ g : O, g • pos v = x
  /-- Every edge at a position has a dart. -/
  dart_cover : ∀ v x, T.Adj (pos v) x → ∃ d, src d = v ∧
    ∃ g : O, g • pos v = pos v ∧ g • elem d • pos (src (rev d)) = x
  /-- Different darts are at different orbits of edges. -/
  dart_inj : ∀ d d' (g : O), src d = src d' → g • pos (src d) = pos (src d) →
    g • elem d • pos (src (rev d)) = elem d' • pos (src (rev d')) → d = d'

namespace Layout

variable {O : Type u} [_root_.Group O] {X : Type w} [MulAction O X] {T : SimpleGraph X}
  {V D : Type} (L : Layout O T V D)

/-- The graph of groups of a layout. -/
def graph : GraphGroup O V D where
  src := L.src
  rev := L.rev
  rev_rev := L.rev_rev
  rev_ne := L.rev_ne
  grp v := stabilizer O (L.pos v)
  edge d := stabilizer O (L.pos (L.src d)) ⊓ stabilizer O (L.elem d • L.pos (L.src (L.rev d)))
  edge_le _ := inf_le_left
  tr d a := (L.elem d)⁻¹ * a * L.elem d
  tr_mem d a ha := by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 ha
    rw [mem_stabilizer_iff] at h1 h2
    simp only [Subgroup.mem_inf, mem_stabilizer_iff, L.rev_rev, L.elem_rev, mul_smul,
      smul_inv_smul, h1, h2, inv_smul_smul, and_self]
  tr_mul d a _ b _ := by group
  tr_rev d a _ := by rw [L.elem_rev]; group
  root := L.root
  rank := L.rank
  parent := L.parent
  src_rev_parent := L.src_rev_parent
  rank_parent := L.rank_parent

/-- **The action realises the graph of groups of a layout.** -/
def realisation : Realisation L.graph O T where
  pos := L.pos
  elem := L.elem
  incl v := (stabilizer O (L.pos v)).subtype
  incl_injective _ := Subgroup.subtype_injective _
  range_incl _ := Subgroup.range_subtype _
  elem_rev := L.elem_rev
  elem_parent := L.elem_parent
  adj := L.adj
  edge_iff _ a := ⟨fun h => (Subgroup.mem_inf.1 h).2, fun h => Subgroup.mem_inf.2 ⟨a.2, h⟩⟩
  tr_eq _ _ _ := rfl
  pos_inj := L.pos_inj
  pos_cover := L.pos_cover
  dart_cover := L.dart_cover
  dart_inj := L.dart_inj

end Layout

end LowDimensionalTopology.GraphGroup

end
