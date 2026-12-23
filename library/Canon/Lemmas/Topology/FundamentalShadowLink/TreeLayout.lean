/-
The blocks over a maximal subtree of the graph of a fundamental shadow link, laid out in a ball.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Squeeze

/-!
# Laying out a maximal subtree

One layer of the blocks over a maximal subtree of the graph is a ball.  It is laid out in a single
block, whose boundary then consists of the faces and of the triangles at the ends of the other edges.
Along these edges there are tubes in the ball.

## Main definitions

* `FundamentalShadowLink.TreeFilling`: the blocks over a maximal subtree, laid out in one block.
* `FundamentalShadowLink.TreeFilling.Tubes`: tubes along the edges off the tree.
-/

noncomputable section

open Set Topology

open scoped unitInterval

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The blocks over a maximal subtree of the graph, laid out in one block. -/
structure TreeFilling where
  /-- The ends of the edges of the tree. -/
  tree : Set (Fin g × Fin 4)
  /-- The layers that fit together along the tree. -/
  layer : Fin g → Bool
  /-- The blocks, laid out. -/
  map : Fin g → C(Block, Block)
  partner_mem : ∀ e ∈ tree, D.partner e ∈ tree
  ncard_tree : tree.ncard + 2 = 2 * g
  connected : ∀ v w,
    Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ tree ∧ (D.partner (x, i)).1 = y) v w
  layer_partner : ∀ e ∈ tree, layer (D.partner e).1 = D.flipLayer e (layer e.1)
  exists_map_eq : ∀ q, ∃ v p, map v p = q
  map_eq_map_iff : ∀ v w p p', map v p = map w p' ↔ (v = w ∧ p = p') ∨
    ∃ i, (v, i) ∈ tree ∧ p.1 i = 2 / 3 ∧ w = (D.partner (v, i)).1 ∧
      p' = permBlock (D.gluing (v, i)) p
  map_mem_boundary_iff : ∀ v p, (∃ k, (map v p).1 k = 0 ∨ (map v p).1 k = 2 / 3) ↔
    (∃ k, p.1 k = 0) ∨ ∃ i, (v, i) ∉ tree ∧ p.1 i = 2 / 3

namespace TreeFilling

variable {D} (F : D.TreeFilling)

/-- The edges off the tree, at their first ends. -/
abbrev Edge : Type := {e : Fin g × Fin 4 // e ∉ F.tree ∧ toLex e < toLex (D.partner e)}

/-- Tubes in the ball along the edges off the tree, from end to end. -/
structure Tubes where
  /-- The corners at the first end. -/
  start : F.Edge → Equiv.Perm (Fin 4)
  /-- The corners at the second end. -/
  stop : F.Edge → Equiv.Perm (Fin 4)
  start_zero : ∀ e, start e 0 = e.1.2
  stop_zero : ∀ e, stop e 0 = (D.partner e.1).2
  sign_eq_iff : ∀ e, Equiv.Perm.sign (start e) = Equiv.Perm.sign (stop e) ↔
    F.layer e.1.1 ≠ F.layer (D.partner e.1).1
  /-- The tubes. -/
  tube : C(F.Edge × stdSimplex ℝ (Fin 3) × I, Block)
  injective_tube : Function.Injective tube
  tube_zero : ∀ e w, tube (e, w, 0) = F.map e.1.1 (permBlock (start e) (slab 1 w))
  tube_one : ∀ e w, tube (e, w, 1) = F.map (D.partner e.1).1 (permBlock (stop e) (slab 1 w))
  tube_mem_boundary_iff : ∀ e w t,
    (∃ k, (tube (e, w, t)).1 k = 0 ∨ (tube (e, w, t)).1 k = 2 / 3) ↔ t = 0 ∨ t = 1
  isOpen_image : IsOpen (tube '' {x | ∀ k, 0 < x.2.1.1 k})

end TreeFilling

end FundamentalShadowLink
