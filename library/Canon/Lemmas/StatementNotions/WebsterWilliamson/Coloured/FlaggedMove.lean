import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagsAt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveNaturality

/-!
# Moves of webs with flags at some edges

A move changes the edges at one vertex. So it gives a move of the webs in which the strands of some
other edges are split into strands of colour one. The maps of the cohomology respect the sums of
copies that arise from the classes of these strands.

## Main definitions

* `WebsterWilliamson.Web.Move.flagsAt`: the move after the strands of some edges are split.
* `WebsterWilliamson.Web.Move.fromFlagsAt`: the map to the move before.

## Main results

* `WebsterWilliamson.Web.Move.lower_edgeMap`: the map of a negative letter acts on every copy.
-/

open CategoryTheory Soergel

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace Web.Move

variable {W W' : Web N} (m : W.Move W') {s : Set W.Edge} {s' : Set W'.Edge}
  (hs : ∀ x, m.edge x ∈ s ↔ x ∈ s') (hl : W'.left m.center ∉ s') (hr : W'.right m.center ∉ s')

/-- A move does not change the edges away from its centre. So it gives a move after the strands of
some of them are split. -/
def flagsAt : (W.flagsAt s).Move (W'.flagsAt s') where
  vertex := m.vertex
  edge := m.edge
  left_vertex := m.left_vertex
  right_vertex := m.right_vertex
  center := m.center
  index := m.index
  left_ne_right := m.left_ne_right
  vertex_eq_iff := m.vertex_eq_iff
  edge_eq_iff x i j h := by
    by_cases hx : x ∈ s'
    · rw [flagsAt_edge_of_mem hx, flagsAt_edge_of_mem ((hs x).2 hx)]
    · rw [flagsAt_edge_of_notMem hx, flagsAt_edge_of_notMem (mt (hs x).1 hx)]
      exact m.edge_eq_iff x h
  edge_right_eq i h := by
    rw [flagsAt_edge_of_notMem hr]
    exact m.edge_right_eq i h

/-- The map to the move before the strands are split. -/
def fromFlagsAt : (m.flagsAt hs hr).Hom m where
  source := W.fromFlagsAt s
  target := W'.fromFlagsAt s'
  vertex_apply _ := rfl
  edge_apply _ := rfl
  center_eq := rfl
  index_eq := rfl
  injective_vertex := Function.injective_id
  source_vertex_eq _ _ _ := id
  target_vertex_eq _ _ _ := id
  target_edge_eq i j h := by
    change (W'.flagsAt s').edge (W'.left m.center) i = (W'.flagsAt s').edge (W'.left m.center) j
    rwa [flagsAt_edge_of_notMem hl]

end Web.Move

namespace Web.Move

variable {W W' : Web N} (m : W.Move W') {x₀ : W.Edge} {x₁ : W'.Edge} (hx : m.edge x₁ = x₀)

include hx in
theorem apply_mem_singleton_iff (x : W'.Edge) :
    m.edge x ∈ ({x₀} : Set W.Edge) ↔ x ∈ ({x₁} : Set W'.Edge) := by
  subst hx
  exact m.edge.apply_eq_iff_eq

variable (hl : W'.left m.center ≠ x₁) (hr : W'.right m.center ≠ x₁)

/-- The move after the strands of one edge are split. -/
abbrev flagged : (W.flagsAt {x₀}).Move (W'.flagsAt {x₁}) :=
  m.flagsAt (m.apply_mem_singleton_iff hx) hr

variable {k R : Type} [Field k] [CommRing R] (T : FlagTheory.{w} k R) [Finite W'.Vertex]
  [Finite W'.Edge]

include hl in
/-- The map of a negative letter acts on every copy of the cohomology. -/
theorem lower_edgeMap (E : Finset (Fin N → ℕ)) (y : E → T.H (W.stack k)) :
    (m.flagged hx hr).lower T (T.edgeMap W x₀ E y) = T.edgeMap W' x₁ E fun e ↦ m.lower T (y e) := by
  refine T.map_edgeMap (fun y ↦ ?_) (fun i x ↦ ?_) E y
  · exact (m.fromFlagsAt (m.apply_mem_singleton_iff hx) hl hr).lower_pull T y
  · subst hx
    exact (m.flagged rfl hr).lower_mul_strandCharacter T _ _ x

end Web.Move

end WebsterWilliamson
