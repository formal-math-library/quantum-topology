import Canon.Other.Proofs.Knot.Diagram.Smoothing

/-!
# Relabellings and saddle moves of oriented diagrams

A relabelling carries one code to another crossing by crossing and free circle by free circle.
A saddle move puts a band between two arcs that lie next to each other: two points on edges or
free circles are joined, and the arcs are reconnected the other way. The birth and the death of a
circle are `addCircle` and its reverse.
-/

namespace Canon

namespace LinkDiagram

/-- A relabelling of an oriented diagram: bijections of the crossings and of the free circles that
keep the signs and carry the edges of one code to those of the other, slot by slot.


-/
structure Relabelling (D D' : LinkDiagram) where
  /-- The bijection of the crossings. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- The bijection of the free circles. -/
  circle : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles
  /-- Signs are kept. -/
  isPositive_eq : ∀ c, D'.isPositive (crossing c) = D.isPositive c
  /-- Edges are carried to edges. -/
  edge_eq : ∀ x, Prod.map crossing id (D.edge x) = D'.edge (Prod.map crossing id x)

/-- The point of the second diagram at a point of the first: a slot or a free circle. -/
def Relabelling.point {D D' : LinkDiagram} (M : D.Relabelling D') :
    (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles →
      (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles :=
  Sum.map (Prod.map M.crossing id) M.circle

/-- Whether a band can run inside one face from the edge leaving `x` to that leaving `u`: if the
edges lie in one connected piece, the faces on the left of both agree or those on the right do.
The turns that follow edges go round one side of an edge from each of its two slots. -/
abbrev CanBand (D : LinkDiagram) (x u : Fin D.numCrossings × Fin 4) : Prop :=
  u ∈ closureUnder D.edge D.turn x →
    u ∈ closureUnder (fun y => D.turn (D.edge y)) id x ∨
      D.edge u ∈ closureUnder (fun y => D.turn (D.edge y)) id (D.edge x)

/-- The place of a band of a saddle move: between two different edges, given by the slots that
they leave, between an edge and a free circle, from an edge to itself, between two free circles,
or from a free circle to itself.


-/
inductive SaddleBand (D : LinkDiagram) where
  /-- A band between two different edges. -/
  | betweenEdges (x u : Fin D.numCrossings × Fin 4) (hx : D.isOutgoing x = true)
      (hu : D.isOutgoing u = true) (ne : x ≠ u) (inFace : D.CanBand x u)
  /-- A band between the edge at a slot and a free circle. -/
  | edgeCircle (x : Fin D.numCrossings × Fin 4) (i : Fin D.numFreeCircles)
  /-- A band from the edge at a slot to itself, which cuts off a circle. -/
  | onEdge (x : Fin D.numCrossings × Fin 4)
  /-- A band between two different free circles. -/
  | betweenCircles (i j : Fin D.numFreeCircles) (ne : i ≠ j)
  /-- A band from a free circle to itself, which divides it in two. -/
  | onCircle (i : Fin D.numFreeCircles)

namespace SaddleBand

variable {D : LinkDiagram}

/-- The number of free circles after the saddle. -/
def numFreeCircles : SaddleBand D → ℕ
  | betweenEdges .. => D.numFreeCircles
  | edgeCircle .. | betweenCircles .. => D.numFreeCircles - 1
  | onEdge .. | onCircle .. => D.numFreeCircles + 1

/-- The permutation of slots that, after the old edges, gives the new ones. -/
def rewire : SaddleBand D → Equiv.Perm (Fin D.numCrossings × Fin 4)
  | betweenEdges x u .. => Equiv.swap x u * Equiv.swap (D.edge x) (D.edge u)
  | edgeCircle .. | onEdge .. | betweenCircles .. | onCircle .. => 1

theorem isOutgoing_rewire (b : SaddleBand D) (y : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (b.rewire y) = D.isOutgoing y := by
  cases b with
  | betweenEdges x u hx hu ne =>
    have hx' : D.isOutgoing (D.edge x) = false :=
      (D.edge_outgoing x).trans (congrArg not hx)
    have hu' : D.isOutgoing (D.edge u) = false :=
      (D.edge_outgoing u).trans (congrArg not hu)
    simp only [rewire, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  | _ => rfl

theorem rewire_edge_rewire_edge (b : SaddleBand D) (y : Fin D.numCrossings × Fin 4) :
    b.rewire (D.edge (b.rewire (D.edge y))) = y := by
  cases b with
  | betweenEdges x u =>
    simp only [rewire, Equiv.Perm.mul_apply, D.edge.injective.map_swap, D.edge_edge,
      Equiv.swap_apply_self]
  | _ => exact D.edge_edge y

/-- The two ends of the band, as points of the diagram. -/
def ends : SaddleBand D → ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) ×
    ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
  | betweenEdges x u .. => (.inl x, .inl u)
  | edgeCircle x i => (.inl x, .inr i)
  | onEdge x => (.inl x, .inl x)
  | betweenCircles i j _ => (.inr i, .inr j)
  | onCircle i => (.inr i, .inr i)

/-- A point of the diagram as a point after the saddle: slots stay, and a free circle that is
used up goes to what it becomes part of. -/
def point : (b : SaddleBand D) → (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles →
    (Fin D.numCrossings × Fin 4) ⊕ Fin b.numFreeCircles
  | betweenEdges .. => id
  | edgeCircle x i =>
    Sum.elim .inl fun j => if h : j = i then .inl x else .inr (skipEquiv i ⟨j, h⟩)
  | onEdge _ | onCircle _ => Sum.map id Fin.castSucc
  | betweenCircles i j h =>
    Sum.map id fun k => if hk : k = j then skipEquiv j ⟨i, h⟩ else skipEquiv j ⟨k, hk⟩

/-- The two sides of the band, as points of the diagram after the saddle. -/
def newEnds : (b : SaddleBand D) → ((Fin D.numCrossings × Fin 4) ⊕ Fin b.numFreeCircles) ×
    ((Fin D.numCrossings × Fin 4) ⊕ Fin b.numFreeCircles)
  | betweenEdges x u .. => (.inl x, .inl u)
  | edgeCircle x _ => (.inl x, .inl x)
  | onEdge x => (.inl x, .inr (Fin.last _))
  | betweenCircles i j h => (.inr (skipEquiv j ⟨i, h⟩), .inr (skipEquiv j ⟨i, h⟩))
  | onCircle i => (.inr i.castSucc, .inr (Fin.last _))

end SaddleBand

/-- The diagram after a saddle move along a band. Two edges leaving `x` and `u` are replaced by
those from each of these slots to the old end of the other; a free circle joined to something
disappears, and one cut off is added.


-/
def saddle (D : LinkDiagram) (b : SaddleBand D) : LinkDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := b.numFreeCircles
  edge := b.rewire * D.edge
  edge_edge := b.rewire_edge_rewire_edge
  edge_ne y h := by
    have he : D.isOutgoing (D.edge y) = !D.isOutgoing y := D.edge_outgoing y
    rw [← b.isOutgoing_rewire (D.edge y), ← Equiv.Perm.mul_apply, h] at he
    simp at he
  isPositive := D.isPositive
  edge_outgoing y := (b.isOutgoing_rewire (D.edge y)).trans (D.edge_outgoing y)

end LinkDiagram

end Canon
