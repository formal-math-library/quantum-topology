import Canon.Other.Proofs.FiniteType.WFoam.Skeleton
import Mathlib.Data.Fin.VecNotation

/-!
# w-tangled foams

A diagram of a w-tangled foam is a word on a uni-trivalent graph in which every arrow stands for a
crossing and carries its sign. The foams are the diagrams up to the Reidemeister moves, with or
without the moves of wens.
-/

namespace Canon.FiniteType.WFoam

open WKnot ArrowEnd

/-- A diagram of a w-tangled foam on a graph: a word on the graph in which an arrow is a crossing,
running from the upper strand to the lower one, with its sign. Virtual crossings are not recorded.

-/
@[ext]
structure FoamDiagram (G : FoamGraph) extends FoamWord G where
  /-- The signs of the crossings. -/
  sign : ℕ → ℤˣ

/-- The mark of the upper strand of a crossing. -/
abbrev over (a : ℕ) : Mark := Mark.foot (a, tail)

/-- The mark of the lower strand of a crossing. -/
abbrev under (a : ℕ) : Mark := Mark.foot (a, head)

variable {G : FoamGraph}

/-- The order in which a strand passing under the stem of a vertex passes under the two other
edges once it has been moved across the vertex: the crossing `i` with the inner edge comes first
exactly when the sign of the crossing with the stem, the stem taken to point away from the
vertex, equals the chirality of the vertex. -/
def underPair (sign chirality : ℤˣ) (i o : ℕ) : List Mark :=
  if sign = chirality then [under i, under o] else [under o, under i]

/-- The moves of w-tangled foams which do not involve wens: renaming crossings and choosing where
a circle starts, R1s, R2, R3, OC, the two R4 moves at a vertex with edges in any directions, and
CP, which removes a crossing in which the strand next to a cap passes under.

-/
inductive Move : FoamDiagram G → FoamDiagram G → Prop
  | relabel (D D' : FoamDiagram G) (f : ℕ → ℕ) (inj : Set.InjOn f ↑D.arrows)
      (chirality_eq : D'.chirality = D.chirality)
      (word_eq : ∀ s, D'.word s = (D.word s).map (renameMark f))
      (sign_eq : ∀ a ∈ D.arrows, D'.sign (f a) = D.sign a) : Move D D'
  | rotate (D D' : FoamDiagram G) (c : Fin G.numCircles)
      (chirality_eq : D'.chirality = D.chirality)
      (circle_eq : ∃ u v, D.word (Sum.inr c) = u ++ v ∧ D'.word (Sum.inr c) = v ++ u)
      (others : ∀ s, s ≠ Sum.inr c → D'.word s = D.word s) (sign_eq : D'.sign = D.sign) :
      Move D D'
  | r1s (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 1)) (hctx : IsContext ctx)
      (a : ℕ) (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[over a, under a]])
      (word_eq' : D'.word = fill ctx ![[under a, over a]]) (sign_eq : D'.sign = D.sign) :
      Move D D'
  | r2 (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 2)) (hctx : IsContext ctx)
      (a b : ℕ) (lower : List Mark)
      (lower_eq : lower = [under a, under b] ∨ lower = [under b, under a])
      (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[over a, over b], lower])
      (word_eq' : D'.word = fill ctx ![[], []])
      (opposite : D.sign a = -D.sign b) (sign_eq : D'.sign = D.sign) : Move D D'
  | r3 (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 3)) (hctx : IsContext ctx)
      (a b c : ℕ) (top middle bottom : List Mark)
      (top_eq : top = if D.sign a = D.sign b then [over a, over b] else [over b, over a])
      (middle_eq : middle =
        if D.sign a = D.sign c then [under a, over c] else [over c, under a])
      (bottom_eq : bottom =
        if D.sign b = D.sign c then [under b, under c] else [under c, under b])
      (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![top, middle, bottom])
      (word_eq' : D'.word = fill ctx ![top.reverse, middle.reverse, bottom.reverse])
      (sign_eq : D'.sign = D.sign) : Move D D'
  | oc (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 1)) (hctx : IsContext ctx)
      (a b : ℕ) (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[over a, over b]])
      (word_eq' : D'.word = fill ctx ![[over b, over a]]) (sign_eq : D'.sign = D.sign) :
      Move D D'
  | cp (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 2)) (hctx : IsContext ctx)
      (cap : IsPlaceAtCap ctx 0) (a : ℕ) (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[under a], [over a]])
      (word_eq' : D'.word = fill ctx ![[], []]) (sign_eq : D'.sign = D.sign) : Move D D'
  | r4Under (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 4)) (hctx : IsContext ctx)
      (v : Fin G.numVertices) (stem : IsPlaceAtSlot ctx v Role.stem 0)
      (inner : IsPlaceAtSlot ctx v Role.inner 1) (outer : IsPlaceAtSlot ctx v Role.outer 2)
      (a i o : ℕ) (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[over a], [], [], [under a]])
      (word_eq' : D'.word = fill ctx ![[], [over i], [over o],
        underPair (D.sign a * -G.slotSign v Role.stem) (D.chirality v) i o])
      (sign_inner : D'.sign i = D.sign a * -G.slotSign v Role.stem * G.slotSign v Role.inner)
      (sign_outer : D'.sign o = D.sign a * -G.slotSign v Role.stem * G.slotSign v Role.outer)
      (sign_eq : ∀ b, b ≠ a → b ≠ i → b ≠ o → D'.sign b = D.sign b) : Move D D'
  | r4Over (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 4)) (hctx : IsContext ctx)
      (v : Fin G.numVertices) (stem : IsPlaceAtSlot ctx v Role.stem 0)
      (inner : IsPlaceAtSlot ctx v Role.inner 1) (outer : IsPlaceAtSlot ctx v Role.outer 2)
      (a i o : ℕ) (pair : List Mark) (pair_eq : pair = [over i, over o] ∨ pair = [over o, over i])
      (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[under a], [], [], [over a]])
      (word_eq' : D'.word = fill ctx ![[], [under i], [under o], pair])
      (sign_inner : D'.sign i = D.sign a * -G.slotSign v Role.stem * G.slotSign v Role.inner)
      (sign_outer : D'.sign o = D.sign a * -G.slotSign v Role.stem * G.slotSign v Role.outer)
      (sign_eq : ∀ b, b ≠ a → b ≠ i → b ≠ o → D'.sign b = D.sign b) : Move D D'

/-- The moves of wens: two wens cancel (W²), a wen next to a cap disappears (CW), a wen slides
past the lower strand of a crossing unchanged and past the upper strand changing the sign of the
crossing (FR), and putting a wen on each of the three edges at a vertex changes the chirality of
the vertex (TV).

-/
inductive WenMove : FoamDiagram G → FoamDiagram G → Prop
  | w2 (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 1)) (hctx : IsContext ctx)
      (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[Mark.wen, Mark.wen]])
      (word_eq' : D'.word = fill ctx ![[]]) (sign_eq : D'.sign = D.sign) : WenMove D D'
  | cw (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 1)) (hctx : IsContext ctx)
      (cap : IsPlaceAtCap ctx 0) (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[Mark.wen]])
      (word_eq' : D'.word = fill ctx ![[]]) (sign_eq : D'.sign = D.sign) : WenMove D D'
  | frHead (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 1)) (hctx : IsContext ctx)
      (a : ℕ) (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[Mark.wen, under a]])
      (word_eq' : D'.word = fill ctx ![[under a, Mark.wen]]) (sign_eq : D'.sign = D.sign) :
      WenMove D D'
  | frTail (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 1)) (hctx : IsContext ctx)
      (a : ℕ) (chirality_eq : D'.chirality = D.chirality)
      (word_eq : D.word = fill ctx ![[Mark.wen, over a]])
      (word_eq' : D'.word = fill ctx ![[over a, Mark.wen]]) (sign_a : D'.sign a = -D.sign a)
      (sign_eq : ∀ b, b ≠ a → D'.sign b = D.sign b) : WenMove D D'
  | tv (D D' : FoamDiagram G) (ctx : G.Strand → List (Mark ⊕ Fin 3)) (hctx : IsContext ctx)
      (v : Fin G.numVertices) (stem : IsPlaceAtSlot ctx v Role.stem 0)
      (inner : IsPlaceAtSlot ctx v Role.inner 1) (outer : IsPlaceAtSlot ctx v Role.outer 2)
      (chirality_v : D'.chirality v = -D.chirality v)
      (chirality_eq : ∀ w, w ≠ v → D'.chirality w = D.chirality w)
      (word_eq : D.word = fill ctx ![[], [], []])
      (word_eq' : D'.word = fill ctx ![[Mark.wen], [Mark.wen], [Mark.wen]])
      (sign_eq : D'.sign = D.sign) : WenMove D D'

/-- The elementary steps of a class of foams: all moves, or for orientable foams only those
without wens. -/
def Step : FoamClass → FoamDiagram G → FoamDiagram G → Prop
  | .all, D, D' => Move D D' ∨ WenMove D D'
  | .orientable, D, D' => Move D D'

/-- The diagrams of a class of foams on a graph. -/
abbrev Diagram (c : FoamClass) (G : FoamGraph) : Type :=
  {D : FoamDiagram G // c.Allows D.toFoamWord}

/-- The w-tangled foams of a class whose skeleta have a given numbered graph: the diagrams up to
the equivalence generated by the steps. These are the elements of `wTF`, for all foams, and of
`wTF°`, for orientable ones, on the skeleta over that graph; those skeleta differ from one another
in the chiralities and wens only. The circuit algebra is the family of these sets with the
operations between them.

-/
def Foam (c : FoamClass) (G : FoamGraph) : Type :=
  Quot fun D D' : Diagram c G => Step c D.1 D'.1

/-- The foam of a diagram. -/
def Diagram.foam {c : FoamClass} (D : Diagram c G) : Foam c G := Quot.mk _ D

end Canon.FiniteType.WFoam
