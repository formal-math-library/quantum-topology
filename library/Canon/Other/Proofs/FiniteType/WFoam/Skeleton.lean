import Canon.Other.Proofs.FiniteType.WKnot.ArrowWord
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

/-!
# Skeleta of w-tangled foams and words on them

The skeleton of a w-tangled foam is a uni-trivalent graph: oriented edges and circles whose ends
are boundary points, caps or slots of vertices, the three slots of a vertex being its stem, its
inner edge and its outer edge. A word on such a graph gives each vertex a chirality and lists,
along each edge and circle, the ends of arrows and the wens met there.
-/

namespace Canon.FiniteType.WFoam

open WKnot

/-- Whether wens are allowed: the parameter of the definitions that come in a version for all
w-tangled foams and one for the orientable ones, see `FoamClass.Allows`. -/
abbrev FoamClass : Type := Bool

namespace FoamClass

/-- Foams in which wens are allowed. -/
@[match_pattern] abbrev all : FoamClass := true

/-- Orientable foams, which have no wens. -/
@[match_pattern] abbrev orientable : FoamClass := false

end FoamClass

/-- The three different parts played by the edges at a foam vertex.
-/
inductive Role
  /-- The edge of the two merged rings. -/
  | stem
  /-- The edge of the inner ring. -/
  | inner
  /-- The edge of the outer ring. -/
  | outer
deriving DecidableEq

/-- Where an edge can end. -/
inductive FoamEnd (points vertices : ℕ)
  /-- A numbered boundary point. -/
  | point (i : Fin points)
  /-- A cap. -/
  | cap
  /-- A slot of a vertex. -/
  | slot (v : Fin vertices) (r : Role)
deriving DecidableEq

/-- The uni-trivalent graph which a skeleton of a foam has, its univalent ends being caps or
tangle ends: numbered boundary points and vertices, oriented edges and circles. Every boundary
point and every slot of a vertex is exactly one end of one edge; an edge starts at
`endpoint (e, 0)` and ends at `endpoint (e, 1)`.

-/
structure FoamGraph where
  /-- The number of boundary points. -/
  numPoints : ℕ
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The number of circles without vertices. -/
  numCircles : ℕ
  /-- The two ends of an edge, the first end first. -/
  endpoint : Fin numEdges × Fin 2 → FoamEnd numPoints numVertices
  existsUnique_end : ∀ x, x ≠ FoamEnd.cap → ∃! p, endpoint p = x

namespace FoamGraph

variable (G : FoamGraph)

/-- The edges and circles of a graph, on which arrows can end. -/
abbrev Strand : Type := Fin G.numEdges ⊕ Fin G.numCircles

/-- All edges and circles, in a list. -/
def strands : List G.Strand :=
  (List.finRange G.numEdges).map Sum.inl ++ (List.finRange G.numCircles).map Sum.inr

/-- `+1` if the edge in the slot `r` of the vertex `v` points into the vertex, `-1` otherwise. -/
def slotSign (v : Fin G.numVertices) (r : Role) : ℤˣ :=
  if ∃ e, G.endpoint (e, 1) = FoamEnd.slot v r then 1 else -1

end FoamGraph

/-- What one meets along a strand: the end of an arrow, or a wen.
-/
inductive Mark
  /-- An end of a named arrow or crossing; the tail is on the upper strand. -/
  | foot (x : EndPoint ℕ)
  /-- A wen. -/
  | wen
deriving DecidableEq

/-- The ends of arrows in a list of marks. -/
def feet (l : List Mark) : List (EndPoint ℕ) :=
  l.filterMap fun
    | Mark.foot x => some x
    | _ => none

/-- An arrow diagram without signs on a skeleton over a graph, of any degree and before any
relation: the chirality of each vertex and, along each strand, the wens and the ends of arrows,
the names of the arrows forming an arrow word when all strands are read one after another.
`FoamDiagram` adds the signs that make arrows crossings.

-/
@[ext]
structure FoamWord (G : FoamGraph) where
  /-- The cyclic orientation at each vertex. -/
  chirality : Fin G.numVertices → ℤˣ
  /-- The marks along each strand, in the order of its orientation. -/
  word : G.Strand → List Mark
  isArrowWord : IsArrowWord (G.strands.flatMap fun s => feet (word s))

namespace FoamWord

variable {G : FoamGraph}

/-- The names of the arrows of a word. -/
def arrows (W : FoamWord G) : Finset ℕ :=
  (tails (G.strands.flatMap fun s => feet (W.word s))).toFinset

/-- A word is wen-free when no strand carries a wen. -/
def IsWenFree (W : FoamWord G) : Prop := ∀ s, Mark.wen ∉ W.word s

/-- The number of wens on a strand. -/
def wenCount (W : FoamWord G) (s : G.Strand) : ℕ := (W.word s).count Mark.wen

end FoamWord

/-- The words allowed in a class: any word for all foams, and those without wens for the orientable
ones. -/
def FoamClass.Allows {G : FoamGraph} : FoamClass → FoamWord G → Prop
  | .all, _ => True
  | .orientable, W => W.IsWenFree

/-- The renaming of the arrows in a list of marks. -/
def renameMark (f : ℕ → ℕ) : Mark → Mark
  | Mark.foot x => Mark.foot (f x.1, x.2)
  | Mark.wen => Mark.wen

variable {G : FoamGraph} {k : ℕ}

/-- A context with `k` places: words in which each place occurs once, so that local pieces can
be put there. -/
def IsContext (ctx : G.Strand → List (Mark ⊕ Fin k)) : Prop :=
  ∀ j, (G.strands.flatMap ctx).countP (fun x => decide (x = Sum.inr j)) = 1

/-- The words obtained by putting the piece `site j` in the place `j` of a context. -/
def fill (ctx : G.Strand → List (Mark ⊕ Fin k)) (site : Fin k → List Mark) (s : G.Strand) :
    List Mark :=
  (ctx s).flatMap (Sum.elim (fun x => [x]) site)

/-- The place `j` is the one next to the end `p` of an edge. -/
def IsPlaceAt (ctx : G.Strand → List (Mark ⊕ Fin k)) (p : Fin G.numEdges × Fin 2) (j : Fin k) :
    Prop :=
  if p.2 = 0 then (ctx (Sum.inl p.1)).head? = some (Sum.inr j)
  else (ctx (Sum.inl p.1)).getLast? = some (Sum.inr j)

/-- The place `j` is next to a cap. -/
def IsPlaceAtCap (ctx : G.Strand → List (Mark ⊕ Fin k)) (j : Fin k) : Prop :=
  ∃ p, G.endpoint p = FoamEnd.cap ∧ IsPlaceAt ctx p j

/-- The place `j` is next to the vertex `v` on the edge in its slot `r`. -/
def IsPlaceAtSlot (ctx : G.Strand → List (Mark ⊕ Fin k)) (v : Fin G.numVertices) (r : Role)
    (j : Fin k) : Prop :=
  ∀ p, G.endpoint p = FoamEnd.slot v r → IsPlaceAt ctx p j

end Canon.FiniteType.WFoam
