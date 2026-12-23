/-
Edge paths of a blown up fat graph as lists of darts with windings between them.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Pieces
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle

/-!
# Items

An item is a dart with the signed number of darts of the circle at its head which are passed
before the next item; at an unmarked vertex this number is zero.  The turn after a strand of a fat
map gives the item of that strand.

These are auxiliary definitions; none of them is a notion of a source.

* `Surface.FatGraph.keyOffset`: the signed steps of a chord end.
* `Surface.FatGraph.offsetArc`, `Surface.FatGraph.itemsWord`: the paths of items.
* `Surface.FatGraph.IsItemPair`, `Surface.FatGraph.IsBacktrack`: successive items.
* `Surface.FatGraph.FatMap.cornerTurn`, `Surface.FatGraph.FatMap.strandItem`: the turn after a
  strand and its item.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The signed number of steps from a chord end to the other one, round the puncture; zero at an
unmarked vertex. -/
def keyOffset (G : FatGraph) (e : G.Dart × ℕ) : ℤ :=
  if e.1 ∈ G.marked then
    if e.2 ≤ G.valence e.1 then (e.2 : ℤ) else (e.2 : ℤ) - G.keyBound e.1
  else 0

/-- The path round the circle at `h` by a signed number of darts. -/
def offsetArc (G : FatGraph) (h : G.Dart) : ℤ → List G.blowUp.Dart
  | .ofNat n => G.circleArc n h
  | .negSucc n => G.blowUp.revWalk (G.circleArc (n + 1) ((G.σ ^ (Int.negSucc n)) h))

/-- The path of a list of items. -/
def itemsWord (G : FatGraph) (l : List (G.Dart × ℤ)) : List G.blowUp.Dart :=
  l.flatMap fun i => Sum.inl i.1 :: G.offsetArc (G.τ i.1) i.2

/-- The item `j` may follow the item `i`. -/
def IsItemPair (G : FatGraph) (i j : G.Dart × ℤ) : Prop :=
  G.SameVertex (G.τ i.1) j.1 ∧ (G.τ i.1 ∈ G.marked → j.1 = (G.σ ^ i.2) (G.τ i.1)) ∧
    (G.τ i.1 ∉ G.marked → i.2 = 0)

/-- The item `j` runs straight back over the item `i`. -/
def IsBacktrack (G : FatGraph) (i j : G.Dart × ℤ) : Prop :=
  j.1 = G.τ i.1 ∧ i.2 = 0

/-- The item of a dart on its boundary cycle. -/
def boundaryItem (G : FatGraph) (d : G.Dart) : G.Dart × ℤ :=
  (d, if G.τ d ∈ G.marked then 1 else 0)

namespace FatMap

/-- The image of the corner at the head of a strand, as a chord end at the reversed strand. -/
def cornerTurn (g : FatMap G H) (s : g.Strands) : H.Dart × ℕ :=
  g.unit.endImage (g.strandRev s, 1)

/-- The item of a strand. -/
def strandItem (g : FatMap G H) (s : g.Strands) : H.Dart × ℤ :=
  (s.over, H.keyOffset (g.cornerTurn s))

/-- The strands along the boundary cycle of a dart. -/
def cycleStrands (g : FatMap G H) (d : G.Dart) : List g.Strands :=
  (G.cycleWord d).flatMap g.strandList

end FatMap

end FatGraph

end Surface

end
