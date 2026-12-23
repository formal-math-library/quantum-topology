/-
The slots of a joined graph among those of two pieces with seam insertions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingItems
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontSlots
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinsOrder
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PartEnds
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PiecesSign

/-!
# The slots of a joined graph

A pairing of both pieces with seam ends joins to a crossed pairing.  The items of its action are
those of the pieces other than the fields on the seam and the pairs of seam insertions; where two
factors meet at a seam point, the joined graph has one factor, or two parameters without forms.

## Main definitions

* `QuantisationTheory.BVBFV.JoinedItem`: the items of both pieces.
* `QuantisationTheory.BVBFV.joinedPairing`: the crossed pairing.
* `QuantisationTheory.BVBFV.seamCrossing`: two factors meeting at a seam point.
* `QuantisationTheory.BVBFV.crossedIndices`, `QuantisationTheory.BVBFV.joinedIndices`: the factors of
  the joined graph in its order and with the crossings last.
* `QuantisationTheory.BVBFV.pieceIndices`, `QuantisationTheory.BVBFV.openedIndices`: those of the pieces.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {V₁ : Interaction n M₁ ι}
  {G₁ : GaugeData n M₁ N₁} {V₂ : Interaction n M₂ ι} {G₂ : GaugeData n M₂ N₂}
  {K K₁ K₂ : ℕ} {side : G.Res → Bool} {τ : Fin K → V.Monomial}
  {l : List (G.variables ι).Point} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point} {k : ℕ}
  (S : PartSplit side τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

/-- The items of both pieces with fields on the seam in front. -/
abbrev JoinedItem : Type :=
  GraphSlot V₁ G₁ τ₁ (frontRef false D.1.1 a) ⊕ GraphSlot V₂ G₂ τ₂ (frontRef true D.1.1 c)

/-- The degrees of the items. -/
abbrev joinedItemDegree : JoinedItem D → ℤ :=
  Sum.elim slotItemDegree slotItemDegree

/-- The graph of the first piece. -/
abbrev graphFst : HalfEdge V₁ G₁ τ₁ (frontRef false D.1.1 a) →
    HalfEdge V₁ G₁ τ₁ (frontRef false D.1.1 a) ⊕ Fin (frontRef false D.1.1 a).length :=
  frontGraph false D.1.1 a τ₁ D.1.2.1

/-- The graph of the second piece. -/
abbrev graphSnd : HalfEdge V₂ G₂ τ₂ (frontRef true D.1.1 c) →
    HalfEdge V₂ G₂ τ₂ (frontRef true D.1.1 c) ⊕ Fin (frontRef true D.1.1 c).length :=
  frontGraph true D.1.1 c τ₂ D.1.2.2

/-- **The crossed pairing** that both pairings join to. -/
def joinedPairing : GraphEnd V G τ l → GraphEnd V G τ l :=
  S.endEquiv ∘ D.joined ∘ S.endEquiv.symm

/-- The slots of both parts among those of the whole. -/
def slotEquiv : GraphSlot V₁ G₁ τ₁ a ⊕ GraphSlot V₂ G₂ τ₂ c ≃ GraphSlot V G τ l :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr S.bulk S.boundary)) S.halfEdgeEquiv)

/-- An item of the whole as an item of a piece. -/
def joinedEmb (z : GraphSlot V G τ l) : JoinedItem D :=
  ((slotEquiv S).symm z).map (behindSlot false D.1.1 a τ₁) (behindSlot true D.1.1 c τ₂)

/-- The insertions at a seam point, that of the second piece first. -/
def seamPairItems (r : Fin k) : List (JoinedItem D) :=
  [Sum.inr (Sum.inr (seamInsertion true D.1.1 c τ₂ r)),
    Sum.inl (Sum.inr (seamInsertion false D.1.1 a τ₁ r))]

/-- A position of a piece with fields in front, as a position in the whole list. -/
def renamePosition {A L : ℕ} (pos : Fin A → Fin L) (k p : ℕ) : ℕ :=
  if h : p - k < A then (pos ⟨p - k, h⟩ : ℕ) else 0

/-- A factor of a piece with its items and its position renamed. -/
def pieceFactor : JoinedItem D → ItemFactor (JoinedItem D) :=
  Sum.elim
    (fun z => (((slotData (graphFst D) z).1, (slotData (graphFst D) z).2.map fun p =>
      (p.1, renamePosition S.posFst k p.2)), (slotBlock (graphFst D) z).map Sum.inl))
    fun z => (((slotData (graphSnd D) z).1, (slotData (graphSnd D) z).2.map fun p =>
      (p.1, renamePosition S.posSnd k p.2)), (slotBlock (graphSnd D) z).map Sum.inr)

/-- The slot of the factor of the second piece at a seam point. -/
def crossSlotSnd (r : Fin k) : GraphSlot V₂ G₂ τ₂ (frontRef true D.1.1 c) :=
  Sum.inr (Sum.elim (behindInsertion true D.1.1 c τ₂)
    (fun _ => seamInsertion true D.1.1 c τ₂ r) (D.end₂ r))

/-- The slot of the factor of the first piece at a seam point. -/
def crossSlotFst (r : Fin k) : GraphSlot V₁ G₁ τ₁ (frontRef false D.1.1 a) :=
  Sum.inr (seamInsertion false D.1.1 a τ₁ r)

/-- The factor of the joined graph at an index: a slot, or the parameter of a variable in a pair. -/
def crossedFactor : GraphSlot V G τ l ⊕ Fin l.length → ItemFactor (JoinedItem D) :=
  Sum.elim (fun z => renameItems (joinedEmb S D) (slotItems (pairingGraph (joinedPairing S D)) z))
    fun p => ((0, some (parameterDegree l (some p), p.1)), [])

/-- The indices of what replaces the two factors at a seam point. -/
def mergedIndices (r : Fin k) : List (GraphSlot V G τ l ⊕ Fin l.length) :=
  match D.end₂ r, D.end₁ r with
  | Sum.inl h, _ => [Sum.inl (Sum.inr (S.halfEdgeEquiv (Sum.inr h)))]
  | Sum.inr _, Sum.inl g => [Sum.inl (Sum.inr (S.halfEdgeEquiv (Sum.inl g)))]
  | Sum.inr j, Sum.inr j' => [Sum.inr (S.posSnd j.1), Sum.inr (S.posFst j'.1)]

/-- **Two factors meeting at a seam point.** -/
def seamCrossing (r : Fin k) : Crossing (JoinedItem D) where
  first := (pieceFactor S D (Sum.inr (crossSlotSnd D r))).1
  firstItems :=
    ((D.end₂ r).getLeft?.map fun h => Sum.inr (Sum.inr (behindInsertion true D.1.1 c τ₂ h))).toList
  left := Sum.inr (Sum.inr (seamInsertion true D.1.1 c τ₂ r))
  second := (pieceFactor S D (Sum.inl (crossSlotFst D r))).1
  right := Sum.inl (Sum.inr (seamInsertion false D.1.1 a τ₁ r))
  secondItems :=
    ((D.end₁ r).getLeft?.map fun g => Sum.inl (Sum.inr (behindInsertion false D.1.1 a τ₁ g))).toList
  merged := (mergedIndices S D r).map (crossedFactor S D)

/-- The slots of the first piece away from the seam. -/
def uncrossedFst : List (GraphSlot V₁ G₁ τ₁ a) :=
  ((List.finRange K₁).map fun v => Sum.inl (Sum.inl v)) ++
    ((List.finRange (boundaryCount G₁ a)).map fun b => Sum.inl (Sum.inr b)) ++
      ((insertionList V₁ G₁ τ₁ a).filter fun g =>
        HalfEdge.hasFactor (graphFst D) (behindInsertion false D.1.1 a τ₁ g)).map Sum.inr

/-- The slots of the second piece away from the seam. -/
def uncrossedSnd : List (GraphSlot V₂ G₂ τ₂ c) :=
  ((List.finRange K₂).map fun v => Sum.inl (Sum.inl v)) ++
    ((List.finRange (boundaryCount G₂ c)).map fun b => Sum.inl (Sum.inr b)) ++
      ((insertionList V₂ G₂ τ₂ c).filter fun h =>
        HalfEdge.hasFactor (graphSnd D) (behindInsertion true D.1.1 c τ₂ h) &&
          (D.1.2.2 (Sum.inl (Sum.inl h))).isLeft).map Sum.inr

/-- The factors of the joined graph away from the seam. -/
def uncrossedIndices : List (GraphSlot V G τ l ⊕ Fin l.length) :=
  ((uncrossedFst D).map Sum.inl ++ (uncrossedSnd D).map Sum.inr).map (Sum.inl ∘ slotEquiv S)

/-- The factors of the crossed pairing, in its order. -/
def crossedIndices : List (GraphSlot V G τ l ⊕ Fin l.length) :=
  (graphSlots V G τ l (pairingGraph (joinedPairing S D))).map Sum.inl ++
    (crossedPairs side (joinedPairing S D)).flatMap fun ab => [Sum.inr ab.1, Sum.inr ab.2]

/-- The factors of the joined graph with those at the seam points last. -/
def joinedIndices : List (GraphSlot V G τ l ⊕ Fin l.length) :=
  uncrossedIndices S D ++ (List.finRange k).flatMap (mergedIndices S D)

/-- The factors of both pieces, in their order. -/
def pieceIndices : List (JoinedItem D) :=
  (frontRest V₁ G₁ τ₁ (frontRef false D.1.1 a) k (graphFst D)).map Sum.inl ++
    (frontRest V₂ G₂ τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map Sum.inr

/-- The factors of both pieces with those at the seam points last, in pairs. -/
def openedIndices : List (JoinedItem D) :=
  ((uncrossedFst D).map fun z => Sum.inl (behindSlot false D.1.1 a τ₁ z)) ++
    ((uncrossedSnd D).map fun z => Sum.inr (behindSlot true D.1.1 c τ₂ z)) ++
      (List.finRange k).flatMap fun r =>
        [Sum.inr (crossSlotSnd D r), Sum.inl (crossSlotFst D r)]

/-- The action with the pairs of seam insertions first. -/
def joinedAction : List (JoinedItem D) :=
  (List.finRange k).flatMap (seamPairItems D) ++ (actionSlots V G τ l).map (joinedEmb S D)

/-- The sign of the vertices of both parts in the order of the whole. -/
def shuffleSign : ℤˣ :=
  sortingSign (((List.finRange K₁).map (S.bulk ∘ Sum.inl) ++
      (List.finRange K₂).map (S.bulk ∘ Sum.inr)).map fun v => ((n : ℤ) + 1, v.1)) *
    sortingSign (((List.finRange (boundaryCount G₁ a)).map (S.boundary ∘ Sum.inl) ++
      (List.finRange (boundaryCount G₂ c)).map (S.boundary ∘ Sum.inr)).map fun b => ((n : ℤ), b.1))

end QuantisationTheory.BVBFV
