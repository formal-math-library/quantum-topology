/-
Systems of fingers from the closed pieces of a diagram with two separated families.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.Sutured.NotTaut.FingerProfile
import Canon.Sutured.Diagram

/-!
# Finger systems

Let some lower circles of a balanced diagram, `Pl`, and some upper ones, `Pu`, be disjoint and
together be more than the circles of one kind.  A piece is a component of the surface without
them; a closed piece does not reach the boundary, and is a non-negative periodic domain, so the
diagram is not admissible.  A finger system on a diagram `E` says that `E` comes from such a
diagram by pushing, for every closed piece `C`, one tube circle `β_C` from its side in `C` along
a rectangle to a region that reaches the boundary: on the other side of `β_C` is the parent of
`C`, and the parents lead to pieces that are not closed.

The circles before the push are `source`.  In the rectangle of `C` the old circle is the
imaginary axis, the new one the graph of `fingerProfile`, and the lower circles are verticals at
the levels of `C`.

## Main definitions

* `Sutured.FingerPush`: the data and their properties.
* `Sutured.FingerSystem`: the same, with spots that detect the periodic domains.
* `Sutured.FingerPush.strip`, `tail`, `edge`, `tip`: the finger, its part beyond a level, the
  two ends of that part on the lower circle (`false` is the one the bigon starts at), its tip.
* `Sutured.FingerPush.dom`: the periodic domain of a closed piece after the push.
* `Sutured.FingerPush.IsUsed`: the crossings of a finger at which a generator loses.
-/

open Set Function
open Manifold3 (circleSet IsPeriodicDomain)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

/-- The piece domain after the push: the piece with the root of its finger, less its own finger,
with the fingers of the pieces that have it as parent. -/
def fingerDomain {S : Type*} {n : ℕ} (piece : Fin n → Set S) (parent : Fin n → Option (Fin n))
    (chart : Fin n → ℂ → S) (C : Fin n) (x : S) : ℤ :=
  (piece C ∪ chart C '' fingerRoot).indicator 1 x - (chart C '' fingerStrip).indicator 1 x +
    ∑ C', if parent C' = some C then (chart C' '' fingerStrip).indicator 1 x else 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A push of fingers to the diagram `E`, from the closed pieces left by the lower circles `Pl`
and the upper circles `Pu` before the push to regions that reach the boundary. -/
structure FingerPush (E : BalancedDiagram γ) (Pl Pu : Finset (Fin E.size)) where
  /-- The number of closed pieces. -/
  count : ℕ
  /-- The upper circles before the push. -/
  source : Fin E.size → Circle → E.Surface
  /-- The closed pieces. -/
  piece : Fin count → Set E.Surface
  /-- A point of each piece outside all rectangles. -/
  sample : Fin count → E.Surface
  /-- The parent of a piece; `none` stands for a piece that is not closed. -/
  parent : Fin count → Option (Fin count)
  /-- The tube circle pushed out of a piece. -/
  arc : Fin count → Fin E.size
  /-- The rectangle along which it is pushed. -/
  chart : Fin count → ℂ → E.Surface
  /-- The levels at which the lower circles cross the rectangle. -/
  levels : Fin count → Finset ℝ
  /-- The spots that detect periodic domains. -/
  spots : Finset E.Surface
  /-- The old circles are smoothly embedded. -/
  source_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (source j)
  /-- The old circles are disjoint. -/
  source_pairwise_disjoint : Pairwise fun i j => Disjoint (range (source i)) (range (source j))
  /-- The old circles cross the lower ones transversally. -/
  source_crosses : HeegaardFloer.CurveFamily.Crosses E.lower source
  /-- The two families were disjoint. -/
  separated : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (E.lower i)) (range (source j))
  /-- They are more than the circles of one kind. -/
  size_lt : E.size < Pl.card + Pu.card
  /-- A piece is a component of the surface without the two families. -/
  piece_eq : ∀ C, piece C =
    connectedComponentIn ((⋃ i ∈ Pl, range (E.lower i)) ∪ ⋃ j ∈ Pu, range (source j))ᶜ (sample C)
  /-- Different indices stand for different pieces. -/
  piece_injective : Injective piece
  /-- The pieces do not reach the boundary. -/
  piece_closed : ∀ C, Disjoint (closure (E.inclusion '' piece C)) ((𝓡∂ 3).boundary M)
  /-- Every component that does not reach the boundary is one of them. -/
  exists_piece : ∀ x ∉ (⋃ i ∈ Pl, range (E.lower i)) ∪ ⋃ j ∈ Pu, range (source j),
    Disjoint (closure (E.inclusion '' connectedComponentIn
      ((⋃ i ∈ Pl, range (E.lower i)) ∪ ⋃ j ∈ Pu, range (source j))ᶜ x)) ((𝓡∂ 3).boundary M) →
    ∃ C, x ∈ piece C
  /-- The parents lead to pieces that are not closed. -/
  parent_wellFounded : WellFounded fun C' C => parent C = some C'
  /-- The pushed circles are upper circles of the second family. -/
  arc_mem : ∀ C, arc C ∈ Pu
  /-- Different pieces push different circles. -/
  arc_injective : Injective arc
  /-- The rectangles are discs. -/
  isDisc : ∀ C, FloerAnalysis.BP.IsDisc (chart C) fingerBox
  /-- They are disjoint. -/
  chart_disjoint : Pairwise fun C C' => Disjoint (chart C '' fingerBox) (chart C' '' fingerBox)
  /-- The levels lie between the axis and the tip. -/
  levels_subset : ∀ C, (levels C : Set ℝ) ⊆ Ioo 0 1
  /-- In a rectangle the lower circles are the verticals at the levels. -/
  mem_lower : ∀ C, ∀ z ∈ fingerBox, chart C z ∈ circleSet E.lower ↔ z.re ∈ levels C
  /-- In a rectangle the pushed circle is the graph, and no other upper circle is there. -/
  mem_upper : ∀ C, ∀ z ∈ fingerBox, ∀ j,
    chart C z ∈ range (E.upper j) ↔ j = arc C ∧ z.re = fingerProfile z.im
  /-- In a rectangle the old circle is the axis. -/
  mem_source : ∀ C, ∀ z ∈ fingerBox, ∀ j, chart C z ∈ range (source j) ↔ j = arc C ∧ z.re = 0
  /-- Outside the rectangles nothing has changed. -/
  source_eq : ∀ j x, (∀ C, x ∉ chart C '' fingerBox) →
    (x ∈ range (source j) ↔ x ∈ range (E.upper j))
  /-- To the right of the axis, up to the first level, is the piece. -/
  child_side : ∀ C, ∀ z ∈ fingerBox, 0 < z.re → (∀ c ∈ levels C, z.re < c) →
    chart C z ∈ piece C
  /-- To the left is its parent. -/
  parent_side : ∀ C, ∀ z ∈ fingerBox, z.re < 0 → ∀ C',
    chart C z ∈ piece C' ↔ parent C = some C'
  /-- Beyond the last possible level there is no closed piece. -/
  tip_notMem : ∀ C, ∀ z ∈ fingerBox, 1 ≤ z.re → ∀ C', chart C z ∉ piece C'
  /-- The samples are off all circles and rectangles. -/
  sample_notMem : ∀ C, sample C ∉ circleSet E.lower ∪ circleSet E.upper ∧
    sample C ∉ circleSet source ∧ ∀ C', sample C ∉ chart C' '' fingerBox
  /-- The spots are off all circles and rectangles. -/
  spots_notMem : ∀ s ∈ spots, s ∉ circleSet E.lower ∪ circleSet E.upper ∧
    s ∉ circleSet source ∧ ∀ C, s ∉ chart C '' fingerBox

/-- A finger push after which the spots detect the periodic domains. -/
structure FingerSystem (E : BalancedDiagram γ) (Pl Pu : Finset (Fin E.size))
    extends FingerPush E Pl Pu where
  /-- A periodic domain that is non-negative at the spots is spanned by the piece domains. -/
  span : ∀ φ : E.Surface → ℤ,
    IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) E.outerRegions φ →
      (∀ s ∈ spots, 0 ≤ φ s) → ∃ a : Fin count → ℤ,
        ∀ y ∉ circleSet E.lower ∪ circleSet E.upper,
          φ y = ∑ C, a C * fingerDomain piece parent chart C y

namespace FingerPush

variable {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)} (F : FingerPush E Pl Pu)

/-- The two families before the push, as a set. -/
def walls : Set E.Surface :=
  (⋃ i ∈ Pl, range (E.lower i)) ∪ ⋃ j ∈ Pu, range (F.source j)

/-- The finger of a piece. -/
def strip (C : Fin F.count) : Set E.Surface :=
  F.chart C '' fingerStrip

/-- The part of a finger beyond a level: the bigon there. -/
def tail (C : Fin F.count) (c : ℝ) : Set E.Surface :=
  F.chart C '' fingerTail c

/-- The two ends of the segment at a level: `false` is the upper one, at which the bigon beyond
the level starts, `true` the lower one, at which it ends. -/
def edge (C : Fin F.count) (c : ℝ) (b : Bool) : E.Surface :=
  F.chart C ⟨c, if b then -fingerHeight c else fingerHeight c⟩

/-- The tip of a finger. -/
def tip (C : Fin F.count) : E.Surface :=
  F.chart C ((5 / 4 : ℝ) : ℂ)

/-- The periodic domain of a piece after the push. -/
def dom (C : Fin F.count) : E.Surface → ℤ :=
  fingerDomain F.piece F.parent F.chart C

/-- The crossing at a level is used: it lies on a circle of the first family, or outside the
piece of the finger. -/
def IsUsed (C : Fin F.count) (c : ℝ) : Prop :=
  F.chart C (c : ℂ) ∈ ⋃ i ∈ Pl, range (E.lower i) ∨ F.chart C (c : ℂ) ∉ F.piece C

end FingerPush

end Sutured

end
