import Canon.StatementNotions.WebsterWilliamson.Adic.DiagramSheaf

/-!
# The big Bruhat cells of the crossings of a labelled diagram

## Main results

* `Supplements.WebsterWilliamson.mem_crossingCells_iff`: the points where the matrices of some
  crossings lie in the big Bruhat cells are those where the minors of these crossings are units.
-/

open WebsterWilliamson LabelledDiagram

namespace Supplements.WebsterWilliamson

/-- At a point, the matrices of the crossings in `s` lie in the big Bruhat cells if and only if the
minors of these crossings are units. -/
theorem mem_crossingCells_iff {D : LabelledDiagram} {k : Type} [CommRing k] {s : Set D.Crossing}
    {A : Type} [CommRing A] [Algebra k A] {x : (diagramStack D k).Points A} :
    x ∈ (crossingCells D k s).1 A ↔ ∀ c ∈ s, IsUnit (minor c x) :=
  forall₂_congr fun c _ ↦ mem_bigCell_iff c x

end Supplements.WebsterWilliamson
