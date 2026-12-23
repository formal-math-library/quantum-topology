import Canon.Other.Proofs.Knot.Tangle.Generic
import Mathlib.Logic.Relation

/-!
# Reidemeister moves on plane diagrams of tangles

A move happens in a closed round disc of the open strip. Outside it the two diagrams coincide.
Inside, each consists of strands that run from rim to rim, matched by their ends: one strand with
no crossing or one curl, two strands with no crossing or a bigon of which one side is over, or
three strands crossing in pairs with one and the same order of heights.
-/

noncomputable section

namespace Canon

namespace Tangle

variable {n m : ℕ}

/-- The square of the Euclidean distance of a point of the plane of projection from `z`. -/
def discSq (z : ℝ × ℝ) (p : ℝ × ℝ) : ℝ := (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2

/-- A piece of a component: the component and the first and last parameter of the piece. -/
abbrev Strand (T : Tangle n m) : Type := T.Component × ℝ × ℝ

/-- The strands `σ` are the whole part of the diagram of `T` over the closed disc with centre
`z` and radius `r`: each runs inside the open disc from rim to rim, they do not overlap, their
ends have different projections and no other point of `T` projects into the disc. -/
def IsStrandSystem (T : Tangle n m) (z : ℝ × ℝ) (r : ℝ) {k : ℕ} (σ : Fin k → T.Strand) : Prop :=
  (∀ j, (σ j).2.1 < (σ j).2.2 ∧ (σ j).2.2 < (σ j).2.1 + 1 ∧
    (∀ i, (σ j).1 = Sum.inl i → 0 ≤ (σ j).2.1 ∧ (σ j).2.2 ≤ 1) ∧
    discSq z (T.shadow (σ j).1 (σ j).2.1) = r ^ 2 ∧
    discSq z (T.shadow (σ j).1 (σ j).2.2) = r ^ 2 ∧
    ∀ u ∈ Set.Ioo (σ j).2.1 (σ j).2.2, discSq z (T.shadow (σ j).1 u) < r ^ 2) ∧
  Function.Injective (fun p : Fin k × Bool =>
    T.shadow (σ p.1).1 (if p.2 then (σ p.1).2.2 else (σ p.1).2.1)) ∧
  Pairwise (fun i j => Disjoint (T.curve (σ i).1 '' Set.Icc (σ i).2.1 (σ i).2.2)
    (T.curve (σ j).1 '' Set.Icc (σ j).2.1 (σ j).2.2)) ∧
  ∀ c, ∀ t ∈ T.domain c, discSq z (T.shadow c t) ≤ r ^ 2 →
    ∃ j, T.curve c t ∈ T.curve (σ j).1 '' Set.Icc (σ j).2.1 (σ j).2.2

/-- The crossings of strand `i` with strand `j`, as pairs of parameters; a crossing of a strand
with itself is listed once, the earlier parameter first. -/
def strandCrossings (T : Tangle n m) {k : ℕ} (σ : Fin k → T.Strand) (i j : Fin k) :
    Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (σ i).2.1 (σ i).2.2 ∧ p.2 ∈ Set.Icc (σ j).2.1 (σ j).2.2 ∧
    T.Meets ((σ i).1, p.1) ((σ j).1, p.2) ∧ (i = j → p.1 < p.2)}

/-- At every crossing of strand `i` with strand `j`, strand `i` is over. -/
def StrandOver (T : Tangle n m) {k : ℕ} (σ : Fin k → T.Strand) (i j : Fin k) : Prop :=
  ∀ p ∈ T.strandCrossings σ i j, T.IsOver ((σ i).1, p.1) ((σ j).1, p.2)

/-- The diagrams of `T` and `T'` differ only inside a closed disc in the open strip, where they
consist of the strands `σ` and `σ'`, and the strands with the same number have the same ends. -/
def AgreeOutsideDisc (T T' : Tangle n m) {k : ℕ} (σ : Fin k → T.Strand)
    (σ' : Fin k → T'.Strand) : Prop :=
  ∃ (z : ℝ × ℝ) (r : ℝ), 0 < r ∧ 0 < z.2 - r ∧ z.2 + r < 1 ∧
    T.IsStrandSystem z r σ ∧ T'.IsStrandSystem z r σ' ∧
    (∀ p : EuclideanSpace ℝ (Fin 3), r ^ 2 ≤ discSq z (p 0, p 2) →
      (p ∈ T.image ↔ p ∈ T'.image)) ∧
    ∀ j, ({T.curve (σ j).1 (σ j).2.1, T.curve (σ j).1 (σ j).2.2} :
        Set (EuclideanSpace ℝ (Fin 3))) =
      {T'.curve (σ' j).1 (σ' j).2.1, T'.curve (σ' j).1 (σ' j).2.2}

/-- Insertion of a curl: both projections are generic and, inside a disc, `T'` has one
strand with one crossing with itself where `T` has one strand without crossings. The curl may be
twisted to the left or to the right.

-/
def IsCurlMove (T T' : Tangle n m) : Prop :=
  T.IsGeneric ∧ T'.IsGeneric ∧ ∃ (σ : Fin 1 → T.Strand) (σ' : Fin 1 → T'.Strand),
    T.AgreeOutsideDisc T' σ σ' ∧
    T.strandCrossings σ 0 0 = ∅ ∧ ∃ p, T'.strandCrossings σ' 0 0 = {p}

/-- The tangency move between generic projections: inside a disc, two strands without
crossings become two strands that cross each other twice, the same one over at both crossings, and neither crossing itself.
-/
def IsTangencyMove (T T' : Tangle n m) : Prop :=
  T.IsGeneric ∧ T'.IsGeneric ∧ ∃ (σ : Fin 2 → T.Strand) (σ' : Fin 2 → T'.Strand),
    T.AgreeOutsideDisc T' σ σ' ∧
    (∀ i j, T.strandCrossings σ i j = ∅) ∧ (∀ i, T'.strandCrossings σ' i i = ∅) ∧
    (T'.strandCrossings σ' 0 1).ncard = 2 ∧
    (T'.StrandOver σ' 0 1 ∨ T'.StrandOver σ' 1 0)

/-- The triple point move between generic projections: inside a disc, both diagrams have three
strands, each pair crossing once and none crossing itself, with the heights in one order, the same
for both diagrams, and on
each strand the two crossings come in opposite orders in the two diagrams.

-/
def IsTriplePointMove (T T' : Tangle n m) : Prop :=
  T.IsGeneric ∧ T'.IsGeneric ∧ ∃ (σ : Fin 3 → T.Strand) (σ' : Fin 3 → T'.Strand),
    T.AgreeOutsideDisc T' σ σ' ∧
    (∀ i, T.strandCrossings σ i i = ∅) ∧ (∀ i, T'.strandCrossings σ' i i = ∅) ∧
    (∀ i j, i < j → (T.strandCrossings σ i j).ncard = 1 ∧ (T'.strandCrossings σ' i j).ncard = 1 ∧
      T.StrandOver σ i j ∧ T'.StrandOver σ' i j) ∧
    ∀ i, T.curve (σ i).1 (σ i).2.1 = T'.curve (σ' i).1 (σ' i).2.1 ∧
      ∀ j l, i ≠ j → i ≠ l → j ≠ l →
        ∀ p ∈ T.strandCrossings σ i j, ∀ q ∈ T.strandCrossings σ i l,
        ∀ p' ∈ T'.strandCrossings σ' i j, ∀ q' ∈ T'.strandCrossings σ' i l,
          (p.1 < q.1 ↔ q'.1 < p'.1)

/-- One step between plane diagrams: an isotopy of diagrams, or one of the Reidemeister moves,
forwards or backwards, both projections being generic.
-/
def IsReidemeisterStep (T T' : Tangle n m) : Prop :=
  T.IsGeneric ∧ T'.IsGeneric ∧
    (T.IsDiagramIsotopic T' ∨ T.IsCurlMove T' ∨ T'.IsCurlMove T ∨ T.IsTangencyMove T' ∨
      T'.IsTangencyMove T ∨ T.IsTriplePointMove T')

/-- Two plane diagrams are connected by a finite chain of diagram isotopies and Reidemeister
moves.
-/
def ReidemeisterEquiv : Tangle n m → Tangle n m → Prop :=
  Relation.EqvGen IsReidemeisterStep

end Tangle

end Canon
