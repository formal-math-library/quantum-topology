/-
The node of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Band

/-!
# The node of an end ball

With the quads at the frontier of an end ball unglued, the node of the ball holds its lower copy.
Its lakes are this copy, the quads and old lakes. Off the band round the copy and the quads the old
lakes are an open disc, in which the marks make no circle, branch at one vertex at most and come
to the band at three points at most.

## Main definitions

* `PatternedComplex.Pattern.IsOldLakeDart`, `innerLakeDarts`: the old lakes, and off the band.
* `PatternedComplex.Pattern.IsEndPart`: the part of an end ball.
* `PatternedComplex.Pattern.IsEndNode`: what a node holds.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
  (K : Finset (Fin C.size)) (U : Point P.count → Prop)

/-- A dart of an old lake in the cut complex. -/
def IsOldLakeDart (d : Fin (C.cut P).size) : Prop :=
  (C.cut P).kind d = .lake ∧ ∀ p, d ≠ cutEquiv P (.beside p)

open Classical in
/-- The darts of old lakes in a set that are off the band. -/
noncomputable def innerLakeDarts (N : Finset (Fin (C.cut P).size)) :
    Finset (Fin (C.cut P).size) :=
  N.filter fun d => P.IsOldLakeDart d ∧ ¬ P.capBand s b K U d

variable {P s b K U}

/-- The part of an end ball in the cut complex with the quads at the frontier unglued: it is
connected and closed, and of the new lakes and unglued regions it holds the lower copy and the
quads. -/
structure IsEndPart (h : P.IsEndBall s K b U) (N : Finset (Fin (C.cut P).size)) : Prop where
  /-- Whole corners. -/
  rot_mem : ∀ d, (C.cut P).rot d ∈ N ↔ d ∈ N
  /-- Whole edges of cells. -/
  flip_mem : ∀ d, (C.cut P).flip d ∈ N ↔ d ∈ N
  /-- Off the quads the part is closed under the gluing. -/
  glue_mem : ∀ d, ((C.cut P).unglue h.isUngluable_frontierRegions).glue d ∈ N ↔ d ∈ N
  /-- Of the new lakes it holds the lower copy. -/
  beside_mem : ∀ p, cutEquiv P (.beside p) ∈ N ↔ P.IsLowerPoint s b U p
  /-- Of the unglued regions it holds the quads. -/
  quad_mem : ∀ u, cutEquiv P u ∈ P.frontierRegions K U →
    (cutEquiv P u ∈ N ↔ P.IsEndQuadDart K U u)
  /-- It is connected. -/
  connected : ∀ d ∈ N, ∀ e ∈ N,
    ((C.cut P).unglue h.isUngluable_frontierRegions).componentSetoid d e

/-- **The node of an end ball**, in the cut complex with the quads at the frontier unglued: it
holds the lower copy and the quads, and its old lakes off the band are an open disc with few
marks. -/
structure IsEndNode (h : P.IsEndBall s K b U) (N : Finset (Fin (C.cut P).size))
    : Prop extends IsEndPart h N where
  /-- The old lakes are joined off the band. -/
  inner_connected : ∀ d ∈ N, ∀ e ∈ N, P.IsOldLakeDart d → P.IsOldLakeDart e →
    Relation.EqvGen (fun x y => x ∈ N ∧ P.IsOldLakeDart x ∧
      (y = (C.cut P).next x ∨ (x ∈ P.innerLakeDarts s b K U N ∧
        y = ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate x))) d e
  /-- The old lakes off the band are an open disc. -/
  inner_euler :
    2 * (Nat.card (Quotient ((((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid).comap
        (Subtype.val : {d // d ∈ P.innerLakeDarts s b K U N ∧
          ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
            (P.capBand s b K U) d} → Fin (C.cut P).size))) : ℤ) -
      (P.innerLakeDarts s b K U N).card +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
        (Subtype.val : {d // d ∈ N ∧ P.IsOldLakeDart d} → Fin (C.cut P).size))) = 2
  /-- At most three marks come to the band. -/
  exits_le : Nat.card {d // d ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark d = true ∧
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) d} ≤ 3
  /-- Away from the band the marks make no circle. -/
  no_circle : ∀ A : Set (Fin (C.cut P).size),
    (∀ d ∈ A, d ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark d = true ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) d ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate d ∈ A) →
    (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid d e})) → A = ∅
  /-- Away from the band they branch at one vertex at most. -/
  branch_unique : ∀ d e : Fin (C.cut P).size,
    (∀ x ∈ ({d, e} : Finset _), x ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark x = true ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) x ∧
      3 ≤ Nat.card {y // y ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark y = true ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid x y}) →
    ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid d e

variable {h : P.IsEndBall s K b U} {N : Finset (Fin (C.cut P).size)}

/-- Along the rim of an old lake one stays on old lakes. -/
theorem IsOldLakeDart.next {d : Fin (C.cut P).size} (hd : P.IsOldLakeDart d) :
    P.IsOldLakeDart ((C.cut P).next d) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  refine ⟨((C.cut P).kind_next _).trans hd.1, fun p hp => ?_⟩
  rw [cut_next] at hp
  have hp' := (cutEquiv P).injective hp
  rcases u with x | q | q
  · rw [cutNext] at hp'
    split at hp' <;> cases hp'
  · cases hp'
  · exact hd.2 q rfl

/-- Only old lakes come before an old lake along a rim. -/
theorem IsOldLakeDart.of_next {d : Fin (C.cut P).size}
    (hd : P.IsOldLakeDart ((C.cut P).next d)) : P.IsOldLakeDart d := by
  refine ⟨((C.cut P).kind_next d).symm.trans hd.1, ?_⟩
  rintro q rfl
  exact hd.2 _ (cut_next P (.beside q))

/-- A dart is in the part exactly when the next one along its rim is. -/
theorem IsEndPart.next_mem (hN : P.IsEndPart h N) (d : Fin (C.cut P).size) :
    (C.cut P).next d ∈ N ↔ d ∈ N := by
  rw [next_apply, hN.rot_mem, hN.flip_mem]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
