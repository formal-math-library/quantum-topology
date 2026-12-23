/-
The test at the end of a hierarchy.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups

/-!
# The final test

A complex passes the final test when the boundary components with lakes are spheres on which the
pattern is connected without loose ends, and every cut of the pattern by at most three edges into
two connected parts leaves a part without circles and with at most one branching vertex. Then a
curve that crosses the pattern at most three times cuts off a part of the sphere in which the
pattern is trivial. Vertices are those of the boundary surface, the cycles of the turn.

## Main definitions

* `PatternedComplex.IsLineDart`, `PatternedComplex.IsBranchDart`.
* `PatternedComplex.lineSetoid`: the parts of the pattern left by removing edges.
* `PatternedComplex.HasClosedMarks`: the pattern has no loose ends.
* `PatternedComplex.IsSmallPart`: a part is trivial.
* `PatternedComplex.PassesEndTest`: the test.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable (C : PatternedComplex)

/-- A dart of a lake on a marked edge. -/
def IsLineDart (d : Fin C.size) : Prop :=
  C.mark d = true ∧ C.kind d = .lake

/-- At least three marked edges meet at the tail. -/
def IsBranchDart (d : Fin C.size) : Prop :=
  3 ≤ Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle d e}

/-- The pattern has no loose end. -/
def HasClosedMarks : Prop :=
  ∀ d, C.IsLineDart d → ∃ e, e ≠ d ∧ C.IsLineDart e ∧ C.turn.SameCycle d e

/-- The marked edges of the darts in a list. -/
def IsCutDart (X : List (Fin C.size)) (d : Fin C.size) : Prop :=
  ∃ a ∈ X, d = a ∨ d = C.boundaryMate a

/-- The marked darts whose tails are joined by marked edges off a list of edges. -/
def lineSetoid (X : List (Fin C.size)) : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e => C.IsLineDart d ∧ C.IsLineDart e ∧
    (C.turn.SameCycle d e ∨ (¬ C.IsCutDart X d ∧ e = C.boundaryMate d))

/-- The part of a dart left by removing edges has fewer edges than vertices, so no circle, and at
most one branching vertex. -/
def IsSmallPart (X : List (Fin C.size)) (d : Fin C.size) : Prop :=
  Nat.card {e // C.lineSetoid X d e ∧ ¬ C.IsCutDart X e} <
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap
        (Subtype.val : {e // C.lineSetoid X d e} → Fin C.size))) ∧
    ∀ e f, C.lineSetoid X d e → C.lineSetoid X d f → C.IsBranchDart e → C.IsBranchDart f →
      C.turn.SameCycle e f

/-- **The final test.** -/
structure PassesEndTest : Prop where
  /-- No loose ends. -/
  closed : C.HasClosedMarks
  /-- Lakes lie on spheres. -/
  sphere : ∀ φ : C.BoundaryFlag, C.kind φ.1.1 = .lake → C.IsSphereAt φ
  /-- The pattern on one sphere is connected. -/
  connected : ∀ φ ψ : C.BoundaryFlag, C.IsLineDart φ.1.1 → C.IsLineDart ψ.1.1 →
    flagSetoid C.endPerm C.cornerPerm C.matePerm φ ψ → C.lineSetoid [] φ.1.1 ψ.1.1
  /-- Of two parts left by removing at most three edges, all between them, one is small. -/
  cut : ∀ a b c, C.IsLineDart a → C.IsLineDart b → C.IsLineDart c →
    ¬ C.lineSetoid [a, b, c] a (C.boundaryMate a) →
    (∀ x ∈ [b, c], (C.lineSetoid [a, b, c] x a ∧
          C.lineSetoid [a, b, c] (C.boundaryMate x) (C.boundaryMate a)) ∨
        (C.lineSetoid [a, b, c] x (C.boundaryMate a) ∧
          C.lineSetoid [a, b, c] (C.boundaryMate x) a)) →
    C.IsSmallPart [a, b, c] a ∨ C.IsSmallPart [a, b, c] (C.boundaryMate a)

end NormalSurfaces.Knottedness.PatternedComplex
