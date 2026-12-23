/-
Parts of a complex whose boundary has the shape of a plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CapEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Trivial

/-!
# The shape of a plate

A part with an outer chain has the shape of a plate when its lakes off the chain fall into the
faces of the plate, the two ends `0` and `1` and the sides `2` and `3`, the side `2` following the
last region of the chain, so that each face is simply connected, the marked edges between two
faces make one line for each edge of the plate between two lakes, and round the vertices of the
plate the marks follow one another as they do there.

## Main definitions

* `PatternedComplex.HasPlateShape`.
-/

namespace NormalSurfaces.Knottedness

/-- The two faces are those at an edge between two lakes of a plate with the given number of sides
in lakes. -/
def IsPlateLine (lakes : Fin 3) (A B : Fin 4) : Prop :=
  A ≠ B ∧ ¬ ((A : ℕ) < 2 ∧ (B : ℕ) < 2) ∧ (A : ℕ) < lakes + 2 ∧ (B : ℕ) < lakes + 2

/-- The side that comes before the first region of the chain of a plate. -/
def firstSide (lakes : Fin 3) : Fin 4 :=
  ![0, 2, 3] lakes

namespace PatternedComplex

variable (X : PatternedComplex)

/-- A lake off a chain. -/
def IsOffChain (out : List (Fin X.size)) (d : Fin X.size) : Prop :=
  X.kind d = .lake ∧ d ∉ X.quadDarts out

/-- One step along a line of marks between lakes off a chain, past a vertex of two marks. -/
def IsLineStep (out : List (Fin X.size)) (d y : Fin X.size) : Prop :=
  ∃ x, X.Sector d x ∧ X.Sector x d ∧ d ≠ x ∧ y = X.boundaryMate x ∧
    X.IsOffChain out d ∧ X.IsOffChain out (X.boundaryMate d) ∧
    X.IsOffChain out x ∧ X.IsOffChain out y

/-- **The shape of a plate**, with the faces of the lakes off the chain and for two adjoining
faces the first segment of their line. -/
structure HasPlateShape (out : List (Fin X.size)) (lakes : Fin 3) (face : Fin X.size → Fin 4)
    (seg : Fin 4 → Fin 4 → Fin X.size) : Prop where
  /-- The chain. -/
  chain : X.IsOuterChain out (decide (lakes = 0))
  /-- Lakes meet lakes only. -/
  kind_mate : ∀ d, X.kind d = .lake → X.kind (X.boundaryMate d) = .lake
  /-- A region is in one face. -/
  face_next : ∀ d, X.IsOffChain out d → face (X.next d) = face d
  /-- The faces are those of the plate. -/
  face_lt : ∀ d, X.IsOffChain out d → (face d : ℕ) < lakes + 2
  /-- Across an edge without mark one stays in a face. -/
  face_mate : ∀ d, X.IsOffChain out d → X.mark d = false →
    X.IsOffChain out (X.boundaryMate d) ∧ face (X.boundaryMate d) = face d
  /-- The ends are beside the chain. -/
  face_ends : ∀ o ∈ out,
    (X.IsOffChain out (X.boundaryMate o) ∧ face (X.boundaryMate o) = 0) ∧
      (X.IsOffChain out (X.boundaryMate (X.next (X.next o))) ∧
        face (X.boundaryMate (X.next (X.next o))) = 1)
  /-- The sides are beyond the ends of the chain. -/
  face_seams : lakes ≠ 0 → ∀ a ∈ out.head?, ∀ z ∈ out.getLast?,
    (X.IsOffChain out (X.boundaryMate (X.next a)) ∧
        face (X.boundaryMate (X.next a)) = firstSide lakes) ∧
      (X.IsOffChain out (X.boundaryMate (X.next (X.next (X.next z)))) ∧
        face (X.boundaryMate (X.next (X.next (X.next z)))) = 2)
  /-- The first segment of a line lies between its faces. -/
  seg_spec : ∀ A B, IsPlateLine lakes A B → X.mark (seg A B) = true ∧
    (X.IsOffChain out (seg A B) ∧ face (seg A B) = A) ∧
      (X.IsOffChain out (X.boundaryMate (seg A B)) ∧ face (X.boundaryMate (seg A B)) = B)
  /-- The marked edges off the chain make up the lines. -/
  mark_line : ∀ d, X.IsOffChain out d → X.IsOffChain out (X.boundaryMate d) → X.mark d = true →
    IsPlateLine lakes (face d) (face (X.boundaryMate d)) ∧
      Relation.EqvGen (X.IsLineStep out) d (seg (face d) (face (X.boundaryMate d)))
  /-- Round the vertices between two regions of the chain. -/
  junction : ∀ o p, (o, p) ∈ out.zip out.tail ∨
      lakes = 0 ∧ o ∈ out.getLast? ∧ p ∈ out.head? →
    X.Sector o (X.boundaryMate p) ∧
      X.Sector (X.next (X.next p)) (X.boundaryMate (X.next (X.next o)))
  /-- Round the vertices at the first seam. -/
  first : lakes ≠ 0 → ∀ a ∈ out.head?,
    X.Sector (X.next a) (seg (firstSide lakes) 0) ∧
      X.Sector (seg (firstSide lakes) 0) (X.boundaryMate a) ∧
      X.Sector (X.next (X.next a)) (seg 1 (firstSide lakes)) ∧
      X.Sector (seg 1 (firstSide lakes)) (X.boundaryMate (X.next a))
  /-- Round the vertices at the last seam. -/
  last : lakes ≠ 0 → ∀ z ∈ out.getLast?,
    X.Sector z (seg 0 2) ∧ X.Sector (seg 0 2) (X.boundaryMate (X.next (X.next (X.next z)))) ∧
      X.Sector (X.next (X.next (X.next z))) (seg 2 1) ∧
      X.Sector (seg 2 1) (X.boundaryMate (X.next (X.next z)))
  /-- Round the vertices between the two sides. -/
  between : lakes = 2 →
    (X.Sector (seg 3 2) (seg 2 0) ∧ X.Sector (seg 2 0) (seg 0 3) ∧
      X.Sector (seg 0 3) (seg 3 2)) ∧
    X.Sector (seg 2 3) (seg 3 1) ∧ X.Sector (seg 3 1) (seg 1 2) ∧ X.Sector (seg 1 2) (seg 2 3)
  /-- Values of crossings without marks come from potentials of the regions. -/
  potential : ∀ (G : Type) [Group G] (q : Fin X.size → G),
    (∀ d, X.IsOffChain out d → X.mark d = false →
      X.crossing q (X.boundaryMate d) * X.crossing q d = 1) →
    ∃ φ : Fin X.size → G, (∀ d, X.IsOffChain out d → φ (X.next d) = φ d) ∧
      ∀ d, X.IsOffChain out d → X.mark d = false →
        φ d * X.crossing q d * (φ (X.boundaryMate d))⁻¹ = 1

end PatternedComplex

end NormalSurfaces.Knottedness
