/-
Codes of vertical vertices and the lists of members computed from them.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Shape
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.ConstantFamilies
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers

/-!
# Codes of vertical vertices

A code gives the base, the cones and, for each circle, the number of its torus end with the number
of its mirror if it has one, or the numbers of the ends of its chain.  A move of one code to
another chooses two signs, images of the circles and the cones, a character and a shift for each
circle.  Its member has one parameter for the twist at each circle and the equation of the Euler
numbers.

## Main definitions

* `LowDimensionalTopology.Fibred.VerticalCode`, `LowDimensionalTopology.Fibred.VerticalCode.Group`.
* `LowDimensionalTopology.Fibred.IsVerticalModel`: a marked vertex with the groups and ends of a code.
* `LowDimensionalTopology.Fibred.verticalMembers`: the members for two codes.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing LowDimensionalTopology.SeifertBordered DihedralGroup

namespace LowDimensionalTopology.Fibred

/-- A circle: its torus end with the mirror if there is one, or the ends of its chain. -/
abbrev VerticalCircle : Type := (ℕ × Option ℕ) ⊕ List ℕ

/-- The base, the cones and the circles. -/
abbrev VerticalCode : Type := (Bool × ℕ) × List (ℕ × ℤ) × List VerticalCircle

/-- The ends at a circle. -/
def circleEnds (x : VerticalCircle) : List ℕ := Sum.elim (fun p => [p.1]) id x

/-- The mirror of a circle. -/
def circleMirror (x : VerticalCircle) : Option ℕ := Sum.elim Prod.snd (fun _ => none) x

/-- The number of reflections at a circle. -/
def circleLen (x : VerticalCircle) : ℕ :=
  Sum.elim (fun p => bif p.2.isSome then 1 else 0) List.length x

namespace VerticalCode

variable (c : VerticalCode)

/-- The number of cones. -/
def numCones : ℕ := c.2.1.length

/-- The number of circles. -/
def numCircles : ℕ := c.2.2.length

/-- The invariants of a cone. -/
def coneData (i : ℕ) : ℕ × ℤ := c.2.1.getD i (0, 0)

/-- The data of a circle. -/
def circle (j : ℕ) : VerticalCircle := c.2.2.getD j (Sum.inr [])

/-- The orders of the cones. -/
def orders (i : Fin c.numCones) : ℕ := (c.coneData i).1

/-- The second invariants of the cones. -/
def invariants (i : Fin c.numCones) : ℤ := (c.coneData i).2

/-- The circles with a mirror. -/
def full (j : Fin c.numCircles) : Bool := (circleMirror (c.circle j)).isSome

/-- The numbers of reflections. -/
def len (j : Fin c.numCircles) : ℕ := circleLen (c.circle j)

/-- The vertical group of a code. -/
abbrev Group : Type := VerticalGroup c.1.1 c.1.2 c.orders c.invariants c.full c.len

/-- The end at a position of a circle. -/
def endNum (j i : ℕ) : ℕ := (circleEnds (c.circle j)).getD i 0

/-- All ends. -/
def allEnds : List ℕ := c.2.2.flatMap circleEnds

/-- The numbers of the mirrors. -/
def allMirrors : List ℕ := c.2.2.filterMap circleMirror

/-- The conditions on a code. -/
structure IsValid : Prop where
  /-- The shape. -/
  shape : IsVerticalShape c.1.1 c.1.2 c.orders c.invariants c.full c.len
  /-- No chain is empty. -/
  chain_ne : ∀ x ∈ c.2.2, x ≠ Sum.inr []
  /-- An end is numbered once. -/
  nodup : c.allEnds.Nodup
  /-- A mirror is numbered once. -/
  nodup_mirrors : c.allMirrors.Nodup

end VerticalCode

/-- A circle is among those of the code. -/
theorem VerticalCode.circle_mem {c : VerticalCode} (j : Fin c.numCircles) :
    c.circle j ∈ c.2.2 := by
  rw [VerticalCode.circle, List.getD_eq_getElem _ _ j.isLt]
  exact List.getElem_mem _

universe u

variable {G : Type u} [Group G]

/-- The marking is that of the model up to conjugation. -/
def IsConjMark {A : Type} [Group A] (m : A →* G) {H : Type} [Group H] (μ : A →* H) (e : H ≃* G) :
    Prop :=
  ∃ x, ∀ y, m y = x * e (μ y) * x⁻¹

/-- **A marked vertex with the group, the ends and the mirrors of a code.** -/
structure IsVerticalModel (c : VerticalCode) (X : MarkedVertex G) (e : c.Group ≃* G) : Prop where
  /-- The code is valid. -/
  valid : c.IsValid
  /-- The parity is that of the reflections. -/
  parity : ∀ x, X.parity (e x) = MirrorGroup.parity _ x
  /-- The ends are those of the code. -/
  mem_ends : ∀ k, k ∈ X.ends ↔ k ∈ c.allEnds
  /-- The mirrors are those of the code. -/
  mem_mirrors : ∀ k, k ∈ X.mirrors ↔ k ∈ c.allMirrors
  /-- The tori at the circles without chains. -/
  torus : ∀ j, ¬ Chained c.full c.len j →
    ∃ m, X.mark (c.endNum j 0) = .inl m ∧ IsConjMark m (verticalTorusEnd j) e
  /-- The pairs along the chains. -/
  pair : ∀ (j : Fin c.numCircles) (i : Fin (c.len j)), c.full j = false →
    ∃ m, X.mark (c.endNum j i) = .inr m ∧ IsConjMark m (verticalAnnulusEnd i.pos (i : ℕ)) e
  /-- The mirrors are reflections. -/
  mirror : ∀ (j : Fin c.numCircles) (k : ℕ), circleMirror (c.circle j) = some k →
    ∀ i : Fin (c.len j), IsConj (e (vMirror ⟨j, i⟩)) (X.mirror k)

/-- The sign of a bit. -/
def bitSign (b : Bool) : ℤˣ := bif b then 1 else -1

/-- The sign of a bit as an integer. -/
def bitInt (b : Bool) : ℤ := bif b then 1 else -1

/-- Two signs, the images of the circles and of the cones, a character and a shift for each
circle. -/
abbrev VerticalMove : Type := (Bool × Bool) × (List ℕ × List ℕ) × List Bool × List ℕ

namespace VerticalMove

variable (c c' : VerticalCode) (m : VerticalMove)

/-- The image of a circle. -/
def circleImage (j : ℕ) : ℕ := m.2.1.1.getD j 0

/-- The image of a cone. -/
def coneImage (i : ℕ) : ℕ := m.2.1.2.getD i 0

/-- The character at a circle. -/
def bit (j : ℕ) : Bool := m.2.2.1.getD j true

/-- The shift at a circle. -/
def shift (j : ℕ) : ℕ := m.2.2.2.getD j 0

/-- The direction at a circle. -/
def dir (j : ℕ) : Bool := m.1.2 == m.bit j

/-- The sign of the fibre at a circle. -/
def fibreSign (j : ℕ) : Bool := m.1.1 == m.bit j

/-- The difference of the invariants at a cone. -/
def coneDefect (i : ℕ) : ℤ :=
  bitInt m.1.1 * (c.coneData i).2 - bitInt m.1.2 * (c'.coneData (m.coneImage i)).2

/-- The move keeps the kinds of the circles and the invariants of the cones. -/
def test : Bool :=
  ((List.range c.numCircles).all fun j =>
    ((circleMirror (c.circle j)).isSome == (circleMirror (c'.circle (m.circleImage j))).isSome) &&
      (circleLen (c.circle j) == circleLen (c'.circle (m.circleImage j)))) &&
    (List.range c.numCones).all fun i =>
      ((c.coneData i).1 == (c'.coneData (m.coneImage i)).1) &&
        (m.coneDefect c c' i % ((c.coneData i).1 : ℤ) == 0)

/-- What the twists add up to. -/
def eulerDefect : ℤ :=
  ((List.range c.numCones).map fun i => m.coneDefect c c' i / ((c.coneData i).1 : ℤ)).sum

/-- The image of a pair in a chain of length `l`. -/
def pairImage (l : ℕ) (j i : ℕ) : ℕ :=
  ((bif m.dir j then (i : ℤ) + m.shift j else (m.shift j : ℤ) - i - 1) % l).toNat

/-- The action at a torus, with the twist as parameter. -/
def torusAction (j e : ℕ) : EndAction :=
  ((e, c'.endNum (m.circleImage j) 0),
    ((([], bitInt (m.dir j)), ([], 0)),
      ((List.replicate j 0 ++ [1], 0), ([], bitInt (m.fibreSign j)))))

/-- The action at a pair. -/
def pairAction (j : ℕ) (l : List ℕ) (i : ℕ) : EndAction :=
  ((l.getD i 0, c'.endNum (m.circleImage j) (m.pairImage l.length j i)),
    constEntries ((bitInt (m.fibreSign j), 0), (0, bitInt (m.dir j))))

/-- The actions at a circle. -/
def circleActions (j : ℕ) : List EndAction :=
  Sum.elim (fun p => [m.torusAction c' j p.1])
    (fun l => (List.range l.length).map (m.pairAction c' j l)) (c.circle j)

/-- The family of a move. -/
def family : Family :=
  ((c.numCircles, [((List.range c.numCircles).map fun j => bitInt (m.bit j),
    m.eulerDefect c c')]), (List.range c.numCircles).flatMap (m.circleActions c c'))

/-- The images of the mirrors. -/
def mirrorImages : List (ℕ × ℕ) :=
  (List.range c.numCircles).filterMap fun j => (circleMirror (c.circle j)).map fun k =>
    (k, (circleMirror (c'.circle (m.circleImage j))).getD 0)

/-- The member of a move. -/
def member : Member := (m.family c c', m.mirrorImages c c')

end VerticalMove

/-- The moves to try. -/
def moveCandidates (c : VerticalCode) : List VerticalMove :=
  let bits := [true, false]
  (bits.flatMap fun s => bits.map fun d => (s, d)).flatMap fun sd =>
    (vertexMaps c.numCircles).flatMap fun σ => (vertexMaps c.numCones).flatMap fun τ =>
      (selections (List.replicate c.numCircles (bif c.1.1 then [true] else bits))).flatMap fun u =>
        (selections ((List.range c.numCircles).map fun j =>
          List.range (max (circleLen (c.circle j)) 1))).map fun t => (sd, (σ, τ), u, t)

/-- The moves of one code to another. -/
def verticalMoves (c c' : VerticalCode) : List VerticalMove :=
  bif (c.1 == c'.1) && (c.numCircles == c'.numCircles) && (c.numCones == c'.numCones) then
    (moveCandidates c).filter fun m => m.test c c'
  else []

/-- **The members for two codes of vertical vertices.** -/
def verticalMembers (c c' : VerticalCode) : List Member :=
  (verticalMoves c c').map fun m => m.member c c'

end LowDimensionalTopology.Fibred
