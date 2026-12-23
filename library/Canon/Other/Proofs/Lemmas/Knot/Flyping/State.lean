import Canon.Other.Proofs.Lemmas.Knot.Flyping.Frame
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Defs

/-!
# States of a surface against a checkerboard surface

A state records how a spanning surface meets the white checkerboard surface of a frame, each
crossing being a band or open: the endpoints on each edge, numbered from its over end, the events
on the vertical arc of each open crossing, numbered from over to under, and the chords in the
white and the black faces. The counts of the curves in the upper and in the lower sphere give
its excess.

On an edge the list of endpoints is preceded by a band point when the over end is a band; the
letters are the gaps of this list, or one letter when it is empty. The event `(k, j)` lies in the
white corner `k`; from above it is met by the black corner `k`, from below by `flip k`.
-/

namespace Canon.Flyping

variable {C : Type*}

/-- The marks of a state: bands, endpoints and events. -/
structure Marks (F : Frame C) where
  /-- Whether a crossing is a band. -/
  band : C → Bool
  /-- The number of endpoints on each edge. -/
  numEnds : C × Bool → ℕ
  /-- The number of events on the vertical arc of each crossing. -/
  numEvents : C → ℕ
  numEvents_eq_zero : ∀ c, band c = true → numEvents c = 0

namespace Marks

variable {F : Frame C} (S : Marks F)

/-- The length of the list of an edge. -/
def listLength (e : C × Bool) : ℕ := (if S.band e.1 then 1 else 0) + S.numEnds e

/-- The number of letters on an edge. -/
def numLetters (e : C × Bool) : ℕ := if S.listLength e = 0 then 1 else S.listLength e - 1

/-- The endpoints. -/
abbrev Endpoint : Type _ := (e : C × Bool) × Fin (S.numEnds e)

/-- The two sides of each event, by white corner. -/
abbrev Event : Type _ := (k : C × Bool) × Fin (S.numEvents k.1)

/-- The letters. -/
abbrev Letter : Type _ := (e : C × Bool) × Fin (S.numLetters e)

/-- The band points, one at the over end of each edge that starts at a band. -/
abbrev BandPoint : Type _ := {e : C × Bool // S.band e.1 = true}

/-- The points of white faces. -/
abbrev FaceItem : Type _ := S.Endpoint ⊕ S.Event

/-- The points of black faces. -/
abbrev HoleItem : Type _ := S.Letter ⊕ S.Event

/-- The points of the upper sphere. -/
abbrev TopPoint : Type _ := S.FaceItem ⊕ S.Letter

/-- The points of the lower sphere. -/
abbrev Point : Type _ := S.TopPoint ⊕ S.BandPoint

/-- A point of a black face in the upper sphere. -/
def holeTop : S.HoleItem → S.TopPoint := Sum.elim .inr fun v => .inl (.inr v)

/-- The other side of an event. -/
def eventFlip (v : S.Event) : S.Event := ⟨Frame.flip v.1, v.2⟩

/-- The sides of an event are exchanged in pairs. -/
theorem eventFlip_eventFlip (v : S.Event) : S.eventFlip (S.eventFlip v) = v := by
  obtain ⟨⟨c, _ | _⟩, j⟩ := v <;> rfl

/-- A crossing with an event is open. -/
theorem band_eq_false {k : C × Bool} (j : Fin (S.numEvents k.1)) : S.band k.1 = false :=
  Bool.eq_false_iff.2 fun h => by
    have := S.numEvents_eq_zero k.1 h
    exact absurd j.isLt (by omega)

/-- A point of a black face in the lower sphere. -/
def holeBottom : S.HoleItem → S.TopPoint :=
  Sum.elim .inr fun v => .inl (.inr (S.eventFlip v))

/-- The point at place `i` in the list of the edge `e`. -/
def listPoint (e : C × Bool) (i : Fin (S.listLength e)) : S.Point :=
  if h : S.band e.1 = true then
    if hi : (i : ℕ) = 0 then .inr ⟨e, h⟩
    else .inl (.inl (.inl ⟨e, ⟨i - 1, by
      have := i.isLt; simp only [listLength, h, if_true] at this; omega⟩⟩))
  else .inl (.inl (.inl ⟨e, ⟨i, by
    have := i.isLt; simp only [listLength, h, Bool.false_eq_true, if_false] at this; omega⟩⟩))

/-- The first point of an edge: the start of its list, or its one letter. -/
def firstPoint (e : C × Bool) : S.Point :=
  if h : S.listLength e = 0 then .inl (.inr ⟨e, ⟨0, by simp [numLetters, h]⟩⟩)
  else S.listPoint e ⟨0, by omega⟩

/-- The last point of an edge: the end of its list, or its one letter. -/
def lastPoint (e : C × Bool) : S.Point :=
  if h : S.listLength e = 0 then .inl (.inr ⟨e, ⟨0, by simp [numLetters, h]⟩⟩)
  else S.listPoint e ⟨S.listLength e - 1, by omega⟩

/-- The arcs over the crossings and along the edges in the upper sphere: a letter runs to the
point of its list after it, and the first points of the edges at an open crossing run over it. -/
inductive TopLink : S.Point → S.Point → Prop
  | rung (l : S.Letter) (h : (l.2 : ℕ) + 1 < S.listLength l.1) :
      TopLink (.inl (.inr l)) (S.listPoint l.1 ⟨l.2 + 1, h⟩)
  | across (c : C) (h : S.band c = false) :
      TopLink (S.firstPoint (c, false)) (S.firstPoint (c, true))

/-- The arcs in the lower sphere: a letter runs to the point of its list before it, the last
points of the edges at an open crossing run under it, and at a band each runs to the band point
of its black corner. -/
inductive BottomLink : S.Point → S.Point → Prop
  | rung (l : S.Letter) (h : (l.2 : ℕ) < S.listLength l.1) :
      BottomLink (.inl (.inr l)) (S.listPoint l.1 ⟨l.2, h⟩)
  | across (c : C) (h : S.band c = false) :
      BottomLink (S.lastPoint (F.under.symm (c, false))) (S.lastPoint (F.under.symm (c, true)))
  | toBand (k : C × Bool) (h : S.band k.1 = true) :
      BottomLink (S.lastPoint (F.under.symm k)) (.inr ⟨k, h⟩)

/-- The gaps between the points on the sides of the cells: of a corner, of an edge seen from its
white face, and of an edge seen from its black face, in the orders of the points. -/
inductive Gap : Type _
  | corner (k : C × Bool) (i : Fin (S.numEvents k.1 + 1))
  | whiteSide (e : C × Bool) (i : Fin (S.numEnds e + 1))
  | blackSide (e : C × Bool) (i : Fin (S.numLetters e + 1))

/-- The gap before a point going round its white face. -/
def faceBefore : S.FaceItem → S.Gap
  | .inl p => .whiteSide p.1 p.2.succ
  | .inr v => .corner v.1 v.2.castSucc

/-- The gap after a point going round its white face. -/
def faceAfter : S.FaceItem → S.Gap
  | .inl p => .whiteSide p.1 p.2.castSucc
  | .inr v => .corner v.1 v.2.succ

/-- The gap before a point going round its black face. -/
def holeBefore : S.HoleItem → S.Gap
  | .inl l => .blackSide l.1 l.2.castSucc
  | .inr v => .corner v.1 v.2.succ

/-- The gap after a point going round its black face. -/
def holeAfter : S.HoleItem → S.Gap
  | .inl l => .blackSide l.1 l.2.succ
  | .inr v => .corner v.1 v.2.castSucc

/-- Consecutive sides of a white face share a gap. -/
inductive FaceSeam : S.Gap → S.Gap → Prop
  | under (k : C × Bool) :
      FaceSeam (.corner k (Fin.last _)) (.whiteSide (F.under.symm k) (Fin.last _))
  | over (k : C × Bool) :
      FaceSeam (.whiteSide (Frame.flip k) 0) (.corner k 0)

/-- Consecutive sides of a black face share a gap. -/
inductive HoleSeam : S.Gap → S.Gap → Prop
  | over (k : C × Bool) : HoleSeam (.corner k 0) (.blackSide k 0)
  | under (k : C × Bool) :
      HoleSeam (.blackSide k (Fin.last _)) (.corner (F.under k) (Fin.last _))

/-- The two sides of an edge meet in the upper sphere: at the over end across the crossing,
behind the last points, and between the arcs from letters to the points after them. -/
inductive TopGlue : S.Gap → S.Gap → Prop
  | over (k : C × Bool) : TopGlue (.whiteSide (Frame.flip k) 0) (.blackSide k 0)
  | last (k : C × Bool) : TopGlue (.blackSide k (Fin.last _)) (.whiteSide k (Fin.last _))
  | rung (k : C × Bool) (i : Fin (S.numLetters k + 1)) (j : Fin (S.numEnds k + 1))
      (hk : S.listLength k ≠ 0) (h : (j : ℕ) + (if S.band k.1 then 1 else 0) = (i : ℕ) + 1) :
      TopGlue (.blackSide k i) (.whiteSide k j)

/-- The white corner on whose side a face item lies. -/
def faceCorner : S.FaceItem → C × Bool
  | .inl p => F.under p.1
  | .inr v => v.1

/-- The black corner on whose side a hole item lies. -/
def holeCorner : S.HoleItem → C × Bool
  | .inl l => l.1
  | .inr v => v.1

end Marks

/-- A system of arcs in the white surface: marks with chords in the white faces. -/
structure ArcSystem (F : Frame C) extends Marks F where
  /-- The chords in the white faces. -/
  faceMate : Equiv.Perm toMarks.FaceItem
  faceMate_mate : ∀ p, faceMate (faceMate p) = p
  faceMate_ne : ∀ p, faceMate p ≠ p
  faceMate_same : ∀ p, Relation.EqvGen (fun a b => F.whiteNext a = b)
    (toMarks.faceCorner p) (toMarks.faceCorner (faceMate p))

/-- A state: a system with chords in the black faces. -/
structure State (F : Frame C) extends ArcSystem F where
  /-- The chords in the black faces. -/
  holeMate : Equiv.Perm toMarks.HoleItem
  holeMate_mate : ∀ p, holeMate (holeMate p) = p
  holeMate_ne : ∀ p, holeMate p ≠ p
  holeMate_same : ∀ p, Relation.EqvGen (fun a b => F.under a = b)
    (toMarks.holeCorner p) (toMarks.holeCorner (holeMate p))

namespace ArcSystem

variable {F : Frame C} (S : ArcSystem F)

/-- Two face items follow each other on one arc or circle of the system. -/
def ArcStep (p q : S.FaceItem) : Prop :=
  S.faceMate p = q ∨ ∃ v, p = .inr v ∧ q = .inr (S.eventFlip v)

/-- The arcs and circles that are no bands. -/
abbrev Arc : Type _ := Quotient (Relation.EqvGen.setoid S.ArcStep)

/-- The black corner at a face item: that of its edge, or the one above its event. Going round a
black face, the crossings with an arc are those at the items whose corner lies on the face. -/
def blackCorner : S.FaceItem → C × Bool
  | .inl p => p.1
  | .inr v => v.1

/-- The parity with which an arc crosses the loop round the black face of the corner `r`. -/
noncomputable def row (a : S.Arc) (r : C × Bool) : ZMod 2 :=
  (Nat.card {p : S.FaceItem // Quotient.mk _ p = a ∧
    Relation.EqvGen (fun k l => F.under k = l) (S.blackCorner p) r} : ℕ)

/-- Two gaps on the boundary of one piece of a white face cut along the chords. -/
def FaceStep (g g' : S.Gap) : Prop :=
  S.FaceSeam g g' ∨ ∃ p, g = S.faceBefore p ∧ g' = S.faceAfter (S.faceMate p)

/-- The gaps on white faces. -/
def IsFaceGap : S.Gap → Prop
  | .blackSide _ _ => False
  | _ => True

/-- The chords do not cross: each white face is cut into one piece more than it has chords. -/
def IsNonCrossing : Prop :=
  2 * classCount (fun g g' : {g // S.IsFaceGap g} => S.FaceStep g.1 g'.1) =
    Nat.card S.FaceItem + 2 * F.numWhite

end ArcSystem

namespace State

variable {F : Frame C} (S : State F)

/-- Two gaps on the boundary of one piece of a black face cut along the chords. -/
def HoleStep (g g' : S.Gap) : Prop :=
  S.HoleSeam g g' ∨ ∃ p, g = S.holeBefore p ∧ g' = S.holeAfter (S.holeMate p)

/-- The gaps on black faces. -/
def IsHoleGap : S.Gap → Prop
  | .whiteSide _ _ => False
  | _ => True

/-- The chords in the faces of both colours do not cross. -/
def IsNonCrossing : Prop :=
  S.toArcSystem.IsNonCrossing ∧
    2 * classCount (fun g g' : {g // S.IsHoleGap g} => S.HoleStep g.1 g'.1) =
      Nat.card S.HoleItem + 2 * F.numBlack

/-- The chords in the white faces, as arcs of either sphere. -/
def FaceChord (a b : S.Point) : Prop :=
  ∃ p, a = .inl (.inl p) ∧ b = .inl (.inl (S.faceMate p))

/-- The arcs of the upper sphere. -/
def TopStep (a b : S.Point) : Prop :=
  S.FaceChord a b ∨ S.TopLink a b ∨
    ∃ p, a = .inl (S.holeTop p) ∧ b = .inl (S.holeTop (S.holeMate p))

/-- The arcs of the lower sphere. -/
def BottomStep (a b : S.Point) : Prop :=
  S.FaceChord a b ∨ S.BottomLink a b ∨
    ∃ p, a = .inl (S.holeBottom p) ∧ b = .inl (S.holeBottom (S.holeMate p))

/-- Two gaps on the boundary of one region of the upper sphere cut along its curves. -/
def TopRegionStep (g g' : S.Gap) : Prop :=
  S.FaceStep g g' ∨ S.HoleStep g g' ∨ S.TopGlue g g'

/-- The regions of the upper sphere. -/
abbrev TopRegion : Type _ := Quotient (Relation.EqvGen.setoid S.TopRegionStep)

/-- The number of curves in the upper sphere. -/
noncomputable def numTop : ℕ :=
  classCount fun a b : S.TopPoint => S.TopStep (.inl a) (.inl b)

/-- The number of curves in the lower sphere. -/
noncomputable def numBottom : ℕ := classCount S.BottomStep

/-- A point that lies on the link or next to it: anything but an event. -/
def IsBoundaryPoint : S.Point → Prop
  | .inl (.inl (.inr _)) => False
  | _ => True

/-- An arc of either sphere, or the step between the two sides of an event. -/
def AnyStep (a b : S.Point) : Prop :=
  S.TopStep a b ∨ S.BottomStep a b ∨
    ∃ v, a = .inl (.inl (.inr v)) ∧ b = .inl (.inl (.inr (S.eventFlip v)))

/-- A point that hangs on the link. -/
def ReachesLink (a : S.Point) : Prop :=
  ∃ b, S.IsBoundaryPoint b ∧ Relation.EqvGen S.AnyStep a b

/-- The number of components: those that hang on the link counted as one, every other class of
arcs and events twice, once for each of its sides. -/
noncomputable def numComponents : ℕ :=
  2 * classCount (fun a b => S.AnyStep a b ∨ (S.ReachesLink a ∧ S.ReachesLink b)) - 1

/-- Curves in both spheres, less the chords in black faces and the components. For the state of
a surface this is at least the Euler characteristic of the surface cut along its arcs, less one. -/
noncomputable def excess : ℤ :=
  (S.numTop : ℤ) + S.numBottom - (Nat.card S.HoleItem / 2 : ℕ) - S.numComponents

/-- The number of endpoints and of sides of events; flips make it drop. -/
noncomputable def size : ℕ := Nat.card S.FaceItem

end State

end Canon.Flyping
