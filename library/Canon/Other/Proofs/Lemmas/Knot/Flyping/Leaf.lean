import Canon.Other.Proofs.Lemmas.Knot.Flyping.State
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Leaves and their runs

A leaf is a region of the upper sphere with one curve on its boundary. Pushing that curve across
the leaf deletes it and creates bands where the leaf lies on one side of a vertical arc. These
stretches are the runs: at the two ends of a run is the over point, the under point or an event
with one side on the curve, whose other side survives.
-/

namespace Canon.Flyping

variable {C : Type*} {F : Frame C}

/-- A leaf of a state: a set of gaps and a set of points of the upper sphere, closed under the
steps in the sphere, such that the gaps change membership exactly at the points of the set, no
point of a white face has the set on both sides, no
vertical arc of an open crossing has the set on both sides and that of a band has it on both
sides or on none. -/
structure Leaf (S : State F) where
  /-- The gaps of the leaf. -/
  Region : S.Gap → Prop
  /-- The points of its curve. -/
  Curve : S.TopPoint → Prop
  region_step : ∀ g g', S.TopRegionStep g g' → (Region g ↔ Region g')
  curve_step : ∀ p q, S.TopStep (.inl p) (.inl q) → (Curve p ↔ Curve q)
  curve_nonempty : ∃ a, Curve a
  face_iff : ∀ p, Curve (.inl p) ↔ ¬ (Region (S.faceBefore p) ↔ Region (S.faceAfter p))
  hole_iff : ∀ p, Curve (S.holeTop p) ↔ ¬ (Region (S.holeBefore p) ↔ Region (S.holeAfter p))
  face_apart : ∀ p, ¬ (Region (S.faceBefore p) ∧ Region (S.faceAfter p))
  not_both : ∀ c, S.band c = false → ∀ i,
    ¬ (Region (.corner (c, false) i) ∧ Region (.corner (c, true) i))
  band_iff : ∀ c, S.band c = true → ∀ i,
    (Region (.corner (c, false) i) ↔ Region (.corner (c, true) i))

namespace Leaf

open Classical

variable {S : State F} (L : Leaf S)

/-- The leaf lies on one side of the vertical arc of `c` at the height `i`. -/
def InRun (c : C) (i : Fin (S.numEvents c + 1)) : Prop :=
  ¬ (L.Region (.corner (c, false) i) ↔ L.Region (.corner (c, true) i))

/-- The white corner has the event on the curve. -/
def OnCurve (k : C × Bool) (j : Fin (S.numEvents k.1)) : Prop := L.Curve (.inl (.inr ⟨k, j⟩))

/-- The event ends a run: exactly one of its sides is on the curve. -/
def IsRunEnd (c : C) (j : Fin (S.numEvents c)) : Prop :=
  ¬ (L.OnCurve (c, false) j ↔ L.OnCurve (c, true) j)

/-- An event that ends a run is its lower end when the run continues toward the under point. -/
def IsRunStart (c : C) (j : Fin (S.numEvents c)) : Prop :=
  L.IsRunEnd c j ∧ L.InRun c j.succ

/-- An event that ends a run is its upper end when the run comes from the over point's side. -/
def IsRunStop (c : C) (j : Fin (S.numEvents c)) : Prop :=
  L.IsRunEnd c j ∧ L.InRun c j.castSucc

/-- The side of an end of a run that is off the curve. -/
noncomputable def survivor (c : C) (j : Fin (S.numEvents c)) : Bool :=
  decide (L.OnCurve (c, false) j)

theorem onCurve_iff (k : C × Bool) (j : Fin (S.numEvents k.1)) :
    L.OnCurve k j ↔ ¬ (L.Region (.corner k j.castSucc) ↔ L.Region (.corner k j.succ)) :=
  L.face_iff (.inr ⟨k, j⟩)

/-- Across an event the leaf keeps to one side unless the event ends a run. -/
theorem inRun_succ_iff (c : C) (j : Fin (S.numEvents c)) :
    L.InRun c j.succ ↔ ¬ (L.InRun c j.castSucc ↔ L.IsRunEnd c j) := by
  simp only [InRun, IsRunEnd, L.onCurve_iff (c, false) j, L.onCurve_iff (c, true) j]
  tauto

theorem not_isRunStart_and_isRunStop (c : C) (j : Fin (S.numEvents c)) :
    ¬ (L.IsRunStart c j ∧ L.IsRunStop c j) := fun ⟨⟨he, h⟩, _, h'⟩ => by
  rw [L.inRun_succ_iff] at h
  exact h (iff_of_true h' he)

/-- The events of a crossing that end runs, in order. -/
noncomputable def runEnds (c : C) : Finset (Fin (S.numEvents c)) :=
  Finset.univ.filter fun j => L.IsRunEnd c j

/-- The next end of a run after an event, if there is one. -/
noncomputable def nextEnd (c : C) (j : Fin (S.numEvents c)) :
    Option (Fin (S.numEvents c)) :=
  if h : ((L.runEnds c).filter fun i => j < i).Nonempty then
    some (((L.runEnds c).filter fun i => j < i).min' h)
  else none

/-- The first end of a run on a vertical arc, if there is one. -/
noncomputable def firstEnd (c : C) : Option (Fin (S.numEvents c)) :=
  if h : (L.runEnds c).Nonempty then some ((L.runEnds c).min' h) else none

/-- The last end of a run on a vertical arc, if there is one. -/
noncomputable def lastEnd (c : C) : Option (Fin (S.numEvents c)) :=
  if h : (L.runEnds c).Nonempty then some ((L.runEnds c).max' h) else none

/-- A crossing becomes a band when it is one, or when a run takes up the whole vertical arc. -/
def BecomesBand (c : C) : Prop :=
  S.band c = true ∨ L.InRun c 0 ∧ L.runEnds c = ∅

/-- An event is one of the pushed system when it is off the curve, or when it starts a run
between two events whose survivors are on opposite sides. -/
def StaysEvent (c : C) (j : Fin (S.numEvents c)) : Prop :=
  (¬ L.OnCurve (c, false) j ∧ ¬ L.OnCurve (c, true) j) ∨
    (L.IsRunStart c j ∧ ∃ j', L.nextEnd c j = some j' ∧ L.survivor c j ≠ L.survivor c j')

/-- An endpoint appears at the over end of the edge `e`: the run from the over point of its
crossing stops at an event whose survivor is in the white corner next to that end. -/
def HasFront (e : C × Bool) : Prop :=
  ∃ j, L.firstEnd e.1 = some j ∧ L.InRun e.1 0 ∧ L.survivor e.1 j = !e.2

/-- An endpoint appears at the under end of the edge `e`: the run to the under point of its
crossing starts at an event whose survivor is in the white corner of that end. -/
def HasBack (e : C × Bool) : Prop :=
  ∃ j, L.lastEnd (F.under e).1 = some j ∧ L.InRun (F.under e).1 (Fin.last _) ∧
    L.survivor (F.under e).1 j = (F.under e).2

/-- The places of the endpoints of the pushed system on an edge: `0` for a new one at the over
end, `i + 1` for a kept endpoint `i`, the last place for a new one at the under end. -/
noncomputable def places (e : C × Bool) : Finset (Fin (S.numEnds e + 2)) :=
  Finset.univ.filter fun i =>
    ((i : ℕ) = 0 ∧ L.HasFront e) ∨ ((i : ℕ) = S.numEnds e + 1 ∧ L.HasBack e) ∨
      ∃ p : Fin (S.numEnds e), (i : ℕ) = p + 1 ∧ ¬ L.Curve (.inl (.inl ⟨e, p⟩))

/-- The events of a crossing that stay in the pushed system. -/
noncomputable def stayingEvents (c : C) : Finset (Fin (S.numEvents c)) :=
  Finset.univ.filter fun j => L.StaysEvent c j

/-- The marks of the pushed system. -/
noncomputable def pushedMarks : Marks F where
  band c := decide (L.BecomesBand c)
  numEnds e := (L.places e).card
  numEvents c := if L.BecomesBand c then 0 else (L.stayingEvents c).card
  numEvents_eq_zero c h := if_pos (by simpa using h)

end Leaf

end Canon.Flyping
