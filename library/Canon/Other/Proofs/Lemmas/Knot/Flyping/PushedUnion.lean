import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedSystem
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemOrientation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# The state and the pushed system side by side

Some arcs of a state are kept and the pushed system is drawn beside them: every point that comes
from a point of the state lies next to it, on a chosen side. The choice must go over to the mate
on the same side of the chord, keep its side across kept events, and at a kept end of a run be
the side of the run. Kept arcs pass no event with both sides on the curve.

## Main definitions

* `Canon.Flyping.Leaf.CopySide`: the choice of sides.
* `Canon.Flyping.Leaf.CopySide.union`: the kept arcs and the pushed system as one system.
-/

open Function

namespace Canon.Flyping

/-- Numbers a finite type in the order of an injective key. -/
noncomputable def rankEquiv {α : Type*} [Fintype α] (key : α → ℕ) (h : Injective key) :
    Fin (Fintype.card α) ≃ α :=
  let := LinearOrder.lift' key h
  (monoEquivOfFin α rfl).toEquiv

theorem key_rankEquiv_lt_iff {α : Type*} [Fintype α] (key : α → ℕ) (h : Injective key)
    (i j : Fin (Fintype.card α)) :
    key (rankEquiv key h i) < key (rankEquiv key h j) ↔ i < j := by
  let := LinearOrder.lift' key h
  exact (monoEquivOfFin α rfl).lt_iff_lt

namespace Leaf

open scoped Classical

variable {C : Type} {F : Frame C} {S : State F}

/-- A side for the copy of each face item: `true` after it, `false` before it. -/
structure CopySide (L : Leaf S) (keep : S.FaceItem → Bool) where
  /-- The side of the copy. -/
  side : S.FaceItem → Bool
  side_faceMate : ∀ p, side (S.faceMate p) = !side p
  isArcLabel : S.toArcSystem.IsArcLabel keep
  side_eventFlip : ∀ v, keep (.inr v) = true → side (.inr (S.eventFlip v)) = side (.inr v)
  side_runEnd : ∀ (k : C × Bool) (j : Fin (S.numEvents k.1)), keep (.inr ⟨k, j⟩) = true →
    L.IsRunEnd k.1 j → L.survivor k.1 j = k.2 →
    side (.inr ⟨k, j⟩) = decide (L.IsRunStart k.1 j)
  not_both : ∀ (k : C × Bool) (j : Fin (S.numEvents k.1)), keep (.inr ⟨k, j⟩) = true →
    ¬ (L.OnCurve k j ∧ L.OnCurve (Frame.flip k) j)

namespace CopySide

variable {L : Leaf S} {keep : S.FaceItem → Bool} (K : L.CopySide keep)
include K

theorem keep_flip (c : C) (b : Bool) (j : Fin (S.numEvents c)) :
    keep (.inr ⟨(c, b), j⟩) = keep (.inr ⟨(c, false), j⟩) := by
  cases b
  · rfl
  · exact K.isArcLabel.2 ⟨(c, false), j⟩

theorem not_becomesBand (c : C) (j : Fin (S.numEvents c))
    (hj : keep (.inr ⟨(c, false), j⟩) = true) : ¬ L.BecomesBand c := by
  rintro (hb | ⟨hr, he⟩)
  · have := S.numEvents_eq_zero c hb
    exact (Fin.elim0 (this ▸ j))
  · have hne : ∀ l : Fin (S.numEvents c), ¬ L.IsRunEnd c l := fun l hl => by
      have := L.mem_runEnds.2 hl
      simp [he] at this
    have hin : L.InRun c j.castSucc :=
      (L.inRun_iff_of_no_end c (Fin.zero_le _) fun l _ _ => hne l).2 hr
    refine K.not_both (c, false) j hj ?_
    have h := hne j
    simp only [IsRunEnd, not_not] at h
    by_contra hc
    have h1 : ¬ L.OnCurve (c, false) j := fun h' => hc ⟨h', h.1 h'⟩
    exact L.not_inRun_of_not_onCurve h1 (fun h' => h1 (h.2 h')) hin

variable (L keep) in
omit K in
/-- The endpoints on one edge: kept ones and those of the pushed system. -/
abbrev EdgeEnd (e : C × Bool) : Type :=
  {p : Fin (S.numEnds e) // keep (.inl ⟨e, p⟩) = true} ⊕ Fin (L.pushedMarks.numEnds e)

variable (L keep) in
omit K in
/-- The events on one vertical arc: kept ones and those of the pushed system. -/
abbrev ArcEvent (c : C) : Type :=
  {j : Fin (S.numEvents c) // keep (.inr ⟨(c, false), j⟩) = true} ⊕
    Fin (L.pushedMarks.numEvents c)

/-- The places on an edge: a kept endpoint in the middle of three, the copy beside it, a new
endpoint first or last. -/
noncomputable def endKey (e : C × Bool) : EdgeEnd L keep e → ℕ
  | .inl p => 3 * p.1 + 2
  | .inr i =>
    if h0 : (L.place e i : ℕ) = 0 then 0
    else if h1 : (L.place e i : ℕ) = S.numEnds e + 1 then 3 * S.numEnds e + 1
    else
      if K.side (.inl ⟨e, ⟨(L.place e i : ℕ) - 1, by
        have := (L.place e i).isLt; omega⟩⟩) then 3 * ((L.place e i : ℕ) - 1) + 1
      else 3 * ((L.place e i : ℕ) - 1) + 3

/-- The places on a vertical arc: a kept event in the middle of three, a pushed one on the side
of the copy, or in the run that starts at it. -/
noncomputable def eventKey (c : C) : ArcEvent L keep c → ℕ
  | .inl j => 3 * j.1 + 1
  | .inr i =>
    if L.IsRunEnd c (L.stayingEvent c i) ∨ K.side (.inr ⟨(c, false), L.stayingEvent c i⟩) = true
    then 3 * (L.stayingEvent c i : ℕ) + 2 else 3 * (L.stayingEvent c i : ℕ)

theorem endKey_injective (e : C × Bool) : Injective (K.endKey e) := by
  have hlt : ∀ i, (L.place e i : ℕ) < S.numEnds e + 2 := fun i => (L.place e i).isLt
  rintro (p | i) (q | i') h <;> simp only [endKey] at h
  · rw [Subtype.ext (Fin.ext (show (p.1 : ℕ) = q.1 by omega))]
  · have := hlt i'
    split_ifs at h <;> omega
  · have := hlt i
    split_ifs at h <;> omega
  · have := hlt i
    have := hlt i'
    refine congrArg Sum.inr (L.place_injective e (Fin.ext ?_))
    split_ifs at h <;> omega

theorem eventKey_injective (c : C) : Injective (K.eventKey c) := by
  rintro (p | i) (q | i') h <;> simp only [eventKey] at h
  · rw [Subtype.ext (Fin.ext (show (p.1 : ℕ) = q.1 by omega))]
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · refine congrArg Sum.inr (L.stayingEvent_injective c (Fin.ext ?_))
    split_ifs at h <;> omega

/-- The marks of the two systems side by side. -/
noncomputable def unionMarks : Marks F where
  band c := decide (L.BecomesBand c)
  numEnds e := Fintype.card (EdgeEnd L keep e)
  numEvents c := Fintype.card (ArcEvent L keep c)
  numEvents_eq_zero c hc := by
    have hb : L.BecomesBand c := of_decide_eq_true hc
    rw [Fintype.card_eq_zero_iff]
    refine ⟨Sum.rec (fun j => K.not_becomesBand c j.1 j.2 hb) fun i => Fin.elim0
      ((show L.pushedMarks.numEvents c = 0 from if_pos hb) ▸ i)⟩

/-- Which endpoint of the two systems an endpoint of the union is. -/
noncomputable def endEquiv (e : C × Bool) : Fin (K.unionMarks.numEnds e) ≃ EdgeEnd L keep e :=
  rankEquiv (K.endKey e) (K.endKey_injective e)

/-- Which event of the two systems an event of the union is. -/
noncomputable def eventEquiv (c : C) : Fin (K.unionMarks.numEvents c) ≃ ArcEvent L keep c :=
  rankEquiv (K.eventKey c) (K.eventKey_injective c)

omit K in
/-- The kept items. -/
abbrev Kept (keep : S.FaceItem → Bool) : Type := {p : S.FaceItem // keep p = true}

/-- Which point of the two systems a point of the union is. -/
noncomputable def part : K.unionMarks.FaceItem → Kept keep ⊕ L.pushedMarks.FaceItem
  | .inl ⟨e, i⟩ => Sum.map (fun p => ⟨.inl ⟨e, p.1⟩, p.2⟩) (fun i => .inl ⟨e, i⟩) (K.endEquiv e i)
  | .inr ⟨k, i⟩ => Sum.map (fun j => ⟨.inr ⟨k, j.1⟩, (K.keep_flip k.1 k.2 j.1).trans j.2⟩)
      (fun i => .inr ⟨k, i⟩) (K.eventEquiv k.1 i)

/-- The point of the union that a point of the two systems is. -/
noncomputable def ofPart : Kept keep ⊕ L.pushedMarks.FaceItem → K.unionMarks.FaceItem
  | .inl ⟨.inl ⟨e, p⟩, h⟩ => .inl ⟨e, (K.endEquiv e).symm (.inl ⟨p, h⟩)⟩
  | .inl ⟨.inr ⟨k, j⟩, h⟩ =>
    .inr ⟨k, (K.eventEquiv k.1).symm (.inl ⟨j, (K.keep_flip k.1 k.2 j).symm.trans h⟩)⟩
  | .inr (.inl ⟨e, i⟩) => .inl ⟨e, (K.endEquiv e).symm (.inr i)⟩
  | .inr (.inr ⟨k, i⟩) => .inr ⟨k, (K.eventEquiv k.1).symm (.inr i)⟩

/-- The points of the union are those of the two systems. -/
noncomputable def partEquiv : K.unionMarks.FaceItem ≃ Kept keep ⊕ L.pushedMarks.FaceItem where
  toFun := K.part
  invFun := K.ofPart
  left_inv := by
    rintro (⟨e, i⟩ | ⟨k, i⟩)
    · rcases h : K.endEquiv e i with p | i' <;>
        simp [part, ofPart, h, Equiv.symm_apply_eq]
    · rcases h : K.eventEquiv k.1 i with p | i' <;>
        simp [part, ofPart, h, Equiv.symm_apply_eq]
  right_inv := by
    rintro (⟨⟨e, p⟩ | ⟨k, j⟩, h⟩ | ⟨e, i⟩ | ⟨k, i⟩) <;> simp [part, ofPart]

/-- The corner of a point of the union is that of the point it is. -/
theorem faceCorner_part (x : K.unionMarks.FaceItem) :
    K.unionMarks.faceCorner x =
      Sum.elim (fun p => S.faceCorner p.1) L.pushedMarks.faceCorner (K.partEquiv x) := by
  rcases x with ⟨e, i⟩ | ⟨k, i⟩
  · rcases h : K.endEquiv e i with p | i' <;> simp [partEquiv, part, h, Marks.faceCorner]
  · rcases h : K.eventEquiv k.1 i with p | i' <;> simp [partEquiv, part, h, Marks.faceCorner]

variable [Finite C]

/-- The chords of the kept items and of the pushed system. -/
noncomputable def partMate : Equiv.Perm (Kept keep ⊕ L.pushedMarks.FaceItem) :=
  Equiv.sumCongr (S.faceMate.subtypePerm fun p => by rw [K.isArcLabel.1]) L.pushedMate

/-- **The kept arcs and the pushed system side by side.** -/
noncomputable def union : ArcSystem F where
  toMarks := K.unionMarks
  faceMate := K.partEquiv.symm.permCongr K.partMate
  faceMate_mate x := by
    rcases h : K.partEquiv x with p | y <;>
      simp [Equiv.permCongr_apply, partMate, h, S.faceMate_mate,
        show ∀ y, L.pushedMate (L.pushedMate y) = y from L.pushedSystem.faceMate_mate,
        Equiv.Perm.subtypePerm_apply, Equiv.symm_apply_eq]
  faceMate_ne x hx := by
    have hx' := congrArg K.partEquiv hx
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, partMate] at hx'
    rcases h : K.partEquiv x with p | y <;> simp [h] at hx'
    · exact S.faceMate_ne p.1 (congrArg Subtype.val hx')
    · exact L.pushedSystem.faceMate_ne y hx'
  faceMate_same x := by
    rw [faceCorner_part, faceCorner_part]
    rcases h : K.partEquiv x with p | y
    · simp [Equiv.permCongr_apply, partMate, h, Equiv.Perm.subtypePerm_apply]
      exact S.faceMate_same p.1
    · simp [Equiv.permCongr_apply, partMate, h]
      exact L.faceCorner_pushedMate y

end CopySide

end Leaf

end Canon.Flyping
