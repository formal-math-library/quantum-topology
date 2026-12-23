import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipSlots
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedColour

/-!
# The pushed upper sphere among the arcs off the curve

With an arc between the points of each join and of each cancelled pair, the arcs of the upper
sphere off the curve of a leaf carry every arc of the pushed upper sphere into one class.

## Main results

* `Canon.Flyping.Leaf.topTie_topImage`
-/

namespace Canon.Flyping.Leaf

open Relation

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

open Classical in
/-- The class of a point of the upper sphere off the curve, nothing for a point on it. -/
noncomputable def topClass (a : S.TopPoint) :
    Option (Quotient (EqvGen.setoid L.TopTie)) :=
  if h : L.Curve a then none else some (Quotient.mk _ ⟨a, h⟩)

variable {L}

theorem topClass_of_not {a : S.TopPoint} (h : ¬ L.Curve a) :
    L.topClass a = some (Quotient.mk _ ⟨a, h⟩) := dif_neg h

/-- Points off the curve with one class are tied. -/
theorem topTie_of_topClass_eq {a b : {a : S.TopPoint // ¬ L.Curve a}}
    (h : L.topClass a.1 = L.topClass b.1) : EqvGen L.TopTie a b := by
  rw [topClass_of_not a.2, topClass_of_not b.2, Option.some.injEq] at h
  exact Quotient.exact h

/-- An arc of the upper sphere stays in one class. -/
theorem topClass_step {a b : S.TopPoint} (h : S.TopStep (.inl a) (.inl b)) :
    L.topClass a = L.topClass b := by
  by_cases ha : L.Curve a
  · rw [topClass, topClass, dif_pos ha, dif_pos ((L.curve_step _ _ h).1 ha)]
  · have hb := mt (L.curve_step _ _ h).2 ha
    rw [topClass_of_not ha, topClass_of_not hb]
    exact congrArg some (Quotient.sound (.rel _ _ (.inl h)))

/-- The points of a join or of a cancelled pair are in one class. -/
theorem topClass_holePartner (q : S.HoleItem) :
    L.topClass (S.holeTop (L.holePartner q)) = L.topClass (S.holeTop q) := by
  by_cases hq : L.Curve (S.holeTop q)
  · have hq' : L.Curve (S.holeTop (L.holePartner q)) := not_not.1 fun h => by
      have := L.not_curve_holePartner h
      rw [L.holePartner_holePartner] at this
      exact this hq
    rw [topClass, topClass, dif_pos hq, dif_pos hq']
  · rw [topClass_of_not hq, topClass_of_not (L.not_curve_holePartner hq)]
    exact congrArg some (Quotient.sound (.symm _ _ (.rel _ _ (.inr ⟨q, rfl, rfl⟩))))

/-- A join stays in one class. -/
theorem topClass_partner (p : S.FaceItem) :
    L.topClass (.inl (L.partner p)) = L.topClass (.inl p) := by
  by_cases hp : ∃ r, L.Joined p r
  swap
  · rw [L.partner_of_not hp]
  obtain ⟨r, hr⟩ := hp
  rw [L.partner_eq hr]
  obtain ⟨v, w, rfl, rfl⟩ : ∃ v w, p = .inr v ∧ r = .inr w := by
    rcases hr with ⟨k, j, j', h, h', -⟩ | ⟨k, j, j', h, h', -⟩
    exacts [⟨_, _, h, h'⟩, ⟨_, _, h', h⟩]
  have := topClass_holePartner (L := L) (.inr v)
  rwa [L.holePartner_eq (.inr (.inr ⟨v, w, rfl, rfl, hr⟩))] at this

/-- The ends of a chord in a white face are in one class. -/
theorem topClass_faceMate (p : S.FaceItem) :
    L.topClass (.inl (S.faceMate p)) = L.topClass (.inl p) :=
  (topClass_step (.inl ⟨p, rfl, rfl⟩)).symm

/-- The ends of a chord in a black face are in one class. -/
theorem topClass_holeMate (q : S.HoleItem) :
    L.topClass (S.holeTop (S.holeMate q)) = L.topClass (S.holeTop q) :=
  (topClass_step (.inr (.inr ⟨q, rfl, rfl⟩))).symm

/-- A point of a black face of the pushed state has the image of its origin. -/
theorem topImage_holeTop (q : L.pushedMarks.HoleItem) :
    (L.topImage (L.pushedMarks.holeTop q)).1 = S.holeTop (L.holeOrigin q) := by
  rcases q with l | v <;> rfl

/-- A point that comes to a black face from a letter or from the under end is in the class of the
endpoint whose place follows its place. -/
theorem topClass_slot (e : C × Bool) (s : Fin (L.slots e).card)
    (hsp : (L.slot e s : ℕ) = S.numLetters e + 1 ∨
      (S.listLength e ≠ 0 ∧ (L.slot e s : ℕ) ≠ 0))
    (j : Fin (L.places e).card) (hj : (j : ℕ) + (L.slots e).card = (L.places e).card + s) :
    L.topClass (S.holeTop (L.slotOrigin (.inl ⟨e, s⟩))) =
      L.topClass (.inl (L.origin (.inl ⟨e, j⟩))) := by
  classical
  have hcount := L.card_places_above e s hsp
  set q := slotBound (S := S) e (L.slot e s) with hqdef
  have habove : ∀ t : Fin (L.places e).card, q < (L.place e t : ℕ) ↔ (j : ℕ) ≤ t := fun t => by
    rw [iff_le_of_upward (fun t : Fin (L.places e).card => q < (L.place e t : ℕ))
      (fun a b hab ha => ha.trans_le ((L.place_strictMono e).monotone hab)) t]
    have : (Finset.univ.filter fun t : Fin (L.places e).card => q < (L.place e t : ℕ)).card =
        (L.slots e).card - s := hcount
    have := s.isLt
    omega
  have hjq : q < (L.place e j : ℕ) := (habove j).2 le_rfl
  rcases L.slotOrigin_inl_cases e s with
    ⟨i, h0, -⟩ | ⟨i, h1, hi, -, -, ho⟩ | ⟨l, hlv, hoff, ho⟩
  · rcases hsp with h | h <;> omega
  · rw [hqdef, slotBound, if_pos h1] at hjq
    rcases L.origin_inl_cases e j with ⟨_, hp, -⟩ | ⟨i', -, hi', -, -, ho'⟩ | ⟨p, hp, -⟩
    · omega
    · rw [hi] at hi'
      cases hi'
      rw [ho, ho']
      rfl
    · omega
  have := l.isLt
  have hlist : S.listLength e ≠ 0 := (hsp.resolve_left (by omega)).1
  have hl := S.numLetters_of_ne hlist
  set b := if S.band e.1 then 1 else 0 with hb
  have hb1 : b ≤ 1 := by simp only [hb]; split_ifs <;> omega
  have hlen : S.listLength e = b + S.numEnds e := rfl
  let p : Fin (S.numEnds e) := ⟨l + 1 - b, by omega⟩
  have hpl : (p : ℕ) + b = l + 1 := by simp only [p]; omega
  have hp : ¬ L.Curve (.inl (.inl ⟨e, p⟩)) := by rwa [← L.curve_rung l p hpl]
  obtain ⟨t, ht⟩ := L.exists_place (e := e) (n := ⟨p + 1, by omega⟩) (.inr (.inr ⟨p, rfl, hp⟩))
  have hq : q = p := by
    rw [hqdef, slotBound, if_neg (by omega), hlv, ← hb]
  have hjt : (L.place e j : ℕ) ≤ (L.place e t : ℕ) :=
    (L.place_strictMono e).monotone ((habove t).1 (by rw [ht, hq]; simp))
  rw [ht] at hjt
  simp only at hjt
  have hto : S.TopStep (.inl (.inr ⟨e, l⟩)) (.inl (.inl (.inl ⟨e, p⟩))) := by
    refine .inr (.inl ?_)
    have := Marks.TopLink.rung (S := S.toMarks) ⟨e, l⟩ (show (l : ℕ) + 1 < S.listLength e by omega)
    rwa [S.listPoint_eq_endpoint e _ p (by simp only [← hb]; omega)] at this
  rw [ho]
  refine (topClass_step hto).trans ?_
  rcases L.origin_inl_cases e j with ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨p', hp', -, ho'⟩
  · omega
  · omega
  · obtain rfl : p' = p := Fin.ext (by omega)
    rw [ho']

/-- When the first point that comes to a black face on an edge is from the over end or from the
letter of an edge without list points, it is in the class of the first pushed point. -/
theorem topClass_first_special (e : C × Bool) (s : Fin (L.slots e).card) (hs : (s : ℕ) = 0)
    (h : (L.slot e s : ℕ) ≠ S.numLetters e + 1)
    (h' : (L.slot e s : ℕ) = 0 ∨ S.listLength e = 0) {a : L.pushedMarks.TopPoint}
    (ha : L.pushedMarks.firstPoint e = .inl a) :
    L.topClass (L.topImage a).1 = L.topClass (S.holeTop (L.slotOrigin (.inl ⟨e, s⟩))) := by
  obtain ⟨hnb, hcard⟩ := L.card_slots_of_special e s h h'
  have hlist : L.pushedMarks.listLength e = (L.places e).card := by
    simp [Marks.listLength, pushedMarks, hnb]
  obtain ⟨-, hnum⟩ := L.numCancel_spec e
  by_cases hP : (L.places e).card = 0
  · rw [Marks.firstPoint, dif_pos (hlist.trans hP)] at ha
    cases ha
    rw [L.pushedMarks.numLetters_of_zero (hlist.trans hP)] at hnum
    have hs' : s = ⟨0 + L.numCancel e, by omega⟩ := Fin.ext (by simp only; omega)
    rw [hs']
    rfl
  rw [L.pushedMarks.numLetters_of_ne (by omega), hlist] at hnum
  have hc : L.numCancel e = 2 := by omega
  rw [Marks.firstPoint, dif_neg (by omega), L.pushedMarks.listPoint_eq_endpoint e _
    (⟨0, by show 0 < (L.places e).card; omega⟩) (by simp [pushedMarks, hnb])] at ha
  cases ha
  let s1 : Fin (L.slots e).card := ⟨1, by omega⟩
  obtain rfl : s = ⟨0, Nat.lt_of_lt_of_eq (Nat.succ_pos _) hcard.symm⟩ := Fin.ext hs
  have hpair : L.holePartner (L.slotOrigin (.inl ⟨e, ⟨0, by omega⟩⟩)) =
      L.slotOrigin (.inl ⟨e, s1⟩) :=
    L.holePartner_eq (.inl ⟨e, hc, by omega, rfl, rfl⟩)
  rw [← topClass_holePartner (L.slotOrigin (.inl ⟨e, ⟨0, by omega⟩⟩)), hpair]
  have hlt : (L.slot e ⟨0, by omega⟩ : ℕ) < (L.slot e s1 : ℕ) :=
    L.slot_strictMono e (a := ⟨0, by omega⟩) (b := s1) (by simp [Fin.lt_def, s1])
  refine (topClass_slot e s1 ?_ ⟨0, by omega⟩ (by simp [s1]; omega)).symm
  by_contra hsp
  push Not at hsp
  have hl : S.listLength e = 0 := by
    by_contra hl
    have := hsp.2 hl
    omega
  have hn := S.numLetters_of_zero hl
  have := (L.slot e s1).isLt
  rcases L.slot_cases e ⟨0, by omega⟩ with ⟨-, -, -, hr, -⟩ | ⟨hlast, -⟩ | ⟨p, hp, -⟩
  · rcases L.slot_cases e s1 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨l, -, hoff⟩
    · omega
    · exact hsp.1 h1
    · exact hoff ((L.curve_letter_iff hl l).2 hr)
  · omega
  · omega

/-- Where a run leaves the over point the first pushed point is in the class of its first end. -/
theorem topClass_first_of_inRun (e : C × Bool) (hnb : ¬ L.BecomesBand e.1) (hr : L.InRun e.1 0)
    {j : Fin (S.numEvents e.1)} (hj : L.firstEnd e.1 = some j) {a : L.pushedMarks.TopPoint}
    (ha : L.pushedMarks.firstPoint e = .inl a) :
    L.topClass (L.topImage a).1 =
      L.topClass (.inl (.inr ⟨(e.1, L.survivor e.1 j), j⟩)) := by
  by_cases hσ : L.survivor e.1 j = e.2
  · obtain ⟨s, hs⟩ := L.exists_slot (e := e) (n := 0) (.inl ⟨rfl, j, hj, hr, hσ⟩)
    have hs0 : (s : ℕ) = 0 := by
      by_contra hne
      have h' : (L.slot e ⟨0, by omega⟩ : ℕ) < (L.slot e s : ℕ) :=
        L.slot_strictMono e (a := ⟨0, by omega⟩) (by simp [Fin.lt_def]; omega)
      simp [hs] at h'
    rw [topClass_first_special e s hs0 (by simp [hs]) (.inl (by simp [hs])) ha]
    rcases L.slotOrigin_inl_cases e s with ⟨i, -, hi, -, -, ho⟩ | ⟨_, h1, -⟩ | ⟨_, h1, -⟩
    · rw [hj] at hi
      cases hi
      rw [ho, hσ]
      rfl
    · simp [hs] at h1
    · simp [hs] at h1
  · have hσ' : L.survivor e.1 j = !e.2 := Bool.eq_not.2 hσ
    obtain ⟨t, ht⟩ := L.exists_place (e := e) (n := 0) (.inl ⟨rfl, j, hj, hr, hσ'⟩)
    have ht0 : (t : ℕ) = 0 := by
      by_contra hne
      have : (t : ℕ) < (L.places e).card := t.isLt
      have h' : (L.place e ⟨0, by omega⟩ : ℕ) < (L.place e t : ℕ) :=
        L.place_strictMono e (a := ⟨0, by omega⟩) (by simp [Fin.lt_def]; omega)
      simp [ht] at h'
    have hlist : L.pushedMarks.listLength e = L.pushedMarks.numEnds e := by
      simp [Marks.listLength, pushedMarks, hnb]
    have := t.isLt
    rw [Marks.firstPoint, dif_neg (by omega), L.pushedMarks.listPoint_eq_endpoint e _ t
      (by simp [pushedMarks, hnb, ht0])] at ha
    cases ha
    rcases L.origin_inl_cases e t with ⟨i, -, hi, -, -, ho⟩ | ⟨_, h1, -⟩ | ⟨_, h1, -⟩
    · rw [hj] at hi
      cases hi
      show L.topClass (.inl (L.origin (.inl ⟨e, t⟩))) = _
      rw [ho, hσ']
    · simp [ht] at h1
    · simp [ht] at h1

/-- Where no run leaves the over point of an open crossing the first pushed point is in the class
of the first point. -/
theorem topClass_first_of_not_inRun (e : C × Bool) (hb : S.band e.1 = false)
    (hr : ¬ L.InRun e.1 0) {a : L.pushedMarks.TopPoint}
    (ha : L.pushedMarks.firstPoint e = .inl a) {w : S.TopPoint}
    (hw : S.firstPoint e = .inl w) :
    L.topClass (L.topImage a).1 = L.topClass w := by
  have hnb : ¬ L.BecomesBand e.1 := fun h => hr (h.resolve_left (by simp [hb])).1
  have hlist : L.pushedMarks.listLength e = L.pushedMarks.numEnds e := by
    simp [Marks.listLength, pushedMarks, hnb]
  by_cases hm : S.numEnds e = 0
  · have hl : S.listLength e = 0 := by rw [S.listLength_open hb, hm]
    have hn := S.numLetters_of_zero hl
    rw [Marks.firstPoint, dif_pos hl] at hw
    cases hw
    have hoff := mt (L.curve_letter_iff hl ⟨0, by omega⟩).1 hr
    obtain ⟨s, hs⟩ := L.exists_slot (e := e) (n := ⟨1, by omega⟩) (.inr (.inr ⟨_, rfl, hoff⟩))
    have hs0 : (s : ℕ) = 0 := by
      by_contra hne
      have h' : (L.slot e ⟨0, by omega⟩ : ℕ) < (L.slot e s : ℕ) :=
        L.slot_strictMono e (a := ⟨0, by omega⟩) (by simp [Fin.lt_def]; omega)
      simp [hs] at h'
      rcases L.slot_cases e ⟨0, by omega⟩ with ⟨-, -, -, h, -⟩ | ⟨h, -⟩ | ⟨_, h, -⟩
      · exact hr h
      · simp [h'] at h
      · simp [h'] at h
    rw [topClass_first_special e s hs0 (by simp [hs, hn]) (.inr hl) ha]
    rcases L.slotOrigin_inl_cases e s with ⟨_, h1, -⟩ | ⟨_, h1, -⟩ | ⟨p, h1, -, ho⟩
    · simp [hs] at h1
    · simp [hs, hn] at h1
    · rw [ho]
      simp [hs] at h1
      rw [show p = ⟨0, by omega⟩ from Fin.ext h1]
      rfl
  · have hl : ¬ S.listLength e = 0 := by rw [S.listLength_open hb]; exact hm
    let p : Fin (S.numEnds e) := ⟨0, Nat.pos_of_ne_zero hm⟩
    rw [Marks.firstPoint, dif_neg hl, S.listPoint_eq_endpoint e _ p (by simp [p, hb])] at hw
    cases hw
    have hp : ¬ L.Curve (.inl (.inl ⟨e, p⟩)) := mt (L.curve_first_iff hb p rfl).1 hr
    obtain ⟨t, ht⟩ := L.exists_place (e := e) (n := ⟨1, by omega⟩) (.inr (.inr ⟨p, rfl, hp⟩))
    have := t.isLt
    have ht0 : (t : ℕ) = 0 := by
      by_contra hne
      have : (t : ℕ) < (L.places e).card := t.isLt
      have h' : (L.place e ⟨0, by omega⟩ : ℕ) < (L.place e t : ℕ) :=
        L.place_strictMono e (a := ⟨0, by omega⟩) (by simp [Fin.lt_def]; omega)
      simp [ht] at h'
      rcases L.place_cases e ⟨0, by omega⟩ with ⟨-, -, -, h, -⟩ | ⟨h, -⟩ | ⟨_, h, -⟩
      · exact hr h
      · simp [h'] at h
      · simp [h'] at h
    rw [Marks.firstPoint, dif_neg (by omega), L.pushedMarks.listPoint_eq_endpoint e _ t
      (by simp [pushedMarks, hnb, ht0])] at ha
    cases ha
    rcases L.origin_inl_cases e t with ⟨_, h1, -⟩ | ⟨_, h1, -⟩ | ⟨p', h1, -, ho⟩
    · simp [ht] at h1
    · simp [ht] at h1
      omega
    · show L.topClass (.inl (L.origin (.inl ⟨e, t⟩))) = _
      rw [ho]
      simp [ht] at h1
      rw [show p' = p from Fin.ext h1]

/-- The arcs over the crossings and along the edges of the pushed state stay in one class. -/
theorem topClass_topImage_link {a b : L.pushedMarks.TopPoint}
    (h : L.pushedMarks.TopLink (.inl a) (.inl b)) :
    L.topClass (L.topImage a).1 = L.topClass (L.topImage b).1 := by
  generalize hA : (Sum.inl a : L.pushedMarks.Point) = A at h
  generalize hB : (Sum.inl b : L.pushedMarks.Point) = B at h
  cases h with
  | rung l hl =>
    cases hA
    obtain ⟨e, i⟩ := l
    dsimp only at hl hB
    obtain ⟨-, hnum⟩ := L.numCancel_spec e
    have hn := L.pushedMarks.numLetters_of_ne (e := e) (by omega)
    have hlen : L.pushedMarks.listLength e =
        (if L.pushedMarks.band e.1 then 1 else 0) + L.pushedMarks.numEnds e := rfl
    let j : Fin (L.pushedMarks.numEnds e) :=
      ⟨(i : ℕ) + 1 - (if L.pushedMarks.band e.1 then 1 else 0), by
        split_ifs at hlen ⊢ <;> omega⟩
    rw [L.pushedMarks.listPoint_eq_endpoint e _ j (by simp only [j]; split_ifs <;> omega)] at hB
    cases hB
    let s : Fin (L.slots e).card := ⟨i + L.numCancel e, by have := i.isLt; omega⟩
    refine topClass_slot e s (L.slot_letter_cases e i (by omega) s rfl) j ?_
    have hP : L.pushedMarks.numEnds e = (L.places e).card := rfl
    have := i.isLt
    simp only [j, s]
    split_ifs at hlen ⊢ <;> omega
  | across c hc =>
    have hnb : ¬ L.BecomesBand c := by simpa [pushedMarks] using hc
    have hb : S.band c = false := Bool.eq_false_iff.2 fun hb => hnb (.inl hb)
    by_cases hr : L.InRun c 0
    · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 fun h => hnb (.inr ⟨hr, h⟩)
      obtain ⟨j, hj⟩ := L.exists_firstEnd (L.mem_runEnds.1 hl)
      exact (topClass_first_of_inRun (c, false) hnb hr hj hA.symm).trans
        (topClass_first_of_inRun (c, true) hnb hr hj hB.symm).symm
    · have key : ∀ x, ∃ w, S.firstPoint (c, x) = .inl w := fun x => by
        unfold Marks.firstPoint
        split_ifs
        · exact ⟨_, rfl⟩
        · unfold Marks.listPoint
          rw [dif_neg (by simp [hb])]
          exact ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := key false
      obtain ⟨w', hw'⟩ := key true
      refine (topClass_first_of_not_inRun (c, false) hb hr hA.symm hw).trans
        ((topClass_step (.inr (.inl ?_))).trans
          (topClass_first_of_not_inRun (c, true) hb hr hB.symm hw').symm)
      rw [← hw, ← hw']
      exact .across c hb

/-- **The pushed upper sphere.** Each arc of the pushed upper sphere has its ends in one class of
the arcs off the curve, the joins and the cancelled pairs. -/
theorem topTie_topImage [Finite C] {a b : L.pushedMarks.TopPoint}
    (h : L.pushed.TopStep (.inl a) (.inl b)) :
    EqvGen L.TopTie (L.topImage a) (L.topImage b) := by
  refine topTie_of_topClass_eq ?_
  rcases h with ⟨p, ha, hb⟩ | h | ⟨q, ha, hb⟩
  · cases ha
    cases hb
    exact (apply_isFirstReturn L.isFirstReturn_pushedMate
      (g := fun p : S.FaceItem => L.topClass (.inl p))
      (fun p => (topClass_partner _).trans (topClass_faceMate p)) p).symm
  · exact topClass_topImage_link h
  · cases ha
    cases hb
    refine (congrArg L.topClass (topImage_holeTop q)).trans (Eq.trans ?_
      (congrArg L.topClass (topImage_holeTop (L.pushedHoleMate q))).symm)
    exact (apply_isFirstReturn L.isFirstReturn_pushedHoleMate
      (g := fun q : S.HoleItem => L.topClass (S.holeTop q))
      (fun q => (topClass_holePartner _).trans (topClass_holeMate q)) q).symm

end Canon.Flyping.Leaf
