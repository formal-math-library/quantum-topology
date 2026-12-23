import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedSystem

/-!
# The points of black faces along an edge after a push

Along an edge the pushed state has, in this order, a side of an event brought in at the over end,
the letters off the curve, and a side brought in at the under end. These are as many as the new
letters or two more; in the second case the first two cancel.

## Main results

* `Canon.Flyping.Leaf.card_slots`
-/

namespace Canon.Flyping

open Classical

/-- The points among a first place, `n` places and a last place. -/
theorem card_filter_places (n : ℕ) (A B : Prop) (P : Fin n → Prop) :
    ((Finset.univ : Finset (Fin (n + 2))).filter fun i : Fin (n + 2) =>
      ((i : ℕ) = 0 ∧ A) ∨ ((i : ℕ) = n + 1 ∧ B) ∨ ∃ p : Fin n, (i : ℕ) = p + 1 ∧ P p).card =
      (if A then 1 else 0) + (Finset.univ.filter P).card + (if B then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.card_filter]
  have h0 : ((((0 : Fin (n + 2)) : ℕ) = 0 ∧ A) ∨ (((0 : Fin (n + 2)) : ℕ) = n + 1 ∧ B) ∨
      ∃ p : Fin n, ((0 : Fin (n + 2)) : ℕ) = p + 1 ∧ P p) ↔ A := by simp
  have h2 : ((((Fin.last n).succ : Fin (n + 2)) : ℕ) = 0 ∧ A) ∨
      ((((Fin.last n).succ : Fin (n + 2)) : ℕ) = n + 1 ∧ B) ∨
      (∃ p : Fin n, (((Fin.last n).succ : Fin (n + 2)) : ℕ) = p + 1 ∧ P p) ↔ B := by
    simp
    intro p hp
    have := p.isLt
    omega
  have h1 : ∀ q : Fin n, ((((q.castSucc.succ : Fin (n + 2)) : ℕ) = 0 ∧ A) ∨
      (((q.castSucc.succ : Fin (n + 2)) : ℕ) = n + 1 ∧ B) ∨
      ∃ p : Fin n, ((q.castSucc.succ : Fin (n + 2)) : ℕ) = p + 1 ∧ P p) ↔ P q := fun q => by
    have := q.isLt
    refine ⟨?_, fun h => .inr (.inr ⟨q, by simp, h⟩)⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨p, h, hp⟩)
    · simp at h
    · simp at h; omega
    · simp at h
      rwa [Fin.ext h]
  simp only [h0, h1, h2]
  omega

namespace Leaf

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

/-- An item of a black face appears at the over end of the edge `e`: the run from the over point
stops at an event whose side off the curve is in the black corner of that end. -/
def HasHoleFront (e : C × Bool) : Prop :=
  ∃ j, L.firstEnd e.1 = some j ∧ L.InRun e.1 0 ∧ L.survivor e.1 j = e.2

/-- The places of the points of black faces that come to an edge: `0` for one at the over end,
`i + 1` for a letter `i` off the curve, the last place for one at the under end. -/
noncomputable def slots (e : C × Bool) : Finset (Fin (S.numLetters e + 2)) :=
  Finset.univ.filter fun i =>
    ((i : ℕ) = 0 ∧ L.HasHoleFront e) ∨ ((i : ℕ) = S.numLetters e + 1 ∧ L.HasBack e) ∨
      ∃ p : Fin (S.numLetters e), (i : ℕ) = p + 1 ∧ ¬ L.Curve (.inr ⟨e, p⟩)

/-- Over an open crossing the first gaps on the white sides are in the corners across. -/
theorem region_whiteSide_zero (e : C × Bool) :
    L.Region (.whiteSide e 0) ↔ L.Region (.corner (Frame.flip e) 0) := by
  have h := L.region_step _ _ (.inl (.inl (.over (Frame.flip e))))
  obtain ⟨c, _ | _⟩ := e <;> exact h

theorem region_blackSide_zero (e : C × Bool) :
    L.Region (.blackSide e 0) ↔ L.Region (.corner e 0) :=
  (L.region_step _ _ (.inr (.inl (.inl (.over e))))).symm

theorem inRun_iff_of_side (e : C × Bool) :
    L.InRun e.1 0 ↔ ¬ (L.Region (.corner (Frame.flip e) 0) ↔ L.Region (.corner e 0)) := by
  obtain ⟨c, _ | _⟩ := e <;> simp [InRun, Frame.flip_apply] <;> tauto

/-- The first endpoint of an edge at an open crossing is on the curve when a run leaves the over
point. -/
theorem curve_first_iff {e : C × Bool} (hb : S.band e.1 = false) (p : Fin (S.numEnds e))
    (hp : (p : ℕ) = 0) : L.Curve (.inl (.inl ⟨e, p⟩)) ↔ L.InRun e.1 0 := by
  have hn := p.isLt
  have hl : S.listLength e ≠ 0 := by simp [Marks.listLength, hb]; omega
  have hl' : S.numLetters e = S.numEnds e - 1 := by
    simp [Marks.numLetters, Marks.listLength, hb]; omega
  have hg := L.region_step _ _ (.inr (.inr (.rung e (0 : Fin (S.numLetters e + 1))
    p.succ hl (by simp [hb, hp]))))
  rw [L.face_iff, L.inRun_iff_of_side, ← L.region_whiteSide_zero, ← L.region_blackSide_zero, hg]
  have h0 : p.castSucc = 0 := Fin.ext hp
  simp only [Marks.faceBefore, Marks.faceAfter, h0]
  tauto

/-- The letter of an edge without points is on the curve when a run leaves the over point. -/
theorem curve_letter_iff {e : C × Bool} (h : S.listLength e = 0) (l : Fin (S.numLetters e)) :
    L.Curve (.inr ⟨e, l⟩) ↔ L.InRun e.1 0 := by
  have hm : S.numEnds e = 0 := by simp [Marks.listLength] at h; omega
  have hl : S.numLetters e = 1 := by simp [Marks.numLetters, h]
  have h1 : (Fin.last (S.numEnds e)) = 0 := Fin.ext hm
  have hg := L.region_step _ _ (.inr (.inr (.last e)))
  rw [h1] at hg
  have hb : l.castSucc = 0 := Fin.ext (by have := l.isLt; simp; omega)
  have ha : l.succ = Fin.last _ := Fin.ext (by have := l.isLt; simp; omega)
  have hh := L.hole_iff (.inl ⟨e, l⟩)
  simp only [Marks.holeTop, Marks.holeBefore, Marks.holeAfter, Sum.elim_inl, hb, ha] at hh
  rw [hh, hg, L.region_whiteSide_zero, L.region_blackSide_zero, L.inRun_iff_of_side]
  tauto

/-- A letter before a point of its list goes with it. -/
theorem curve_rung {e : C × Bool} (l : Fin (S.numLetters e)) (p : Fin (S.numEnds e))
    (h : (p : ℕ) + (if S.band e.1 then 1 else 0) = l + 1) :
    L.Curve (.inr ⟨e, l⟩) ↔ L.Curve (.inl (.inl ⟨e, p⟩)) := by
  have hlt : (l : ℕ) + 1 < S.listLength e := by
    have := p.isLt
    simp only [Marks.listLength]
    split_ifs at h ⊢ <;> omega
  refine L.curve_step _ _ (.inr (.inl ?_))
  convert Marks.TopLink.rung (S := S.toMarks) ⟨e, l⟩ hlt using 1
  unfold Marks.listPoint
  rcases Bool.eq_false_or_eq_true (S.band e.1) with hb | hb
  · rw [dif_pos hb, dif_neg (by simp)]
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext (by simp [hb] at h ⊢; omega)
  · rw [dif_neg (by simp [hb])]
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext (by simp [hb] at h ⊢; omega)

/-- The letters off the curve are as many as the endpoints off it, less the first endpoint of a
list that starts with it. -/
theorem card_letters_off {e : C × Bool} (h : S.listLength e ≠ 0) :
    (Finset.univ.filter fun l : Fin (S.numLetters e) => ¬ L.Curve (.inr ⟨e, l⟩)).card +
        (if S.band e.1 = false ∧ ¬ L.InRun e.1 0 then 1 else 0) =
      (Finset.univ.filter fun p : Fin (S.numEnds e) => ¬ L.Curve (.inl (.inl ⟨e, p⟩))).card := by
  have hl : S.numLetters e = S.listLength e - 1 := if_neg h
  rcases Bool.eq_false_or_eq_true (S.band e.1) with hb | hb
  · have hn : S.numLetters e = S.numEnds e := by
      simp [hl, Marks.listLength, hb]
    rw [if_neg (by simp [hb]), add_zero]
    refine Finset.card_equiv (finCongr hn) fun l => ?_
    simp [L.curve_rung l (finCongr hn l) (by simp [hb])]
  · have hn : S.numEnds e = S.numLetters e + 1 := by
      simp [Marks.listLength, hb] at h hl
      omega
    rw [← Finset.card_map (finCongr hn).toEmbedding
      (s := Finset.univ.filter fun p : Fin (S.numEnds e) => _)]
    have hmap : (Finset.univ.filter fun p : Fin (S.numEnds e) =>
        ¬ L.Curve (.inl (.inl ⟨e, p⟩))).map (finCongr hn).toEmbedding =
        Finset.univ.filter fun p : Fin (S.numLetters e + 1) =>
          ¬ L.Curve (.inl (.inl ⟨e, (finCongr hn).symm p⟩)) := by
      ext p
      simp [Finset.mem_map_equiv]
    rw [hmap, Fin.card_filter_univ_succ', add_comm]
    congr 1
    · exact if_congr (by
        rw [L.curve_first_iff hb ((finCongr hn).symm 0) (by simp)]
        simp [hb]) rfl rfl
    · refine congrArg Finset.card (Finset.filter_congr fun l _ => not_congr (L.curve_rung l _ ?_))
      simp [hb]

/-- The points of black faces that come to an edge are as many as its new letters or two
more. -/
theorem card_slots (e : C × Bool) :
    (L.slots e).card = L.pushedMarks.numLetters e ∨
      (L.slots e).card = L.pushedMarks.numLetters e + 2 := by
  have hslots : (L.slots e).card = (if L.HasHoleFront e then 1 else 0) +
      (Finset.univ.filter fun l : Fin (S.numLetters e) => ¬ L.Curve (.inr ⟨e, l⟩)).card +
      (if L.HasBack e then 1 else 0) := by
    rw [slots]
    convert card_filter_places (S.numLetters e) (L.HasHoleFront e) (L.HasBack e)
      (fun l => ¬ L.Curve (.inr ⟨e, l⟩))
  have hplaces : L.pushedMarks.numEnds e = (if L.HasFront e then 1 else 0) +
      (Finset.univ.filter fun p : Fin (S.numEnds e) => ¬ L.Curve (.inl (.inl ⟨e, p⟩))).card +
      (if L.HasBack e then 1 else 0) := by
    show (L.places e).card = _
    rw [places]
    convert card_filter_places (S.numEnds e) (L.HasFront e) (L.HasBack e)
      (fun p => ¬ L.Curve (.inl (.inl ⟨e, p⟩)))
  have hband : L.pushedMarks.band e.1 = decide (L.BecomesBand e.1) := rfl
  have hfr : L.HasFront e → L.InRun e.1 0 := fun ⟨_, _, h, _⟩ => h
  have hhf : L.HasHoleFront e → L.InRun e.1 0 := fun ⟨_, _, h, _⟩ => h
  have hbno : L.BecomesBand e.1 → ¬ L.HasFront e ∧ ¬ L.HasHoleFront e := fun hb =>
    ⟨fun ⟨j, hj, _⟩ => (L.not_isRunEnd_of_becomesBand hb j).1 (L.firstEnd_spec hj).1,
      fun ⟨j, hj, _⟩ => (L.not_isRunEnd_of_becomesBand hb j).1 (L.firstEnd_spec hj).1⟩
  -- at an open crossing a run from the over point ends in one of three ways
  have hone : S.band e.1 = false → (if L.BecomesBand e.1 then 1 else 0) +
      (if L.HasFront e then 1 else 0) + (if L.HasHoleFront e then 1 else 0) =
        if L.InRun e.1 0 then 1 else 0 := by
    intro hb
    by_cases hr : L.InRun e.1 0
    swap
    · rw [if_neg fun h => hr (h.resolve_left (by simp [hb])).1, if_neg (mt hfr hr),
        if_neg (mt hhf hr), if_neg hr]
    by_cases hB : L.BecomesBand e.1
    · rw [if_pos hB, if_neg (hbno hB).1, if_neg (hbno hB).2, if_pos hr]
    obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 fun h => hB (.inr ⟨hr, h⟩)
    obtain ⟨j, hj⟩ := L.exists_firstEnd (L.mem_runEnds.1 hl)
    have hf : L.HasFront e ↔ L.survivor e.1 j = !e.2 :=
      ⟨fun ⟨i, hi, _, h⟩ => by rw [hj] at hi; cases hi; exact h, fun h => ⟨j, hj, hr, h⟩⟩
    have hh : L.HasHoleFront e ↔ L.survivor e.1 j = e.2 :=
      ⟨fun ⟨i, hi, _, h⟩ => by rw [hj] at hi; cases hi; exact h, fun h => ⟨j, hj, hr, h⟩⟩
    simp only [hB, hr, hf, hh]
    cases L.survivor e.1 j <;> cases e.2 <;> simp
  have hnum : L.pushedMarks.numLetters e =
      if (if L.BecomesBand e.1 then 1 else 0) + L.pushedMarks.numEnds e = 0 then 1
      else (if L.BecomesBand e.1 then 1 else 0) + L.pushedMarks.numEnds e - 1 := by
    simp only [Marks.numLetters, Marks.listLength, hband, decide_eq_true_eq]
  have hK : (Finset.univ.filter fun l : Fin (S.numLetters e) => ¬ L.Curve (.inr ⟨e, l⟩)).card +
        (if S.band e.1 = false ∧ ¬ L.InRun e.1 0 then 1 else 0) =
      (Finset.univ.filter fun p : Fin (S.numEnds e) => ¬ L.Curve (.inl (.inl ⟨e, p⟩))).card +
        (if S.listLength e = 0 then (if L.InRun e.1 0 then 0 else 2) else 0) := by
    rcases eq_or_ne (S.listLength e) 0 with h0 | h0
    · have hm : S.numEnds e = 0 := by simp [Marks.listLength] at h0; omega
      have hb : S.band e.1 = false := by
        by_contra h
        simp [Marks.listLength, h] at h0
      have : IsEmpty (Fin (S.numEnds e)) := by rw [hm]; infer_instance
      have hp : (Finset.univ.filter fun p : Fin (S.numEnds e) =>
          ¬ L.Curve (.inl (.inl ⟨e, p⟩))).card = 0 :=
        Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
      rw [hp, if_pos h0]
      by_cases hr : L.InRun e.1 0
      · rw [Finset.filter_eq_empty_iff.2 fun l _ =>
          not_not.2 ((L.curve_letter_iff h0 l).2 hr), if_pos hr, if_neg (by simp [hr])]
        rfl
      · rw [Finset.filter_true_of_mem fun l _ => mt (L.curve_letter_iff h0 l).1 hr, if_neg hr,
          if_pos ⟨hb, hr⟩, Finset.card_univ, Fintype.card_fin,
          show S.numLetters e = 1 from if_pos h0]
    · rw [if_neg h0, add_zero]
      exact L.card_letters_off h0
  rw [hslots, hnum, hplaces]
  rcases Bool.eq_false_or_eq_true (S.band e.1) with hb | hb
  · obtain ⟨hf, hh⟩ := hbno (.inl hb)
    rw [if_neg (by simp [hb]), if_neg (show S.listLength e ≠ 0 by simp [Marks.listLength, hb])]
      at hK
    have hB : L.BecomesBand e.1 := .inl hb
    rw [if_neg hf, if_neg hh, if_pos hB]
    split_ifs <;> first | omega | contradiction
  · have h1 := hone hb
    have h2 : S.listLength e = 0 → (Finset.univ.filter fun p : Fin (S.numEnds e) =>
        ¬ L.Curve (.inl (.inl ⟨e, p⟩))).card = 0 := fun h0 => by
      have hm : S.numEnds e = 0 := by simp [Marks.listLength] at h0; omega
      have : IsEmpty (Fin (S.numEnds e)) := by rw [hm]; infer_instance
      simp
    simp only [hb, true_and] at hK
    generalize (if L.BecomesBand e.1 then 1 else 0) = B at *
    generalize (if L.HasFront e then 1 else 0) = Ff at *
    generalize (if L.HasHoleFront e then 1 else 0) = Hf at *
    generalize (if L.HasBack e then 1 else 0) = Bk at *
    generalize (Finset.univ.filter fun l : Fin (S.numLetters e) =>
      ¬ L.Curve (.inr ⟨e, l⟩)).card = K at *
    generalize (Finset.univ.filter fun p : Fin (S.numEnds e) =>
      ¬ L.Curve (.inl (.inl ⟨e, p⟩))).card = P at *
    by_cases hr : L.InRun e.1 0 <;> by_cases h0 : S.listLength e = 0 <;>
      simp only [hr, h0, not_true_eq_false, not_false_eq_true, if_true, if_false, forall_const]
        at h1 h2 hK <;> split_ifs <;> omega

end Leaf

end Canon.Flyping
