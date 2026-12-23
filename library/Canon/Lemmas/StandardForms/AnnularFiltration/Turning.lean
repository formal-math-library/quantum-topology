/-
The signs with which the path of an annular code meets a circle of a state.
-/
import Canon.Lemmas.Diagram.AnnularWeight

/-!
# The signs with which the path meets a circle

The outside of a circle of a state is given by a Boolean on the sides of the arcs: it is constant
on the regions and changes exactly across the arcs of the circle.

* `StandardForms.AnnularFiltration.outside_eq_odd`: from which side the path meets a circle.
* `StandardForms.AnnularFiltration.sum_meeting_signs`: if the path passes outside at its last
  meeting with the piece of the circle, then its signs at the meetings with the circle, `-1` where
  it comes from outside and `1` where it comes from inside, add up to one when the circle is
  essential and to zero otherwise.
-/

open Diagram

namespace StandardForms.AnnularFiltration

/-- The alternating sum that ends with `1` at the largest element of a finite set of numbers is
one if the set has oddly many elements and zero otherwise. -/
theorem sum_neg_one_pow_card_above (S : Finset ℕ) :
    ∑ i ∈ S, (-1 : ℤ) ^ (S.filter (i < ·)).card = if Odd S.card then 1 else 0 := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have hnot : a ∉ S := fun h => lt_irrefl _ (ha a h)
    have h1 : (insert a S).filter (a < ·) = S := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a), Finset.filter_true_of_mem ha]
    have h2 : ∀ i ∈ S, (insert a S).filter (i < ·) = S.filter (i < ·) := fun i hi => by
      rw [Finset.filter_insert, if_neg (ha i hi).not_gt]
    rw [Finset.sum_insert hnot, h1, Finset.sum_congr rfl fun i hi => by rw [h2 i hi], ih,
      Finset.card_insert_of_notMem hnot]
    rcases Nat.even_or_odd S.card with he | ho
    · rw [he.neg_one_pow, if_neg (Nat.not_odd_iff_even.2 he), if_pos he.add_one, add_zero]
    · rw [ho.neg_one_pow, if_pos ho, if_neg (Nat.not_odd_iff_even.2 ho.add_one)]
      norm_num

variable (A : AnnularPD) (s : A.toPD.State) (C : A.toPD.Circle s)

/-- **From which side the path meets a circle.**  Let `χ` tell the sides outside the circle, and let
the path pass outside at its last meeting with the piece of the circle.  Then the path reaches the
circle from outside exactly when it meets it oddly often afterwards. -/
theorem outside_eq_odd {χ : A.toPD.Side → Bool}
    (hsame : ∀ a b, A.toPD.SameFace a b → χ a = χ b)
    (hother : ∀ a, χ (A.toPD.otherSide a) =
      if A.toPD.circleOf s (A.toPD.sideEdge a) = C then !χ a else χ a)
    (hlast : ∀ i l : Fin A.gamma.length, A.meetingCircle s i = C →
      A.toPD.SamePiece (A.gamma.get i) (A.gamma.get l) →
      (∀ j, l < j → ¬ A.toPD.SamePiece (A.gamma.get l) (A.gamma.get j)) →
        χ (A.toPD.otherSide (A.gamma.get l)) = true)
    {i : Fin A.gamma.length} (hiC : A.meetingCircle s i = C) :
    χ (A.gamma.get i) = decide (Odd (((Finset.univ.filter fun j => A.meetingCircle s j = C).map
      Fin.valEmbedding).filter ((i : ℕ) < ·)).card) := by
  set S₀ := Finset.univ.filter fun i => A.meetingCircle s i = C with hS₀
  -- the last meeting with the piece of the circle
  obtain ⟨l, hl, hmax⟩ := (Finset.univ.filter fun j : Fin A.gamma.length =>
    A.sidePiece (A.gamma.get j) = A.sidePiece (A.gamma.get i)).exists_max_image id
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  have hlp := (Finset.mem_filter.1 hl).2
  have hil : i ≤ l := hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
  have hout := hlast i l hiC ((A.samePiece_iff _ _).2 hlp.symm) fun j hj h =>
    absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j,
      ((A.samePiece_iff _ _).1 h).symm.trans hlp⟩)) (not_le.2 hj)
  set W := A.faceWalk s (A.gamma.get i) with hW
  have hh : ∀ j : Fin A.gamma.length, W.h j = A.gamma.get j := fun j => by
    simp [hW, AnnularPD.faceWalk]
  have hcirc : ∀ j : Fin A.gamma.length, W.circ (W.h j) = A.meetingCircle s j :=
    A.circ_faceWalk s _
  set f : A.toPD.Side → ZMod 2 := fun a => if χ a then 1 else 0 with hf
  have hfother : ∀ a, f (W.other a) = f a + if W.circ a = C then 1 else 0 := by
    intro a
    show (if χ (A.toPD.otherSide a) then (1 : ZMod 2) else 0) = (if χ a then 1 else 0) +
      if A.toPD.circleOf s (A.toPD.sideEdge a) = C then 1 else 0
    rw [hother]
    split_ifs <;> simp_all
    all_goals rfl
  have hadd := W.eq_add_sum_hit (fun a b h => by simp only [hf, hsame a b h]) hfother
    (Fin.le_def.1 hil) l.isLt (by rw [hh, hh]; exact hlp.symm)
  -- the meetings with the circle from `i` on
  have hcount : (Finset.Ico (i : ℕ) (l + 1)).filter (fun t => W.circ (W.h t) = C) =
      insert (i : ℕ) ((S₀.map Fin.valEmbedding).filter ((i : ℕ) < ·)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_map, hS₀,
      Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have ht : t < A.gamma.length := by omega
      rcases h1.eq_or_lt with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨⟨t, ht⟩, (hcirc ⟨t, ht⟩).symm.trans h3, rfl⟩, h1⟩
    · rintro (rfl | ⟨⟨j, hj, rfl⟩, h1⟩)
      · exact ⟨⟨le_rfl, Nat.lt_succ_of_le (Fin.le_def.1 hil)⟩, (hcirc i).trans hiC⟩
      · have hjl : j ≤ l := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, by
          have h := W.piece_of_circ _ _ ((hcirc j).trans (hj.trans ((hcirc i).trans hiC).symm))
          rw [hh, hh] at h
          exact h⟩)
        exact ⟨⟨h1.le, Nat.lt_succ_of_le (Fin.le_def.1 hjl)⟩, (hcirc j).trans hj⟩
  have hsum : (∑ t ∈ Finset.Ico (i : ℕ) l,
      (if W.piece (W.h t) = W.piece (W.h i) then W.hit C t else 0)) + W.hit C l =
        ((insert (i : ℕ) ((S₀.map Fin.valEmbedding).filter ((i : ℕ) < ·))).card : ZMod 2) := by
    rw [← hcount, Finset.natCast_card_filter, Finset.sum_Ico_succ_top (Fin.le_def.1 hil)]
    refine congrArg (· + _) (Finset.sum_congr rfl fun t _ => ?_)
    by_cases h : W.circ (W.h t) = C
    · rw [if_pos (W.piece_of_circ _ _ (h.trans ((hcirc i).trans hiC).symm))]
      rfl
    · simp [FaceWalk.hit, h]
  have hend := hfother (W.h l)
  rw [hadd, add_assoc] at hend
  have hend' := hend.trans (congrArg (f (W.h i) + ·) hsum)
  rw [Finset.card_insert_of_notMem (by simp), hh, hh] at hend'
  have hone : f (W.other (A.gamma.get l)) = 1 := if_pos hout
  rw [hone] at hend'
  rcases Nat.even_or_odd ((S₀.map Fin.valEmbedding).filter ((i : ℕ) < ·)).card with he | ho
  · have key : ∀ b : Bool, (1 : ZMod 2) = (if b then 1 else 0) + (0 + 1) → b = false := by decide
    rw [Nat.cast_succ, ZMod.natCast_eq_zero_iff_even.2 he] at hend'
    rw [key _ hend', decide_eq_false (Nat.not_odd_iff_even.2 he)]
  · have key : ∀ b : Bool, (1 : ZMod 2) = (if b then 1 else 0) + (1 + 1) → b = true := by decide
    rw [Nat.cast_succ, ZMod.natCast_eq_one_iff_odd.2 ho] at hend'
    rw [key _ hend', decide_eq_true ho]

/-- **The signs of the meetings with a circle.**  Let `χ` tell the sides outside the circle.  If the
path passes outside at its last meeting with the piece of the circle, the signs add up to one for an
essential circle and to zero for a trivial one. -/
theorem sum_meeting_signs {χ : A.toPD.Side → Bool}
    (hsame : ∀ a b, A.toPD.SameFace a b → χ a = χ b)
    (hother : ∀ a, χ (A.toPD.otherSide a) =
      if A.toPD.circleOf s (A.toPD.sideEdge a) = C then !χ a else χ a)
    (hlast : ∀ i l : Fin A.gamma.length, A.meetingCircle s i = C →
      A.toPD.SamePiece (A.gamma.get i) (A.gamma.get l) →
      (∀ j, l < j → ¬ A.toPD.SamePiece (A.gamma.get l) (A.gamma.get j)) →
        χ (A.toPD.otherSide (A.gamma.get l)) = true) :
    (∑ i : Fin A.gamma.length,
        if A.meetingCircle s i = C then (if χ (A.gamma.get i) then (-1 : ℤ) else 1) else 0) =
      if A.IsEssential s C then 1 else 0 := by
  set S₀ := Finset.univ.filter fun i => A.meetingCircle s i = C with hS₀
  have hcard : A.IsEssential s C ↔ Odd (S₀.map Fin.valEmbedding).card := by
    rw [Finset.card_map]
    exact Iff.rfl
  rw [← Finset.sum_filter, ← hS₀]
  simp only [hcard]
  rw [← sum_neg_one_pow_card_above, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [outside_eq_odd A s C hsame hother hlast (Finset.mem_filter.1 hi).2, ← hS₀,
    Fin.valEmbedding_apply]
  rcases Nat.even_or_odd ((S₀.map Fin.valEmbedding).filter ((i : ℕ) < ·)).card with he | ho
  · rw [he.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.2 he)]
    rfl
  · rw [ho.neg_one_pow, decide_eq_true ho]
    rfl

end StandardForms.AnnularFiltration
