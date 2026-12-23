import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipEdge
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedState

/-!
# The classes of the points of a pushed edge

The endpoints of the pushed state on an edge and the points of black faces that come to it are
tied, in the flip of the state, to the last endpoint off the curve up to their place. A point that
comes to a black face and is not cancelled has as many endpoints up to its place as the rung from
its letter needs.

## Main definitions

* `Canon.Flyping.Leaf.flipImage`: the image of a point of the pushed state in the flip.

## Main results

* `Canon.Flyping.Leaf.tie_letter_listPoint`, `Canon.Flyping.Leaf.tie_lastPoint`,
  `Canon.Flyping.Leaf.tie_lastPoint_of_back`, `Canon.Flyping.Leaf.tie_cancelled`
-/

namespace Canon.Flyping

open Relation

/-- A property that holds from some index on, read off from how often it holds. -/
theorem iff_le_of_upward {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (h : ∀ i j, i ≤ j → p i → p j) (i : Fin n) :
    p i ↔ n - (Finset.univ.filter p).card ≤ i := by
  constructor
  · intro hi
    have hsub : Finset.Ici i ⊆ Finset.univ.filter p := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h i j (Finset.mem_Ici.1 hj) hi⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici] at this
    omega
  · intro hi
    by_contra hp
    have hsub : Finset.univ.filter p ⊆ Finset.Ioi i := fun j hj => Finset.mem_Ioi.2 (by
      by_contra hle
      exact hp (h j i (not_lt.1 hle) (Finset.mem_filter.1 hj).2))
    have := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at this
    omega

namespace Leaf

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S) (T : S.TopRegion)

/-- The image of a point of the pushed state in the flip: where it comes from, and for a band
point the node at its corner. -/
noncomputable def flipImage : L.pushedMarks.Point → S.Point ⊕ S.RegionPiece T
  | .inl (.inl p) => .inl (.inl (.inl (L.origin p)))
  | .inl (.inr l) => .inl (.inl (S.holeBottom (L.holeOrigin (.inl l))))
  | .inr k => S.flipNode T k.1 0

open Classical in
/-- The number of endpoints up to the place of a point that comes to a black face. -/
noncomputable def slotBound (e : C × Bool) (n : ℕ) : ℕ :=
  if n = S.numLetters e + 1 then S.numEnds e else n - if S.band e.1 then 1 else 0

/-- Past the first two kinds of place the places and the slots shift by the band. -/
theorem card_places_above (e : C × Bool) (s : Fin (L.slots e).card)
    (h : (L.slot e s : ℕ) = S.numLetters e + 1 ∨
      (S.listLength e ≠ 0 ∧ (L.slot e s : ℕ) ≠ 0)) :
    (Finset.univ.filter fun j => slotBound (S := S) e (L.slot e s) < (L.place e j : ℕ)).card =
      (L.slots e).card - s := by
  classical
  rw [show (L.slots e).card - s = (Finset.Ici s).card from (Fin.card_Ici s).symm]
  by_cases hlast : (L.slot e s : ℕ) = S.numLetters e + 1
  · have hback : L.HasBack e := by
      rcases L.slot_cases e s with ⟨h0, -⟩ | ⟨-, hb⟩ | ⟨p, hp, -⟩
      · omega
      · exact hb
      · have := p.isLt; omega
    obtain ⟨j, hj⟩ := L.exists_place (e := e) (n := Fin.last _) (.inr (.inl ⟨rfl, hback⟩))
    have h1 : (Finset.univ.filter fun i =>
        slotBound (S := S) e (L.slot e s) < (L.place e i : ℕ)) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, slotBound,
        if_pos hlast]
      refine ⟨fun hi => L.place_injective e (Fin.ext ?_), fun hi => by simp [hi, hj]⟩
      rw [hj, Fin.val_last]
      have := (L.place e i).isLt
      omega
    have h2 : Finset.Ici s = {s} := by
      ext t
      simp only [Finset.mem_Ici, Finset.mem_singleton]
      refine ⟨fun ht => L.slot_injective e (Fin.ext ?_), fun ht => ht ▸ le_rfl⟩
      have := (L.slot e t).isLt
      have : (L.slot e s : ℕ) ≤ (L.slot e t : ℕ) := (L.slot_strictMono e).monotone ht
      omega
    rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
  obtain ⟨hne, hpos⟩ := h.resolve_left hlast
  rw [slotBound, if_neg hlast]
  set b := if S.band e.1 then 1 else 0 with hb
  have hb1 : b ≤ 1 := by simp only [hb]; split_ifs <;> omega
  have hl : S.numLetters e + 1 = S.numEnds e + b := by
    rw [S.numLetters_of_ne hne]
    simp only [Marks.listLength, ← hb] at hne ⊢
    omega
  rw [← Finset.card_image_of_injective (f := fun j => (L.place e j : ℕ) + b)
      (Finset.univ.filter fun j => (L.slot e s : ℕ) - b < (L.place e j : ℕ))
      fun i j hij => L.place_injective e (Fin.ext (Nat.add_right_cancel hij)),
    ← Finset.card_image_of_injective (f := fun t => (L.slot e t : ℕ) + 1) (Finset.Ici s)
      fun i j hij => L.slot_injective e (Fin.ext (Nat.add_right_cancel hij))]
  congr 1
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hn : ∃ n : Fin (S.numLetters e + 2), (n : ℕ) + 1 = (L.place e j : ℕ) + b ∧
        (((n : ℕ) = 0 ∧ L.HasHoleFront e) ∨ ((n : ℕ) = S.numLetters e + 1 ∧ L.HasBack e) ∨
          ∃ p : Fin (S.numLetters e), (n : ℕ) = p + 1 ∧ ¬ L.Curve (.inr ⟨e, p⟩)) := by
      rcases L.place_cases e j with ⟨h0, -⟩ | ⟨he, hB⟩ | ⟨p, hp, hoff⟩
      · omega
      · exact ⟨Fin.last _, by simp; omega, .inr (.inl ⟨by simp, hB⟩)⟩
      · have := p.isLt
        refine ⟨⟨p + b, by omega⟩, by simp; omega,
          .inr (.inr ⟨⟨p + b - 1, by omega⟩, by simp; omega, ?_⟩)⟩
        rwa [L.curve_rung _ p (by simp only [← hb]; omega)]
    obtain ⟨n, hn, hc⟩ := hn
    obtain ⟨t, ht⟩ := L.exists_slot hc
    refine ⟨t, (L.slot_strictMono e).le_iff_le.1 (Fin.le_def.2 ?_), ?_⟩ <;> rw [ht] <;> omega
  · rintro ⟨t, ht, rfl⟩
    have hle : (L.slot e s : ℕ) ≤ (L.slot e t : ℕ) := (L.slot_strictMono e).monotone ht
    have hn : ∃ n : Fin (S.numEnds e + 2), (n : ℕ) + b = (L.slot e t : ℕ) + 1 ∧
        (((n : ℕ) = 0 ∧ L.HasFront e) ∨ ((n : ℕ) = S.numEnds e + 1 ∧ L.HasBack e) ∨
          ∃ p : Fin (S.numEnds e), (n : ℕ) = p + 1 ∧ ¬ L.Curve (.inl (.inl ⟨e, p⟩))) := by
      rcases L.slot_cases e t with ⟨h0, -⟩ | ⟨he, hB⟩ | ⟨l, hlv, hoff⟩
      · omega
      · exact ⟨Fin.last _, by simp; omega, .inr (.inl ⟨by simp, hB⟩)⟩
      · have := l.isLt
        refine ⟨⟨l + 2 - b, by omega⟩, by simp; omega,
          .inr (.inr ⟨⟨l + 1 - b, by omega⟩, by simp; omega, ?_⟩)⟩
        rwa [← L.curve_rung l _ (by simp only [← hb]; omega)]
    obtain ⟨n, hn, hc⟩ := hn
    obtain ⟨j, hj⟩ := L.exists_place hc
    refine ⟨j, ?_, ?_⟩ <;> rw [hj] <;> omega

/-- When a point comes to a black face from the over end, or from the letter of an edge without
list points, the pushed edge has no band point and the points that come are one more than its
endpoints. -/
theorem card_slots_of_special (e : C × Bool) (s : Fin (L.slots e).card)
    (h : (L.slot e s : ℕ) ≠ S.numLetters e + 1)
    (h' : (L.slot e s : ℕ) = 0 ∨ S.listLength e = 0) :
    ¬ L.BecomesBand e.1 ∧ (L.slots e).card = (L.places e).card + 1 := by
  classical
  have hslots : (L.slots e).card = (if L.HasHoleFront e then 1 else 0) +
      (Finset.univ.filter fun l : Fin (S.numLetters e) => ¬ L.Curve (.inr ⟨e, l⟩)).card +
      (if L.HasBack e then 1 else 0) := by
    rw [slots]
    convert card_filter_places (S.numLetters e) (L.HasHoleFront e) (L.HasBack e)
      (fun l => ¬ L.Curve (.inr ⟨e, l⟩))
  have hplaces : (L.places e).card = (if L.HasFront e then 1 else 0) +
      (Finset.univ.filter fun p : Fin (S.numEnds e) => ¬ L.Curve (.inl (.inl ⟨e, p⟩))).card +
      (if L.HasBack e then 1 else 0) := by
    rw [places]
    convert card_filter_places (S.numEnds e) (L.HasFront e) (L.HasBack e)
      (fun p => ¬ L.Curve (.inl (.inl ⟨e, p⟩)))
  by_cases h0 : (L.slot e s : ℕ) = 0
  · obtain ⟨-, hH⟩ := (L.slot_cases e s).resolve_right (by
      rintro (⟨he, -⟩ | ⟨p, hp, -⟩) <;> omega)
    obtain ⟨j, hj, hr, hσ⟩ := hH
    have hnb : ¬ L.BecomesBand e.1 := fun hb =>
      (L.not_isRunEnd_of_becomesBand hb j).1 (L.firstEnd_spec hj).1
    have hnf : ¬ L.HasFront e := fun ⟨i, hi, _, hσ'⟩ => by
      rw [hj] at hi
      cases hi
      exact absurd (hσ.symm.trans hσ') (by cases e.2 <;> simp)
    refine ⟨hnb, ?_⟩
    rw [hslots, hplaces, if_pos ⟨j, hj, hr, hσ⟩, if_neg hnf]
    by_cases hl : S.listLength e = 0
    · rw [Finset.filter_eq_empty_iff.2 fun l _ => not_not.2 ((L.curve_letter_iff hl l).2 hr)]
      have hm : S.numEnds e = 0 := by simp [Marks.listLength] at hl; omega
      have : IsEmpty (Fin (S.numEnds e)) := by rw [hm]; infer_instance
      simp
      omega
    · have := L.card_letters_off hl
      rw [if_neg (by simp [hr])] at this
      omega
  · have hl := h'.resolve_left h0
    obtain ⟨p, hp, hoff⟩ := ((L.slot_cases e s).resolve_left fun h1 => h0 h1.1).resolve_left
      fun h1 => h h1.1
    have hr : ¬ L.InRun e.1 0 := mt (L.curve_letter_iff hl p).2 hoff
    have hm : S.numEnds e = 0 := by simp [Marks.listLength] at hl; omega
    have hb : S.band e.1 = false := by
      by_contra hb
      simp [Marks.listLength, hb] at hl
    have : IsEmpty (Fin (S.numEnds e)) := by rw [hm]; infer_instance
    refine ⟨fun hB => hr (hB.resolve_left (by simp [hb])).1, ?_⟩
    rw [hslots, hplaces, if_neg (show ¬ L.HasHoleFront e from fun ⟨_, _, h, _⟩ => hr h),
      if_neg (show ¬ L.HasFront e from fun ⟨_, _, h, _⟩ => hr h),
      Finset.filter_true_of_mem fun l _ => mt (L.curve_letter_iff hl l).1 hr]
    rw [Finset.card_univ, Fintype.card_fin, S.numLetters_of_zero hl,
      Finset.eq_empty_of_isEmpty (Finset.univ.filter _), Finset.card_empty]
    omega

/-- A point that comes to a black face from the over end, or from the letter of an edge without
list points, is cancelled when the pushed edge has list points. -/
theorem numCancel_ne_zero_of_special (e : C × Bool) (s : Fin (L.slots e).card)
    (h : (L.slot e s : ℕ) ≠ S.numLetters e + 1)
    (h' : (L.slot e s : ℕ) = 0 ∨ S.listLength e = 0)
    (hnew : L.pushedMarks.listLength e ≠ 0) : L.numCancel e ≠ 0 := by
  obtain ⟨hb, hcard⟩ := L.card_slots_of_special e s h h'
  have hl : L.pushedMarks.listLength e = (L.places e).card := by
    simp [Marks.listLength, pushedMarks, hb]
  rw [numCancel, L.pushedMarks.numLetters_of_ne hnew, hl]
  omega

/-- On a pushed edge with list points a point that is not cancelled comes from a letter of an edge
with list points or from the under end. -/
theorem slot_letter_cases (e : C × Bool) (i : Fin (L.pushedMarks.numLetters e))
    (hl : L.pushedMarks.listLength e ≠ 0) (s : Fin (L.slots e).card)
    (hs : (s : ℕ) = i + L.numCancel e) :
    (L.slot e s : ℕ) = S.numLetters e + 1 ∨ (S.listLength e ≠ 0 ∧ (L.slot e s : ℕ) ≠ 0) := by
  by_contra hsp
  push Not at hsp
  have h' : (L.slot e s : ℕ) = 0 ∨ S.listLength e = 0 := by
    by_cases h : S.listLength e = 0
    exacts [.inr h, .inl (hsp.2 h)]
  have hne := L.numCancel_ne_zero_of_special e s hsp.1 h' hl
  have hc := (L.numCancel_spec e).1
  have h01 : (L.slot e ⟨0, by omega⟩ : ℕ) < (L.slot e ⟨1, by omega⟩ : ℕ) :=
    L.slot_strictMono e (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp [Fin.lt_def])
  have h1 : (L.slot e ⟨1, by omega⟩ : ℕ) < (L.slot e s : ℕ) :=
    L.slot_strictMono e (a := ⟨1, by omega⟩) (by simp [Fin.lt_def]; omega)
  rcases h' with h' | h'
  · omega
  · have := S.numLetters_of_zero h'
    have := (L.slot e s).isLt
    omega

variable {L T} {γ : S.TopNode} (hL : ∀ g, L.Region g ↔ S.regionAt g = T)
  (hγ : S.IsBoundary T γ)

include hL hγ

/-- An endpoint is on the curve of the leaf when it is on the boundary of its region. -/
theorem node_endpoint_iff (e : C × Bool) (p : Fin (S.numEnds e)) :
    S.node (.inl (.inl ⟨e, p⟩)) = γ ↔ L.Curve (.inl (.inl ⟨e, p⟩)) := by
  have h := L.face_apart (.inl ⟨e, p⟩)
  rw [hγ, L.face_iff]
  rw [hL, hL] at h ⊢
  exact ⟨fun h' e' => h ⟨h'.elim id e'.2, h'.elim e'.1 id⟩, fun h' => by
    by_contra hc
    push Not at hc
    exact h' (iff_of_false hc.1 hc.2)⟩

/-- Between places no endpoint is off the curve. -/
theorem flipBelow_eq (e : C × Bool) {n q : ℕ} (hnq : n ≤ q)
    (h : ∀ j, ¬ (n < (L.place e j : ℕ) ∧ (L.place e j : ℕ) ≤ q)) :
    S.flipBelow T γ e q = S.flipBelow T γ e n := by
  induction q, hnq using Nat.le_induction with
  | base => rfl
  | succ q hq ih =>
    rw [← ih fun j hj => h j ⟨hj.1, hj.2.trans q.le_succ⟩, State.flipBelow, dif_neg]
    rintro ⟨hn, hne⟩
    obtain ⟨j, hj⟩ := L.exists_place (e := e) (n := ⟨q + 1, by omega⟩)
      (.inr (.inr ⟨⟨q, hn⟩, rfl, mt (node_endpoint_iff hL hγ e _).2 hne⟩))
    exact h j (by rw [hj]; exact ⟨by simpa using Nat.lt_succ_of_le hq, le_rfl⟩)

omit hL hγ in
/-- On an edge without endpoints every place has the node at the over end below it. -/
theorem flipBelow_of_numEnds_eq_zero (e : C × Bool) (h : S.numEnds e = 0) :
    ∀ q, S.flipBelow T γ e q = S.flipNode T e 0
  | 0 => rfl
  | q + 1 => by
    rw [State.flipBelow, dif_neg fun h' => absurd h'.1 (by omega)]
    exact flipBelow_of_numEnds_eq_zero e h q

omit hγ in
/-- The side off the curve at the first end of a run from the over point, seen from across. -/
theorem tie_firstEnd_node (e : C × Bool) {j : Fin (S.numEvents e.1)}
    (hj : L.firstEnd e.1 = some j) (hr : L.InRun e.1 0) :
    S.Tie T γ (.inl (.inl (.inl (.inr ⟨(e.1, !e.2), j⟩)))) (S.flipNode T e 0) := by
  refine .trans _ _ _ (State.tie_event_node e j (.inl rfl)
    (L.onLeaf_of_inRun hL (L.isRunStop_firstEnd hj hr).2))
    (.symm _ _ (L.tie_node_of_inRun hL e (Fin.zero_le _) hr fun l _ hl he => ?_))
  exact ((Fin.succ_le_castSucc_iff.1 hl).trans_le ((L.firstEnd_spec hj).2 l he)).false

omit hγ in
/-- The side off the curve at the last end of a run to the under point, seen from across. -/
theorem tie_lastEnd_node (k : C × Bool) {j : Fin (S.numEvents k.1)}
    (hj : L.lastEnd k.1 = some j) (hr : L.InRun k.1 (Fin.last _)) :
    S.Tie T γ (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), j⟩)))) (S.flipNode T k (Fin.last _)) := by
  refine .trans _ _ _ (State.tie_event_node k j (.inr rfl)
    (L.onLeaf_of_inRun hL (L.isRunStart_lastEnd hj hr).1.2))
    (L.tie_node_of_inRun hL k (Fin.le_last _) (L.isRunStart_lastEnd hj hr).1.2 fun l hl _ he => ?_)
  exact ((Fin.succ_le_castSucc_iff.1 hl).trans_le ((L.lastEnd_spec hj).2 l he)).false

/-- An endpoint of the pushed state is tied to the last one off the curve up to any place before
the next. -/
theorem tie_place (e : C × Bool) {q : ℕ} (hq : q ≤ S.numEnds e)
    (i : Fin (L.places e).card) (hi : (L.place e i : ℕ) ≤ q)
    (hnext : ∀ j, ¬ ((L.place e i : ℕ) < (L.place e j : ℕ) ∧ (L.place e j : ℕ) ≤ q)) :
    S.Tie T γ (S.flipBelow T γ e q) (L.flipImage T (.inl (.inl (.inl ⟨e, i⟩)))) := by
  rw [flipBelow_eq hL hγ e hi hnext]
  show S.Tie T γ _ (.inl (.inl (.inl (L.origin (.inl ⟨e, i⟩)))))
  rcases L.origin_inl_cases e i with
    ⟨j, h0, hj, hr, -, ho⟩ | ⟨j, h1, -⟩ | ⟨p, hp, hoff, ho⟩
  · rw [ho, h0, State.flipBelow]
    exact .symm _ _ (tie_firstEnd_node hL e hj hr)
  · omega
  · rw [ho, hp, State.flipBelow,
      dif_pos ⟨p.isLt, fun h' => hoff ((node_endpoint_iff hL hγ e p).1 h')⟩]
    exact .refl _

/-- A point that comes to a black face is tied to the last endpoint off the curve up to its
place. -/
theorem tie_slot [Finite C] (e : C × Bool) (s : Fin (L.slots e).card) :
    S.Tie T γ (.inl (.inl (S.holeBottom (L.slotOrigin (.inl ⟨e, s⟩)))))
      (S.flipBelow T γ e (slotBound (S := S) e (L.slot e s))) := by
  rcases L.slotOrigin_inl_cases e s with
    ⟨j, h0, hj, hr, -, ho⟩ | ⟨j, h1, hj, hr, -, ho⟩ | ⟨l, hlv, hoff, ho⟩ <;> rw [ho]
  · rw [slotBound, if_neg (by omega), h0, Nat.zero_sub, State.flipBelow]
    exact tie_firstEnd_node hL e hj hr
  · rw [slotBound, if_pos h1]
    exact .trans _ _ _ (tie_lastEnd_node hL (F.under e) hj hr)
      (.symm _ _ (tie_below_of_onLeaf hL hγ e (L.onLeaf_of_inRun hL hr)))
  have := l.isLt
  rw [slotBound, if_neg (by omega), hlv]
  change S.Tie T γ (.inl (.inl (.inr ⟨e, l⟩))) _
  by_cases h0 : S.listLength e = 0
  · -- the letter of an edge without list points is its first point
    have hb : S.band e.1 = false := by
      by_contra hb
      simp [Marks.listLength, hb] at h0
    have hm : S.numEnds e = 0 := by simp [Marks.listLength] at h0; omega
    have hr : ¬ L.InRun e.1 0 := mt (L.curve_letter_iff h0 l).2 hoff
    rw [flipBelow_of_numEnds_eq_zero e hm, State.flipNode_of_not ?_]
    · have hz : l = ⟨0, by omega⟩ := Fin.ext (by
        have := S.numLetters_of_zero h0
        simp only; omega)
      rw [hz, Marks.firstPoint, dif_pos h0]
      exact .refl _
    · intro ho
      refine hr ?_
      have := corner_apart hL e hb 0
      rw [L.inRun_iff_of_side, hL, hL]
      rcases ho with ho | ho
      · exact fun h' => this ⟨ho, h'.2 ho⟩
      · exact fun h' => this ⟨h'.1 ho, ho⟩
  have hlist : (l : ℕ) < S.listLength e := by have := S.numLetters_of_ne h0; omega
  have hlink : S.Tie T γ (.inl (.inl (.inr ⟨e, l⟩))) (.inl (S.listPoint e ⟨l, hlist⟩)) :=
    .rel _ _ (.link (.rung ⟨e, l⟩ hlist))
  refine .trans _ _ _ hlink ?_
  rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
  · have hl := S.numLetters_of_open hb
    have hl' := S.listLength_open hb
    rw [if_neg (by omega)] at hl
    rw [S.listPoint_eq_endpoint e _ ⟨l, by omega⟩ (by simp [hb])]
    simpa [hb] using tie_endpoint_below hL hγ e ⟨l, by omega⟩ (.inl (by simp only; omega))
  · have hl := S.numLetters_of_band hb
    rcases Nat.eq_zero_or_pos (l : ℕ) with hz | hpos
    · rw [S.listPoint_eq_bandPoint e _ hb hz]
      simpa [hb, hz, State.flipBelow] using tie_bandPoint_node (γ := γ) e hb (.inl (by omega))
    · rw [S.listPoint_eq_endpoint e _ ⟨l - 1, by omega⟩ (by simp [hb]; omega)]
      simpa [hb, Nat.sub_add_cancel hpos] using
        tie_endpoint_below hL hγ e ⟨l - 1, by omega⟩ (.inl (by simp only; omega))

/-- A cancelled point is tied to the node at the over end of its edge. -/
theorem tie_cancelled [Finite C] (e : C × Bool) (hc : L.numCancel e = 2)
    (s : Fin (L.slots e).card) (hs : (s : ℕ) ≤ 1) :
    S.Tie T γ (.inl (.inl (S.holeBottom (L.slotOrigin (.inl ⟨e, s⟩))))) (S.flipNode T e 0) := by
  classical
  refine .trans _ _ _ (tie_slot hL hγ e s) ?_
  by_cases hsp : (L.slot e s : ℕ) = S.numLetters e + 1 ∨
      (S.listLength e ≠ 0 ∧ (L.slot e s : ℕ) ≠ 0)
  · rw [flipBelow_eq hL hγ e (Nat.zero_le _) fun j hj => ?_, State.flipBelow]
    · exact .refl _
    have hcount := L.card_places_above e s hsp
    have hnum := (L.numCancel_spec e).2
    have hlist : (L.places e).card ≤ L.pushedMarks.numLetters e + 1 := by
      have : (L.places e).card ≤ L.pushedMarks.listLength e := Nat.le_add_left _ _
      simp only [Marks.numLetters]
      split_ifs <;> omega
    have hle := Finset.card_le_univ (Finset.univ.filter fun j =>
      slotBound (S := S) e (L.slot e s) < (L.place e j : ℕ))
    rw [Fintype.card_fin] at hle
    have hle' : (L.slots e).card - (s : ℕ) ≤ (L.places e).card := hcount ▸ hle
    have huniv : (Finset.univ.filter fun j =>
        slotBound (S := S) e (L.slot e s) < (L.place e j : ℕ)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        refine (Fintype.card_fin _).symm ▸ hcount.trans ?_
        show _ = (L.places e).card
        omega)
    have := (Finset.mem_filter.1 (huniv ▸ Finset.mem_univ j)).2
    omega
  · push Not at hsp
    by_cases hl : S.listLength e = 0
    · have hm : S.numEnds e = 0 := by simp [Marks.listLength] at hl; omega
      rw [flipBelow_of_numEnds_eq_zero e hm]
      exact .refl _
    · rw [slotBound, if_neg hsp.1, hsp.2 hl, Nat.zero_sub, State.flipBelow]
      exact .refl _

/-- A letter of the pushed state is tied to the point of its list before it. -/
theorem tie_letter_listPoint [Finite C] (e : C × Bool) (i : Fin (L.pushedMarks.numLetters e))
    (h : (i : ℕ) < L.pushedMarks.listLength e) :
    S.Tie T γ (L.flipImage T (.inl (.inr ⟨e, i⟩)))
      (L.flipImage T (L.pushedMarks.listPoint e ⟨i, h⟩)) := by
  classical
  obtain ⟨hc, hnum⟩ := L.numCancel_spec e
  let s : Fin (L.slots e).card := ⟨i + L.numCancel e, by have := i.isLt; omega⟩
  refine .trans _ _ _ (tie_slot hL hγ e s) ?_
  have hsp := L.slot_letter_cases e i (by omega) s rfl
  have hcount := L.card_places_above e s hsp
  set q := slotBound (S := S) e (L.slot e s) with hqdef
  have hq : q ≤ S.numEnds e := by
    rcases hsp with hl | ⟨hl, hne⟩
    · simp [hqdef, slotBound, hl]
    · have := (L.slot e s).isLt
      have hl' := S.numLetters_of_ne hl
      simp only [Marks.listLength] at hl hl'
      rw [hqdef, slotBound]
      split_ifs at * <;> omega
  have habove : ∀ j, q < (L.place e j : ℕ) ↔
      (L.places e).card - ((L.slots e).card - (s : ℕ)) ≤ (j : ℕ) := fun j => by
    rw [iff_le_of_upward (fun j => q < (L.place e j : ℕ)) (fun a b hab ha => ha.trans_le
      ((L.place_strictMono e).monotone hab)) j, hcount]
    rfl
  have hl' : L.pushedMarks.numLetters e = L.pushedMarks.listLength e - 1 :=
    L.pushedMarks.numLetters_of_ne (by omega)
  have hi := i.isLt
  have hlist : L.pushedMarks.listLength e =
      (if L.pushedMarks.band e.1 then 1 else 0) + (L.places e).card := rfl
  rcases (L.pushedMarks.band e.1).eq_false_or_eq_true.symm with hb | hb
  · rw [hb] at hlist
    simp only [Bool.false_eq_true, if_false, zero_add] at hlist
    rw [L.pushedMarks.listPoint_eq_endpoint e _ ⟨i, by
      show (i : ℕ) < (L.places e).card; omega⟩ (by simp [hb])]
    refine tie_place hL hγ e hq _ ?_ fun j hj => ?_
    · by_contra hlt
      rw [not_le, habove] at hlt
      simp only [s] at hlt
      omega
    · have := (L.place_strictMono e).lt_iff_lt.1 hj.1
      have hnot := mt (habove j).2 (not_lt.2 hj.2)
      simp only [Fin.lt_def, s] at this hnot
      omega
  · rw [hb] at hlist
    simp only [if_true] at hlist
    rcases Nat.eq_zero_or_pos (i : ℕ) with hz | hpos
    · rw [L.pushedMarks.listPoint_eq_bandPoint e _ hb hz]
      rw [flipBelow_eq hL hγ e (Nat.zero_le _) fun j hj => ?_, State.flipBelow]
      · exact .refl _
      · have hnot := mt (habove j).2 (not_lt.2 hj.2)
        simp only [s] at hnot
        omega
    · rw [L.pushedMarks.listPoint_eq_endpoint e _ ⟨i - 1, by
        show (i : ℕ) - 1 < (L.places e).card; omega⟩ (by simp [hb]; omega)]
      refine tie_place hL hγ e hq _ ?_ fun j hj => ?_
      · by_contra hlt
        rw [not_le, habove] at hlt
        simp only [s] at hlt
        omega
      · have := (L.place_strictMono e).lt_iff_lt.1 hj.1
        have hnot := mt (habove j).2 (not_lt.2 hj.2)
        simp only [Fin.lt_def, s] at this hnot
        omega

omit hγ in
/-- The last point of a pushed edge with an endpoint at the under end is tied to the node there. -/
theorem tie_lastPoint_of_back (e : C × Bool) (h : L.HasBack e) :
    S.Tie T γ (L.flipImage T (L.pushedMarks.lastPoint e))
      (S.flipNode T ((F.under e).1, !(F.under e).2) (Fin.last _)) := by
  obtain ⟨i, hi⟩ := L.exists_place (e := e) (n := Fin.last _) (.inr (.inl ⟨rfl, h⟩))
  have hmax : (i : ℕ) + 1 = (L.places e).card := by
    by_contra hne
    have hlt : (i : ℕ) + 1 < (L.places e).card := by
      have : (i : ℕ) < (L.places e).card := i.isLt
      omega
    have h' : (L.place e i : ℕ) < (L.place e ⟨i + 1, hlt⟩ : ℕ) :=
      L.place_strictMono e (b := ⟨i + 1, hlt⟩) (by simp [Fin.lt_def])
    have := (L.place e ⟨i + 1, hlt⟩).isLt
    rw [hi, Fin.val_last] at h'
    omega
  have hlast : L.pushedMarks.lastPoint e = .inl (.inl (.inl ⟨e, i⟩)) := by
    have hne : L.pushedMarks.listLength e ≠ 0 := by
      show _ + (L.places e).card ≠ 0
      omega
    rw [Marks.lastPoint, dif_neg hne]
    refine L.pushedMarks.listPoint_eq_endpoint e _ i ?_
    show _ + (L.places e).card - 1 = _
    omega
  rw [hlast]
  show S.Tie T γ (.inl (.inl (.inl (L.origin (.inl ⟨e, i⟩))))) _
  rcases L.origin_inl_cases e i with ⟨j, h0, -⟩ | ⟨j, -, hj, hr, -, ho⟩ | ⟨p, hp, -⟩
  · simp [hi] at h0
  · rw [ho]
    have := tie_lastEnd_node (γ := γ) hL ((F.under e).1, !(F.under e).2) hj hr
    revert this
    generalize F.under e = k at *
    obtain ⟨c, b⟩ := k
    cases b <;> exact id
  · rw [hi, Fin.val_last] at hp
    omega

/-- The last point of another pushed edge is tied to the last endpoint off the curve. -/
theorem tie_lastPoint [Finite C] (e : C × Bool) (h : ¬ L.HasBack e) :
    S.Tie T γ (L.flipImage T (L.pushedMarks.lastPoint e))
      (S.flipBelow T γ e (S.numEnds e)) := by
  have hbound : ∀ j, (L.place e j : ℕ) ≤ S.numEnds e := fun j => by
    rcases L.place_cases e j with ⟨h0, -⟩ | ⟨-, hB⟩ | ⟨p, hp, -⟩
    · omega
    · exact absurd hB h
    · omega
  rcases Nat.eq_zero_or_pos (L.places e).card with hc | hc
  · have hnone : ∀ q, S.flipBelow T γ e q = S.flipNode T e 0 := fun q =>
      flipBelow_eq hL hγ e (Nat.zero_le q) fun j =>
        absurd j.isLt (by show ¬ (j : ℕ) < (L.places e).card; omega)
    rw [hnone]
    rcases (L.pushedMarks.band e.1).eq_false_or_eq_true.symm with hb | hb
    · have hl : L.pushedMarks.listLength e = 0 := by
        show _ + (L.places e).card = 0
        simp [hb, hc]
      rw [Marks.lastPoint, dif_pos hl]
      obtain ⟨-, hnum⟩ := L.numCancel_spec e
      rw [L.pushedMarks.numLetters_of_zero hl] at hnum
      refine .trans _ _ _ (tie_slot hL hγ e ⟨0 + L.numCancel e, by omega⟩) ?_
      rw [hnone]
      exact .refl _
    · have hne : L.pushedMarks.listLength e ≠ 0 := by
        show _ + (L.places e).card ≠ 0
        simp [hb]
      rw [Marks.lastPoint, dif_neg hne, L.pushedMarks.listPoint_eq_bandPoint e _ hb (by
        show _ + (L.places e).card - 1 = 0
        simp [hb, hc])]
      exact .refl _
  · let i : Fin (L.places e).card := ⟨(L.places e).card - 1, by omega⟩
    have hne : L.pushedMarks.listLength e ≠ 0 := by
      show _ + (L.places e).card ≠ 0
      omega
    rw [Marks.lastPoint, dif_neg hne, L.pushedMarks.listPoint_eq_endpoint e _ i (by
      show _ + (L.places e).card - 1 = _
      simp only [i]; omega)]
    refine .symm _ _ (tie_place hL hγ e le_rfl i (hbound i) fun j hj => ?_)
    have := Fin.lt_def.1 ((L.place_strictMono e).lt_iff_lt.1 hj.1)
    have : (j : ℕ) < (L.places e).card := j.isLt
    have : L.pushedMarks.numEnds e = (L.places e).card := rfl
    simp only [i] at *
    omega

end Leaf

end Canon.Flyping
