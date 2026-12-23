import Canon.Other.Proofs.Lemmas.Knot.Flyping.Joins
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Runs

/-!
# The chords of the pushed system in white faces

Each endpoint and each side of an event of the pushed system comes from a point of the state off
the curve of the leaf. The two sides off the curve at the ends of one run, when they are in one
corner, are joined; these are the points from which nothing comes. The chords of the pushed
system follow those of the state through the joins.

## Main definitions

* `Canon.Flyping.Leaf.origin`: the point from which a point of the pushed system comes.
* `Canon.Flyping.Leaf.joinPerm`: the joins.
* `Canon.Flyping.Leaf.pushedSystem`: the pushed system.
-/

namespace Canon.Flyping.Leaf

open Classical

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

/-- Two sides of events are joined: they are the ends of one run between events, and both are
off the curve in one white corner. -/
def IsJoin (p q : S.FaceItem) : Prop :=
  ∃ (k : C × Bool) (j j' : Fin (S.numEvents k.1)), p = .inr ⟨k, j⟩ ∧ q = .inr ⟨k, j'⟩ ∧
    L.IsRunStart k.1 j ∧ L.nextEnd k.1 j = some j' ∧
    L.survivor k.1 j = k.2 ∧ L.survivor k.1 j' = k.2

/-- Joined in either order. -/
def Joined (p q : S.FaceItem) : Prop := L.IsJoin p q ∨ L.IsJoin q p

theorem Joined.symm {p q : S.FaceItem} (h : L.Joined p q) : L.Joined q p := h.elim .inr .inl

theorem Joined.eq {p q r : S.FaceItem} (h : L.Joined p q) (h' : L.Joined p r) : q = r := by
  have excl : ∀ {a b d : S.FaceItem}, L.IsJoin a b → L.IsJoin d a → False := by
    rintro a b d ⟨k, j, j', rfl, -, hs, -, -, -⟩ ⟨k', i, i', -, he, hs', hn, -, -⟩
    cases he
    exact L.not_isRunStart_and_isRunStop _ _ ⟨hs, L.isRunStop_nextEnd hs' hn⟩
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨k, j, j', rfl, rfl, -, hn, -, -⟩ := h
    obtain ⟨k', i, i', he, rfl, -, hn', -, -⟩ := h'
    cases he
    rw [hn] at hn'
    cases hn'
    rfl
  · exact (excl h h').elim
  · exact (excl h' h).elim
  · obtain ⟨k, j, j', rfl, rfl, hs, hn, -, -⟩ := h
    obtain ⟨k', i, i', rfl, he, hs', hn', -, -⟩ := h'
    cases he
    rcases lt_trichotomy j i with hlt | rfl | hlt
    · have := ((L.nextEnd_spec hn).2.2 i hs'.1 hlt).trans_lt' (L.nextEnd_spec hn').2.1
      exact (lt_irrefl _ this).elim
    · rfl
    · have := ((L.nextEnd_spec hn').2.2 j hs.1 hlt).trans_lt' (L.nextEnd_spec hn).2.1
      exact (lt_irrefl _ this).elim

/-- The item joined to a face item, or the item itself. -/
noncomputable def partner (p : S.FaceItem) : S.FaceItem :=
  if h : ∃ q, L.Joined p q then h.choose else p

theorem joined_partner {p : S.FaceItem} (h : ∃ q, L.Joined p q) : L.Joined p (L.partner p) := by
  rw [partner, dif_pos h]
  exact h.choose_spec

theorem partner_eq {p q : S.FaceItem} (h : L.Joined p q) : L.partner p = q :=
  (L.joined_partner ⟨q, h⟩).eq L h

theorem partner_of_not {p : S.FaceItem} (h : ¬ ∃ q, L.Joined p q) : L.partner p = p := dif_neg h

theorem partner_partner (p : S.FaceItem) : L.partner (L.partner p) = p := by
  by_cases h : ∃ q, L.Joined p q
  · exact L.partner_eq ((L.joined_partner h).symm L)
  · rw [L.partner_of_not h, L.partner_of_not h]

theorem Joined.ne {p q : S.FaceItem} (h : L.Joined p q) : p ≠ q := by
  rintro rfl
  obtain ⟨k, j, j', rfl, he, -, hn, -, -⟩ : L.IsJoin p p := h.elim id id
  cases he
  exact lt_irrefl _ (L.nextEnd_spec hn).2.1

theorem partner_eq_self_iff {p : S.FaceItem} : L.partner p = p ↔ ¬ ∃ q, L.Joined p q :=
  ⟨fun he h => (L.joined_partner h).ne L he.symm, L.partner_of_not⟩

/-- The joins as a permutation of the face items. -/
noncomputable def joinPerm : Equiv.Perm S.FaceItem :=
  Function.Involutive.toPerm L.partner L.partner_partner

theorem not_curve_of_isJoin {p q : S.FaceItem} (h : L.IsJoin p q) :
    ¬ L.Curve (.inl p) ∧ ¬ L.Curve (.inl q) := by
  obtain ⟨⟨c, b⟩, j, j', rfl, rfl, hs, hn, hσ, hσ'⟩ := h
  refine ⟨?_, ?_⟩
  · have := (L.not_onCurve_survivor hs.1).1
    rwa [hσ] at this
  · have := (L.not_onCurve_survivor (L.nextEnd_spec hn).1).1
    rwa [hσ'] at this

theorem not_curve_partner {p : S.FaceItem} (h : ¬ L.Curve (.inl p)) :
    ¬ L.Curve (.inl (L.partner p)) := by
  by_cases hp : ∃ q, L.Joined p q
  · rcases L.joined_partner hp with hj | hj
    · exact (L.not_curve_of_isJoin hj).2
    · exact (L.not_curve_of_isJoin hj).1
  · rwa [L.partner_of_not hp]

theorem faceCorner_partner (p : S.FaceItem) :
    S.faceCorner (L.partner p) = S.faceCorner p := by
  by_cases hp : ∃ q, L.Joined p q
  · rcases L.joined_partner hp with ⟨k, j, j', h, h', -⟩ | ⟨k, j, j', h, h', -⟩ <;>
      (generalize L.partner p = q at h h' ⊢; subst h h'; rfl)
  · rw [L.partner_of_not hp]

theorem curve_faceMate (p : S.FaceItem) :
    L.Curve (.inl (S.faceMate p)) ↔ L.Curve (.inl p) :=
  (L.curve_step _ _ (.inl ⟨p, rfl, rfl⟩)).symm

/-- The staying event with a given number. -/
noncomputable def stayingEvent (c : C) (i : Fin (L.pushedMarks.numEvents c)) :
    Fin (S.numEvents c) :=
  (L.stayingEvents c).orderEmbOfFin rfl ⟨i, lt_of_lt_of_le i.isLt (by
    simp only [pushedMarks]
    split <;> simp)⟩

theorem stayingEvent_injective (c : C) : Function.Injective (L.stayingEvent c) := fun _ _ h =>
  Fin.ext (Fin.mk.inj_iff.1 (RelEmbedding.injective _ h))

theorem staysEvent_stayingEvent (c : C) (i : Fin (L.pushedMarks.numEvents c)) :
    L.StaysEvent c (L.stayingEvent c i) :=
  (Finset.mem_filter.1 ((L.stayingEvents c).orderEmbOfFin_mem rfl _)).2

theorem exists_stayingEvent {c : C} {j : Fin (S.numEvents c)} (h : L.StaysEvent c j) :
    ∃ i, L.stayingEvent c i = j := by
  have hb : ¬ L.BecomesBand c := fun hb => (L.not_isRunEnd_of_becomesBand hb j).2 h
  have hj : j ∈ Set.range ((L.stayingEvents c).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    simp [stayingEvents, h]
  obtain ⟨i, rfl⟩ := hj
  exact ⟨⟨i, by simp [pushedMarks, hb]⟩, rfl⟩

/-- The place of an endpoint of the pushed system. -/
noncomputable def place (e : C × Bool) (i : Fin (L.pushedMarks.numEnds e)) :
    Fin (S.numEnds e + 2) :=
  (L.places e).orderEmbOfFin rfl i

theorem place_cases (e : C × Bool) (i : Fin (L.pushedMarks.numEnds e)) :
    ((L.place e i : ℕ) = 0 ∧ L.HasFront e) ∨
      ((L.place e i : ℕ) = S.numEnds e + 1 ∧ L.HasBack e) ∨
      ∃ p : Fin (S.numEnds e), (L.place e i : ℕ) = p + 1 ∧ ¬ L.Curve (.inl (.inl ⟨e, p⟩)) := by
  have h := (L.places e).orderEmbOfFin_mem rfl i
  simpa [places, place] using h

theorem exists_place {e : C × Bool} {n : Fin (S.numEnds e + 2)}
    (h : ((n : ℕ) = 0 ∧ L.HasFront e) ∨ ((n : ℕ) = S.numEnds e + 1 ∧ L.HasBack e) ∨
      ∃ p : Fin (S.numEnds e), (n : ℕ) = p + 1 ∧ ¬ L.Curve (.inl (.inl ⟨e, p⟩))) :
    ∃ i, L.place e i = n := by
  have hn : n ∈ Set.range ((L.places e).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe, places, Finset.mem_filter]
    exact ⟨Finset.mem_univ n, h⟩
  exact hn

/-- The event of the old state at which the side `k.2` of a pushed event starts. -/
noncomputable def eventOrigin (k : C × Bool) (j : Fin (S.numEvents k.1)) :
    Fin (S.numEvents k.1) :=
  if L.IsRunStart k.1 j ∧ L.survivor k.1 j ≠ k.2 then (L.nextEnd k.1 j).getD j else j

/-- The face item of the state from which a point of the pushed system comes. -/
noncomputable def origin : L.pushedMarks.FaceItem → S.FaceItem
  | .inl ⟨e, i⟩ =>
    if h0 : (L.place e i : ℕ) = 0 then
      .inr ⟨(e.1, !e.2), (L.firstEnd e.1).get (by
        rcases L.place_cases e i with ⟨-, j, hj, -⟩ | ⟨he, -⟩ | ⟨p, hp, -⟩
        · simp [hj]
        · omega
        · omega)⟩
    else if h1 : (L.place e i : ℕ) = S.numEnds e + 1 then
      .inr ⟨F.under e, (L.lastEnd (F.under e).1).get (by
        rcases L.place_cases e i with ⟨he, -⟩ | ⟨-, j, hj, -⟩ | ⟨p, hp, -⟩
        · omega
        · simp [hj]
        · omega)⟩
    else
      .inl ⟨e, ⟨(L.place e i : ℕ) - 1, by
        have := (L.place e i).isLt; omega⟩⟩
  | .inr ⟨k, i⟩ => .inr ⟨k, L.eventOrigin k (L.stayingEvent k.1 i)⟩

/-- What an endpoint of the pushed system comes from. -/
theorem origin_inl_cases (e : C × Bool) (i : Fin (L.pushedMarks.numEnds e)) :
    (∃ j, (L.place e i : ℕ) = 0 ∧ L.firstEnd e.1 = some j ∧ L.InRun e.1 0 ∧
        L.survivor e.1 j = !e.2 ∧ L.origin (.inl ⟨e, i⟩) = .inr ⟨(e.1, !e.2), j⟩) ∨
    (∃ j, (L.place e i : ℕ) = S.numEnds e + 1 ∧ L.lastEnd (F.under e).1 = some j ∧
        L.InRun (F.under e).1 (Fin.last _) ∧ L.survivor (F.under e).1 j = (F.under e).2 ∧
        L.origin (.inl ⟨e, i⟩) = .inr ⟨F.under e, j⟩) ∨
    ∃ p : Fin (S.numEnds e), (L.place e i : ℕ) = p + 1 ∧ ¬ L.Curve (.inl (.inl ⟨e, p⟩)) ∧
      L.origin (.inl ⟨e, i⟩) = .inl ⟨e, p⟩ := by
  rcases L.place_cases e i with ⟨h, j, hj, hr, hσ⟩ | ⟨h, j, hj, hr, hσ⟩ | ⟨p, h, hp⟩
  · exact .inl ⟨j, h, hj, hr, hσ, by simp [origin, h, hj]⟩
  · exact .inr (.inl ⟨j, h, hj, hr, hσ, by simp [origin, h, hj]⟩)
  · refine .inr (.inr ⟨p, h, hp, ?_⟩)
    have := p.isLt
    simp [origin, h, show (p : ℕ) ≠ S.numEnds e by omega]

/-- What a side of an event of the pushed system comes from. -/
theorem origin_inr_cases (k : C × Bool) (i : Fin (L.pushedMarks.numEvents k.1)) :
    ∃ j, L.origin (.inr ⟨k, i⟩) = .inr ⟨k, j⟩ ∧
      ((j = L.stayingEvent k.1 i ∧ ¬ L.IsRunEnd k.1 j ∧ ¬ L.OnCurve k j) ∨
      (j = L.stayingEvent k.1 i ∧ L.IsRunStart k.1 j ∧ L.survivor k.1 j = k.2 ∧
        ∃ j', L.nextEnd k.1 j = some j' ∧ L.survivor k.1 j' ≠ k.2) ∨
      (L.IsRunStart k.1 (L.stayingEvent k.1 i) ∧
        L.nextEnd k.1 (L.stayingEvent k.1 i) = some j ∧
        L.survivor k.1 (L.stayingEvent k.1 i) ≠ k.2 ∧ L.survivor k.1 j = k.2)) := by
  rcases L.staysEvent_stayingEvent k.1 i with ⟨hf, ht⟩ | ⟨hs, j', hj', hne⟩
  · refine ⟨L.stayingEvent k.1 i, ?_, .inl ⟨rfl, fun he => he (iff_of_false hf ht), ?_⟩⟩
    · have : ¬ L.IsRunStart k.1 (L.stayingEvent k.1 i) := fun h => h.1 (iff_of_false hf ht)
      simp [origin, eventOrigin, this]
    · obtain ⟨c, _ | _⟩ := k
      exacts [hf, ht]
  · by_cases hσ : L.survivor k.1 (L.stayingEvent k.1 i) = k.2
    · exact ⟨L.stayingEvent k.1 i, by simp [origin, eventOrigin, hσ],
        .inr (.inl ⟨rfl, hs, hσ, j', hj', fun h => hne (hσ.trans h.symm)⟩)⟩
    · refine ⟨j', by simp [origin, eventOrigin, hσ, hs, hj'], .inr (.inr ⟨hs, hj', hσ, ?_⟩)⟩
      revert hσ hne
      cases L.survivor k.1 (L.stayingEvent k.1 i) <;> cases L.survivor k.1 j' <;> simp

/-- Points of the pushed system come from points off the curve that no join moves. -/
theorem origin_spec (x : L.pushedMarks.FaceItem) :
    ¬ L.Curve (.inl (L.origin x)) ∧ L.partner (L.origin x) = L.origin x := by
  rw [L.partner_eq_self_iff]
  rcases x with ⟨e, i⟩ | ⟨k, i⟩
  · rcases L.origin_inl_cases e i with
      ⟨j, -, hj, hr, hσ, ho⟩ | ⟨j, -, hj, hr, hσ, ho⟩ | ⟨p, -, hp, ho⟩ <;> rw [ho]
    · refine ⟨L.not_onCurve_of_survivor (k := (e.1, !e.2)) (L.firstEnd_spec hj).1 hσ, ?_⟩
      have hstop := L.isRunStop_firstEnd hj hr
      rintro ⟨q, ⟨k, a, b, he, -, hs, -⟩ | ⟨k, a, b, -, he, hs, hn, -⟩⟩ <;> cases he
      · exact L.not_isRunStart_and_isRunStop _ _ ⟨hs, hstop⟩
      · exact ((L.nextEnd_spec hn).2.1.trans_le ((L.firstEnd_spec hj).2 a hs.1)).false
    · refine ⟨L.not_onCurve_of_survivor (L.lastEnd_spec hj).1 hσ, ?_⟩
      obtain ⟨hstart, hnone⟩ := L.isRunStart_lastEnd hj hr
      rintro ⟨q, ⟨k, a, b, he, -, -, hn, -⟩ | ⟨k, a, b, -, he, hs, hn, -⟩⟩ <;> cases he
      · simp [hnone] at hn
      · exact L.not_isRunStart_and_isRunStop _ _ ⟨hstart, L.isRunStop_nextEnd hs hn⟩
    · refine ⟨hp, ?_⟩
      rintro ⟨q, ⟨k, a, b, he, -⟩ | ⟨k, a, b, -, he, -⟩⟩ <;> cases he
  · obtain ⟨j, ho, hc⟩ := L.origin_inr_cases k i
    rw [ho]
    rcases hc with ⟨-, he, hk⟩ | ⟨-, hs, hσ, j', hj', hne⟩ | ⟨hs, hn, hσ', hσ⟩
    · refine ⟨hk, ?_⟩
      rintro ⟨q, ⟨k', a, b, e', -, hs, -⟩ | ⟨k', a, b, -, e', -, hn, -⟩⟩ <;> cases e'
      · exact he hs.1
      · exact he (L.nextEnd_spec hn).1
    · refine ⟨L.not_onCurve_of_survivor hs.1 hσ, ?_⟩
      rintro ⟨q, ⟨k', a, b, e', -, -, hn, -, hb⟩ | ⟨k', a, b, -, e', hs', hn, -⟩⟩ <;> cases e'
      · rw [hj'] at hn
        cases hn
        exact hne hb
      · exact L.not_isRunStart_and_isRunStop _ _ ⟨hs, L.isRunStop_nextEnd hs' hn⟩
    · have hstop := L.isRunStop_nextEnd hs hn
      refine ⟨L.not_onCurve_of_survivor hstop.1 hσ, ?_⟩
      rintro ⟨q, ⟨k', a, b, e', -, hs', -⟩ | ⟨k', a, b, -, e', hs', hn', ha, -⟩⟩ <;> cases e'
      · exact L.not_isRunStart_and_isRunStop _ _ ⟨hs', hstop⟩
      · refine hσ' ?_
        rcases lt_trichotomy (L.stayingEvent k.1 i) a with hlt | heq | hlt
        · exact (((L.nextEnd_spec hn).2.2 a hs'.1 hlt).trans_lt'
            (L.nextEnd_spec hn').2.1).false.elim
        · rw [heq, ha]
        · exact (((L.nextEnd_spec hn').2.2 _ hs.1 hlt).trans_lt'
            (L.nextEnd_spec hn).2.1).false.elim

/-- Every point off the curve that no join moves is the origin of a point. -/
theorem exists_origin {p : S.FaceItem} (hp : ¬ L.Curve (.inl p)) (hj : L.partner p = p) :
    ∃ x, L.origin x = p := by
  rw [L.partner_eq_self_iff] at hj
  rcases p with ⟨e, p⟩ | ⟨k, j⟩
  · obtain ⟨i, hi⟩ := L.exists_place (e := e)
      (n := ⟨p + 1, by omega⟩) (.inr (.inr ⟨p, rfl, hp⟩))
    refine ⟨.inl ⟨e, i⟩, ?_⟩
    rcases L.origin_inl_cases e i with ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨p', h, -, ho⟩
    · simp [hi] at h
    · simp [hi] at h
      omega
    · simp [hi] at h
      rw [ho, Fin.ext h]
  have key : L.StaysEvent k.1 j → L.eventOrigin k j = j → ∃ x, L.origin x = .inr ⟨k, j⟩ :=
    fun hs he => by
      obtain ⟨i, hi⟩ := L.exists_stayingEvent hs
      exact ⟨.inr ⟨k, i⟩, by simp [origin, hi, he]⟩
  by_cases he : L.IsRunEnd k.1 j
  swap
  · refine key (.inl ?_) (by simp [eventOrigin, show ¬ L.IsRunStart k.1 j from fun h => he h.1])
    obtain ⟨c, _ | _⟩ := k <;> simp only [IsRunEnd, not_not] at he
    exacts [⟨hp, fun h => hp (he.2 h)⟩, ⟨fun h => hp (he.1 h), hp⟩]
  have hσ := L.survivor_eq he hp
  rcases L.isRunStart_or_isRunStop he with hs | hs
  · cases hn : L.nextEnd k.1 j with
    | some j' =>
      refine key (.inr ⟨hs, j', hn, fun h => hj ⟨.inr ⟨k, j'⟩, .inl ?_⟩⟩)
        (by simp [eventOrigin, hσ])
      exact ⟨k, j, j', rfl, rfl, hs, hn, hσ, h ▸ hσ⟩
    | none =>
      obtain ⟨hl, hr⟩ := L.lastEnd_of_isRunStart hs hn
      obtain ⟨e, rfl⟩ := F.under.surjective k
      obtain ⟨i, hi⟩ := L.exists_place (e := e) (n := Fin.last _)
        (.inr (.inl ⟨rfl, j, hl, hr, hσ⟩))
      refine ⟨.inl ⟨e, i⟩, ?_⟩
      simp [origin, hi, hl]
  · rcases L.isRunStop_cases hs with ⟨a, ha, hn⟩ | ⟨hf, hr⟩
    · by_cases hσa : L.survivor k.1 a = k.2
      · exact absurd ⟨.inr ⟨k, a⟩, .inr ⟨k, a, j, rfl, rfl, ha, hn, hσa, hσ⟩⟩ hj
      · obtain ⟨i, hi⟩ := L.exists_stayingEvent (.inr ⟨ha, j, hn, fun h => hσa (h.trans hσ)⟩ :
          L.StaysEvent k.1 a)
        exact ⟨.inr ⟨k, i⟩, by simp [origin, eventOrigin, hi, ha, hn, hσa]⟩
    · obtain ⟨c, b⟩ := k
      obtain ⟨i, hi⟩ := L.exists_place (e := (c, !b)) (n := 0)
        (.inl ⟨rfl, j, hf, hr, by simpa using hσ⟩)
      refine ⟨.inl ⟨(c, !b), i⟩, ?_⟩
      simp [origin, hi, hf, Sigma.ext_iff]

theorem place_injective (e : C × Bool) : Function.Injective (L.place e) :=
  RelEmbedding.injective _

theorem place_strictMono (e : C × Bool) : StrictMono (L.place e) :=
  ((L.places e).orderEmbOfFin rfl).strictMono

theorem origin_injective : Function.Injective L.origin := by
  have ev : ∀ (k : C × Bool) (i : Fin (L.pushedMarks.numEvents k.1)) (j : Fin (S.numEvents k.1)),
      L.origin (.inr ⟨k, i⟩) = .inr ⟨k, j⟩ →
      ¬ (L.firstEnd k.1 = some j ∧ L.InRun k.1 0) ∧
        ¬ (L.lastEnd k.1 = some j ∧ L.InRun k.1 (Fin.last _)) := by
    intro k i j h
    obtain ⟨j₀, ho, hc⟩ := L.origin_inr_cases k i
    rw [ho] at h
    cases h
    rcases hc with ⟨-, he, -⟩ | ⟨-, hs, -, j', hj', -⟩ | ⟨hs, hn, -⟩
    · exact ⟨fun h => he (L.firstEnd_spec h.1).1, fun h => he (L.lastEnd_spec h.1).1⟩
    · exact ⟨fun h => L.not_isRunStart_and_isRunStop _ _ ⟨hs, L.isRunStop_firstEnd h.1 h.2⟩,
        fun h => by simp [(L.isRunStart_lastEnd h.1 h.2).2] at hj'⟩
    · exact ⟨fun h => ((L.nextEnd_spec hn).2.1.trans_le ((L.firstEnd_spec h.1).2 _ hs.1)).false,
        fun h => L.not_isRunStart_and_isRunStop _ _
          ⟨(L.isRunStart_lastEnd h.1 h.2).1, L.isRunStop_nextEnd hs hn⟩⟩
  rintro (⟨e, i⟩ | ⟨k, i⟩) (⟨e', i'⟩ | ⟨k', i'⟩) h
  · rcases L.origin_inl_cases e i with
      ⟨j, hp, hj, hr, -, ho⟩ | ⟨j, hp, hj, hr, -, ho⟩ | ⟨p, hp, -, ho⟩ <;>
    rcases L.origin_inl_cases e' i' with
      ⟨j', hp', hj', hr', -, ho'⟩ | ⟨j', hp', hj', hr', -, ho'⟩ | ⟨p', hp', -, ho'⟩ <;>
    rw [ho, ho'] at h
    any_goals (cases h; done)
    · obtain ⟨c, b⟩ := e
      obtain ⟨c', b'⟩ := e'
      have hk := congrArg Sigma.fst (Sum.inr_injective h)
      simp only [Prod.mk.injEq, Bool.not_inj_iff] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [L.place_injective _ (Fin.ext (hp.trans hp'.symm))]
    · have hk := Sum.inr_injective h
      revert hj hr hj' hr'
      generalize F.under e' = k at *
      cases hk
      intro hj hr hj' hr'
      exact absurd ⟨(L.isRunStart_lastEnd hj' hr').1, L.isRunStop_firstEnd hj hr⟩
        (L.not_isRunStart_and_isRunStop _ _)
    · have hk := Sum.inr_injective h
      revert hj hr hj' hr'
      generalize F.under e = k at *
      cases hk
      intro hj hr hj' hr'
      exact absurd ⟨(L.isRunStart_lastEnd hj hr).1, L.isRunStop_firstEnd hj' hr'⟩
        (L.not_isRunStart_and_isRunStop _ _)
    · obtain rfl := F.under.injective (congrArg Sigma.fst (Sum.inr_injective h))
      rw [L.place_injective _ (Fin.ext (hp.trans hp'.symm))]
    · cases h
      rw [L.place_injective _ (Fin.ext (hp.trans hp'.symm))]
  · obtain ⟨j', ho', -⟩ := L.origin_inr_cases k' i'
    rw [ho'] at h
    rcases L.origin_inl_cases e i with
      ⟨j, -, hj, hr, -, ho⟩ | ⟨j, -, hj, hr, -, ho⟩ | ⟨p, -, -, ho⟩ <;> rw [ho] at h <;>
        cases h
    exacts [absurd ⟨hj, hr⟩ (ev _ _ _ ho').1, absurd ⟨hj, hr⟩ (ev _ _ _ ho').2]
  · obtain ⟨j, ho, -⟩ := L.origin_inr_cases k i
    rw [ho] at h
    rcases L.origin_inl_cases e' i' with
      ⟨j', -, hj, hr, -, ho'⟩ | ⟨j', -, hj, hr, -, ho'⟩ | ⟨p, -, -, ho'⟩ <;> rw [ho'] at h <;>
        cases h
    exacts [absurd ⟨hj, hr⟩ (ev _ _ _ ho).1, absurd ⟨hj, hr⟩ (ev _ _ _ ho).2]
  · obtain ⟨j, ho, hc⟩ := L.origin_inr_cases k i
    obtain ⟨j', ho', hc'⟩ := L.origin_inr_cases k' i'
    rw [ho, ho'] at h
    cases h
    suffices L.stayingEvent k.1 i = L.stayingEvent k.1 i' by
      rw [L.stayingEvent_injective _ this]
    rcases hc with ⟨q, he, -⟩ | ⟨q, hs, -⟩ | ⟨hs, hn, -⟩ <;>
      rcases hc' with ⟨q', he', -⟩ | ⟨q', hs', -⟩ | ⟨hs', hn', -⟩
    · exact q.symm.trans q'
    · exact q.symm.trans q'
    · exact absurd (L.nextEnd_spec hn').1 he
    · exact q.symm.trans q'
    · exact q.symm.trans q'
    · exact absurd ⟨hs, L.isRunStop_nextEnd hs' hn'⟩ (L.not_isRunStart_and_isRunStop _ _)
    · exact absurd (L.nextEnd_spec hn).1 he'
    · exact absurd ⟨hs', L.isRunStop_nextEnd hs hn⟩ (L.not_isRunStart_and_isRunStop _ _)
    · rcases lt_trichotomy (L.stayingEvent k.1 i) (L.stayingEvent k.1 i') with hlt | heq | hlt
      · exact (((L.nextEnd_spec hn).2.2 _ hs'.1 hlt).trans_lt'
          (L.nextEnd_spec hn').2.1).false.elim
      · exact heq
      · exact (((L.nextEnd_spec hn').2.2 _ hs.1 hlt).trans_lt'
          (L.nextEnd_spec hn).2.1).false.elim

/-- The white faces of a point and of the point it comes from agree. -/
theorem faceCorner_origin (x : L.pushedMarks.FaceItem) :
    Relation.EqvGen (fun a b => F.whiteNext a = b) (L.pushedMarks.faceCorner x)
      (S.faceCorner (L.origin x)) := by
  rcases x with ⟨e, i⟩ | ⟨k, i⟩
  · rcases L.origin_inl_cases e i with ⟨j, -, -, -, -, ho⟩ | ⟨j, -, -, -, -, ho⟩ | ⟨p, -, -, ho⟩ <;>
      rw [ho]
    · refine Relation.EqvGen.rel _ _ ?_
      simp [Frame.whiteNext, Marks.faceCorner]
    · exact .refl _
    · exact .refl _
  · obtain ⟨j, ho, -⟩ := L.origin_inr_cases k i
    rw [ho]
    exact .refl _

variable [Finite C]

theorem exists_pushedMate : ∃ g : Equiv.Perm L.pushedMarks.FaceItem,
    IsFirstReturn (S.faceMate.trans L.joinPerm) L.origin g ∧ (∀ x, g (g x) = x) ∧
      ∀ x, g x ≠ x :=
  exists_joinMate S.faceMate_mate S.faceMate_ne L.partner_partner L.origin_injective
    (Off := fun p => ¬ L.Curve (.inl p)) (fun _ h => fun h' => h ((L.curve_faceMate _).1 h'))
    (fun _ h => L.not_curve_partner h) (fun x => (L.origin_spec x).1) fun _ h =>
    ⟨by rintro ⟨x, rfl⟩; exact (L.origin_spec x).2, fun he => L.exists_origin h he⟩

/-- The chords of the pushed system in white faces. -/
noncomputable def pushedMate : Equiv.Perm L.pushedMarks.FaceItem := L.exists_pushedMate.choose

theorem isFirstReturn_pushedMate :
    IsFirstReturn (S.faceMate.trans L.joinPerm) L.origin L.pushedMate :=
  L.exists_pushedMate.choose_spec.1

theorem faceCorner_pushedMate (x : L.pushedMarks.FaceItem) :
    Relation.EqvGen (fun a b => F.whiteNext a = b) (L.pushedMarks.faceCorner x)
      (L.pushedMarks.faceCorner (L.pushedMate x)) := by
  let face := fun p : S.FaceItem => Quotient.mk
    (Relation.EqvGen.setoid fun a b => F.whiteNext a = b) (S.faceCorner p)
  have h := apply_isFirstReturn L.isFirstReturn_pushedMate (g := face) (fun p => by
    refine Eq.trans ?_ (Quotient.sound (S.faceMate_same p)).symm
    exact congrArg (Quotient.mk _) (L.faceCorner_partner _)) x
  exact .trans _ _ _ (L.faceCorner_origin x) (.trans _ _ _ (.symm _ _ (Quotient.exact h))
    (.symm _ _ (L.faceCorner_origin _)))

/-- The pushed system. -/
noncomputable def pushedSystem : ArcSystem F where
  toMarks := L.pushedMarks
  faceMate := L.pushedMate
  faceMate_mate := L.exists_pushedMate.choose_spec.2.1
  faceMate_ne := L.exists_pushedMate.choose_spec.2.2
  faceMate_same := L.faceCorner_pushedMate

/-- The pushed system has fewer endpoints and sides of events when one lies on the curve. -/
theorem card_faceItem_pushedSystem_lt {p : S.FaceItem} (hp : L.Curve (.inl p)) :
    Nat.card L.pushedSystem.FaceItem < Nat.card S.FaceItem := by
  let := Fintype.ofFinite S.FaceItem
  let := Fintype.ofFinite L.pushedSystem.FaceItem
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem L.origin L.origin_injective
    (b := p) fun ⟨x, hx⟩ => (L.origin_spec x).1 (hx ▸ hp)

end Canon.Flyping.Leaf
