import Canon.Other.Proofs.Lemmas.Knot.Flyping.EdgeSlots

/-!
# The pushed state

Each point of a black face of the pushed state comes from a side of an event or from a letter of
the state. Besides the joined sides, the first two points along an edge that has two points more
than letters cancel; the chords in black faces follow those of the state through both.

## Main definitions

* `Canon.Flyping.Leaf.holeOrigin`: the point from which a point of a black face comes.
* `Canon.Flyping.Leaf.pushed`: the pushed state.
-/

namespace Canon.Flyping.Leaf

open Classical

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

/-- The place of a point of a black face that comes to an edge. -/
noncomputable def slot (e : C × Bool) (i : Fin (L.slots e).card) : Fin (S.numLetters e + 2) :=
  (L.slots e).orderEmbOfFin rfl i

theorem slot_cases (e : C × Bool) (i : Fin (L.slots e).card) :
    ((L.slot e i : ℕ) = 0 ∧ L.HasHoleFront e) ∨
      ((L.slot e i : ℕ) = S.numLetters e + 1 ∧ L.HasBack e) ∨
      ∃ p : Fin (S.numLetters e), (L.slot e i : ℕ) = p + 1 ∧ ¬ L.Curve (.inr ⟨e, p⟩) := by
  have h := (L.slots e).orderEmbOfFin_mem rfl i
  simpa [slots, slot] using h

theorem exists_slot {e : C × Bool} {n : Fin (S.numLetters e + 2)}
    (h : ((n : ℕ) = 0 ∧ L.HasHoleFront e) ∨ ((n : ℕ) = S.numLetters e + 1 ∧ L.HasBack e) ∨
      ∃ p : Fin (S.numLetters e), (n : ℕ) = p + 1 ∧ ¬ L.Curve (.inr ⟨e, p⟩)) :
    ∃ i, L.slot e i = n := by
  have hn : n ∈ Set.range ((L.slots e).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe, slots, Finset.mem_filter]
    exact ⟨Finset.mem_univ n, h⟩
  exact hn

/-- The points that come to the black faces: by edge, and the sides of the events that stay. -/
abbrev SlotItem : Type _ := ((e : C × Bool) × Fin (L.slots e).card) ⊕ L.pushedMarks.Event

/-- What a point that comes to a black face comes from. -/
noncomputable def slotOrigin : L.SlotItem → S.HoleItem
  | .inl ⟨e, i⟩ =>
    if h0 : (L.slot e i : ℕ) = 0 then
      .inr ⟨e, (L.firstEnd e.1).get (by
        rcases L.slot_cases e i with ⟨-, j, hj, -⟩ | ⟨he, -⟩ | ⟨p, hp, -⟩
        · simp [hj]
        · omega
        · omega)⟩
    else if h1 : (L.slot e i : ℕ) = S.numLetters e + 1 then
      .inr ⟨F.under e, (L.lastEnd (F.under e).1).get (by
        rcases L.slot_cases e i with ⟨he, -⟩ | ⟨-, j, hj, -⟩ | ⟨p, hp, -⟩
        · omega
        · simp [hj]
        · omega)⟩
    else .inl ⟨e, ⟨(L.slot e i : ℕ) - 1, by have := (L.slot e i).isLt; omega⟩⟩
  | .inr ⟨k, i⟩ => .inr ⟨k, L.eventOrigin k (L.stayingEvent k.1 i)⟩

theorem slotOrigin_inl_cases (e : C × Bool) (i : Fin (L.slots e).card) :
    (∃ j, (L.slot e i : ℕ) = 0 ∧ L.firstEnd e.1 = some j ∧ L.InRun e.1 0 ∧
        L.survivor e.1 j = e.2 ∧ L.slotOrigin (.inl ⟨e, i⟩) = .inr ⟨e, j⟩) ∨
    (∃ j, (L.slot e i : ℕ) = S.numLetters e + 1 ∧ L.lastEnd (F.under e).1 = some j ∧
        L.InRun (F.under e).1 (Fin.last _) ∧ L.survivor (F.under e).1 j = (F.under e).2 ∧
        L.slotOrigin (.inl ⟨e, i⟩) = .inr ⟨F.under e, j⟩) ∨
    ∃ p : Fin (S.numLetters e), (L.slot e i : ℕ) = p + 1 ∧ ¬ L.Curve (.inr ⟨e, p⟩) ∧
      L.slotOrigin (.inl ⟨e, i⟩) = .inl ⟨e, p⟩ := by
  rcases L.slot_cases e i with ⟨h, j, hj, hr, hσ⟩ | ⟨h, j, hj, hr, hσ⟩ | ⟨p, h, hp⟩
  · exact .inl ⟨j, h, hj, hr, hσ, by simp [slotOrigin, h, hj]⟩
  · exact .inr (.inl ⟨j, h, hj, hr, hσ, by simp [slotOrigin, h, hj]⟩)
  · refine .inr (.inr ⟨p, h, hp, ?_⟩)
    have := p.isLt
    simp [slotOrigin, h, show (p : ℕ) ≠ S.numLetters e by omega]

/-- A side of an event that comes to a black face is a point off the curve that no join moves. -/
theorem slotOrigin_spec_aux {k : C × Bool} {j : Fin (S.numEvents k.1)}
    (h : (L.firstEnd k.1 = some j ∧ L.InRun k.1 0 ∨
      L.lastEnd k.1 = some j ∧ L.InRun k.1 (Fin.last _)) ∧ L.survivor k.1 j = k.2) :
    ¬ L.Curve (.inl (.inr ⟨k, j⟩)) ∧ L.partner (.inr ⟨k, j⟩) = .inr ⟨k, j⟩ := by
  rw [L.partner_eq_self_iff]
  rcases h with ⟨⟨hj, hr⟩ | ⟨hj, hr⟩, hσ⟩
  · refine ⟨L.not_onCurve_of_survivor (L.firstEnd_spec hj).1 hσ, ?_⟩
    have hstop := L.isRunStop_firstEnd hj hr
    rintro ⟨q, ⟨k', a, b, he, -, hs, -⟩ | ⟨k', a, b, -, he, hs, hn, -⟩⟩ <;> cases he
    · exact L.not_isRunStart_and_isRunStop _ _ ⟨hs, hstop⟩
    · exact ((L.nextEnd_spec hn).2.1.trans_le ((L.firstEnd_spec hj).2 a hs.1)).false
  · refine ⟨L.not_onCurve_of_survivor (L.lastEnd_spec hj).1 hσ, ?_⟩
    obtain ⟨hstart, hnone⟩ := L.isRunStart_lastEnd hj hr
    rintro ⟨q, ⟨k', a, b, he, -, -, hn, -⟩ | ⟨k', a, b, -, he, hs, hn, -⟩⟩ <;> cases he
    · simp [hnone] at hn
    · exact L.not_isRunStart_and_isRunStop _ _ ⟨hstart, L.isRunStop_nextEnd hs hn⟩

/-- Points come to black faces from points off the curve; the sides of events among them are
moved by no join. -/
theorem slotOrigin_spec (x : L.SlotItem) :
    ¬ L.Curve (S.holeTop (L.slotOrigin x)) ∧
      ∀ v, L.slotOrigin x = .inr v → L.partner (.inr v) = .inr v := by
  rcases x with ⟨e, i⟩ | v
  · rcases L.slotOrigin_inl_cases e i with
      ⟨j, -, hj, hr, hσ, ho⟩ | ⟨j, -, hj, hr, hσ, ho⟩ | ⟨p, -, hp, ho⟩ <;> rw [ho]
    · have := L.slotOrigin_spec_aux ⟨.inl ⟨hj, hr⟩, hσ⟩
      exact ⟨this.1, by rintro _ ⟨⟩; exact this.2⟩
    · have := L.slotOrigin_spec_aux ⟨.inr ⟨hj, hr⟩, hσ⟩
      exact ⟨this.1, by rintro _ ⟨⟩; exact this.2⟩
    · exact ⟨hp, by rintro _ ⟨⟩⟩
  · exact ⟨(L.origin_spec (.inr v)).1, by rintro _ ⟨⟩; exact (L.origin_spec (.inr v)).2⟩

theorem slot_injective (e : C × Bool) : Function.Injective (L.slot e) :=
  RelEmbedding.injective _

theorem slot_strictMono (e : C × Bool) : StrictMono (L.slot e) :=
  ((L.slots e).orderEmbOfFin rfl).strictMono

theorem slotOrigin_injective : Function.Injective L.slotOrigin := by
  have ev : ∀ (e : C × Bool) (i : Fin (L.slots e).card) (v : L.pushedMarks.Event),
      L.slotOrigin (.inl ⟨e, i⟩) ≠ L.slotOrigin (.inr v) := by
    rintro e i ⟨k, m⟩ h
    change L.slotOrigin (.inl ⟨e, i⟩) = .inr ⟨k, L.eventOrigin k (L.stayingEvent k.1 m)⟩ at h
    rcases L.slotOrigin_inl_cases e i with
      ⟨j, -, hj, hr, hσ, ho⟩ | ⟨j, -, hj, hr, hσ, ho⟩ | ⟨p, -, -, ho⟩ <;> rw [ho] at h <;>
      cases h
    · obtain ⟨n, hn⟩ := L.exists_place (e := (e.1, !e.2)) (n := 0)
        (.inl ⟨rfl, _, hj, hr, by simpa using hσ⟩)
      have := L.origin_injective (a₁ := .inl ⟨(e.1, !e.2), n⟩) (a₂ := .inr ⟨e, m⟩)
        (by simp [origin, hn, hj, Sigma.ext_iff])
      cases this
    · obtain ⟨n, hn⟩ := L.exists_place (e := e) (n := Fin.last _) (.inr (.inl ⟨rfl, _, hj, hr, hσ⟩))
      have := L.origin_injective (a₁ := .inl ⟨e, n⟩) (a₂ := .inr ⟨F.under e, m⟩)
        (by simp [origin, hn, hj])
      cases this
  rintro (⟨e, i⟩ | ⟨k, m⟩) (⟨e', i'⟩ | ⟨k', m'⟩) h
  · rcases L.slotOrigin_inl_cases e i with
      ⟨j, hp, hj, hr, -, ho⟩ | ⟨j, hp, hj, hr, -, ho⟩ | ⟨p, hp, -, ho⟩ <;>
    rcases L.slotOrigin_inl_cases e' i' with
      ⟨j', hp', hj', hr', -, ho'⟩ | ⟨j', hp', hj', hr', -, ho'⟩ | ⟨p', hp', -, ho'⟩ <;>
    rw [ho, ho'] at h
    any_goals (cases h; done)
    · obtain rfl : e = e' := congrArg Sigma.fst (Sum.inr_injective h)
      rw [L.slot_injective _ (Fin.ext (hp.trans hp'.symm))]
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
      rw [L.slot_injective _ (Fin.ext (hp.trans hp'.symm))]
    · cases h
      rw [L.slot_injective _ (Fin.ext (hp.trans hp'.symm))]
  · exact (ev _ _ _ h).elim
  · exact (ev _ _ _ h.symm).elim
  · have := L.origin_injective (a₁ := .inr ⟨k, m⟩) (a₂ := .inr ⟨k', m'⟩) (by
      change Sum.inr _ = Sum.inr _
      exact congrArg Sum.inr (Sum.inr_injective h))
    cases this
    rfl

/-- Every point off the curve, not a side moved by a join, comes to a black face. -/
theorem exists_slotOrigin {q : S.HoleItem} (hq : ¬ L.Curve (S.holeTop q))
    (hj : ∀ v, q = .inr v → L.partner (.inr v) = .inr v) : ∃ x, L.slotOrigin x = q := by
  rcases q with ⟨e, p⟩ | v
  · obtain ⟨i, hi⟩ := L.exists_slot (e := e) (n := ⟨p + 1, by omega⟩) (.inr (.inr ⟨p, rfl, hq⟩))
    refine ⟨.inl ⟨e, i⟩, ?_⟩
    have := p.isLt
    simp [slotOrigin, hi, show (p : ℕ) ≠ S.numLetters e by omega]
  · obtain ⟨⟨e, i⟩ | w, hx⟩ := L.exists_origin hq (hj v rfl)
    · rcases L.origin_inl_cases e i with
        ⟨j, -, hj', hr, hσ, ho⟩ | ⟨j, -, hj', hr, hσ, ho⟩ | ⟨p, -, -, ho⟩ <;>
        rw [ho] at hx <;> cases hx
      · obtain ⟨n, hn⟩ := L.exists_slot (e := (e.1, !e.2)) (n := 0) (.inl ⟨rfl, j, hj', hr, hσ⟩)
        exact ⟨.inl ⟨(e.1, !e.2), n⟩, by simp [slotOrigin, hn, hj']⟩
      · obtain ⟨n, hn⟩ := L.exists_slot (e := e) (n := Fin.last _)
          (.inr (.inl ⟨rfl, j, hj', hr, hσ⟩))
        exact ⟨.inl ⟨e, n⟩, by simp [slotOrigin, hn, hj']⟩
    · exact ⟨.inr w, congrArg Sum.inr (Sum.inr_injective hx)⟩

/-- How many points along an edge cancel. -/
noncomputable def numCancel (e : C × Bool) : ℕ :=
  (L.slots e).card - L.pushedMarks.numLetters e

theorem numCancel_spec (e : C × Bool) :
    (L.numCancel e = 0 ∨ L.numCancel e = 2) ∧
      L.pushedMarks.numLetters e + L.numCancel e = (L.slots e).card := by
  rcases L.card_slots e with h | h <;> simp only [numCancel, h] <;> omega

/-- The point that a point of a black face of the pushed state is among those that come. -/
noncomputable def toSlot : L.pushedMarks.HoleItem → L.SlotItem
  | .inl ⟨e, i⟩ => .inl ⟨e, ⟨i + L.numCancel e, by
      have := i.isLt
      have := (L.numCancel_spec e).2
      omega⟩⟩
  | .inr v => .inr v

/-- The point of the state from which a point of a black face of the pushed state comes. -/
noncomputable def holeOrigin (x : L.pushedMarks.HoleItem) : S.HoleItem :=
  L.slotOrigin (L.toSlot x)

theorem toSlot_injective : Function.Injective L.toSlot := by
  rintro (⟨e, i⟩ | v) (⟨e', i'⟩ | v') h <;>
    simp only [toSlot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain rfl : e = e' := congrArg Sigma.fst h
    simp [Fin.ext_iff] at h
    rw [Fin.ext h]
  · rw [h]

/-- Two points along an edge cancel: they are the first two, and there are two too many. -/
def IsCancelled (p q : S.HoleItem) : Prop :=
  ∃ (e : C × Bool) (h : L.numCancel e = 2) (h2 : 1 < (L.slots e).card),
    p = L.slotOrigin (.inl ⟨e, ⟨0, by omega⟩⟩) ∧ q = L.slotOrigin (.inl ⟨e, ⟨1, h2⟩⟩)

/-- Two points of black faces are cancelled or are joined sides, in either order. -/
def HoleJoined (p q : S.HoleItem) : Prop :=
  L.IsCancelled p q ∨ L.IsCancelled q p ∨
    ∃ v w, p = .inr v ∧ q = .inr w ∧ L.Joined (.inr v) (.inr w)

theorem HoleJoined.symm {p q : S.HoleItem} (h : L.HoleJoined p q) : L.HoleJoined q p := by
  rcases h with h | h | ⟨v, w, hp, hq, h⟩
  exacts [.inr (.inl h), .inl h, .inr (.inr ⟨w, v, hq, hp, h.symm L⟩)]

theorem IsCancelled.not_joined {p q : S.HoleItem} (h : L.IsCancelled p q) {v : S.Event}
    {r : S.FaceItem} (hr : L.Joined (.inr v) r) : p ≠ .inr v ∧ q ≠ .inr v := by
  obtain ⟨e, -, h2, rfl, rfl⟩ := h
  constructor <;> intro he <;>
    exact L.partner_eq_self_iff.1 ((L.slotOrigin_spec _).2 v he) ⟨r, hr⟩

theorem HoleJoined.eq {p q r : S.HoleItem} (h : L.HoleJoined p q) (h' : L.HoleJoined p r) :
    q = r := by
  have inj : ∀ {e e' : C × Bool} {i : Fin (L.slots e).card} {i' : Fin (L.slots e').card},
      L.slotOrigin (.inl ⟨e, i⟩) = L.slotOrigin (.inl ⟨e', i'⟩) → e = e' ∧ (i : ℕ) = i' := by
    intro e e' i i' h
    have := L.slotOrigin_injective h
    cases this
    exact ⟨rfl, rfl⟩
  rcases h with h | h | ⟨v, w, rfl, rfl, h⟩ <;> rcases h' with h' | h' | ⟨v', w', hp, hq, h'⟩
  · obtain ⟨e, -, h2, rfl, rfl⟩ := h
    obtain ⟨e', -, h2', he, rfl⟩ := h'
    obtain ⟨rfl, -⟩ := inj he
    rfl
  · obtain ⟨e, -, h2, rfl, rfl⟩ := h
    obtain ⟨e', -, h2', -, he⟩ := h'
    exact absurd (inj he).2 zero_ne_one
  · exact absurd hp (h.not_joined L h').1
  · obtain ⟨e, -, h2, rfl, rfl⟩ := h
    obtain ⟨e', -, h2', he, -⟩ := h'
    exact absurd (inj he).2 one_ne_zero
  · obtain ⟨e, -, h2, rfl, rfl⟩ := h
    obtain ⟨e', -, h2', rfl, he⟩ := h'
    obtain ⟨rfl, -⟩ := inj he
    rfl
  · exact absurd hp (h.not_joined L h').2
  · exact absurd rfl (h'.not_joined L h).1
  · exact absurd rfl (h'.not_joined L h).2
  · cases hp
    subst hq
    exact congrArg Sum.inr (Sum.inr_injective (h.eq L h'))

/-- The point cancelled or joined with a point, or the point itself. -/
noncomputable def holePartner (p : S.HoleItem) : S.HoleItem :=
  if h : ∃ q, L.HoleJoined p q then h.choose else p

theorem holePartner_eq {p q : S.HoleItem} (h : L.HoleJoined p q) : L.holePartner p = q := by
  rw [holePartner, dif_pos ⟨q, h⟩]
  exact (⟨q, h⟩ : ∃ q, L.HoleJoined p q).choose_spec.eq L h

theorem holePartner_holePartner (p : S.HoleItem) : L.holePartner (L.holePartner p) = p := by
  by_cases h : ∃ q, L.HoleJoined p q
  · obtain ⟨q, hq⟩ := h
    rw [L.holePartner_eq hq, L.holePartner_eq (hq.symm L)]
  · have : L.holePartner p = p := dif_neg h
    rw [this, this]

/-- The cancelled pairs and the joins as a permutation. -/
noncomputable def holeJoinPerm : Equiv.Perm S.HoleItem :=
  Function.Involutive.toPerm L.holePartner L.holePartner_holePartner

theorem curve_holeMate (p : S.HoleItem) :
    L.Curve (S.holeTop (S.holeMate p)) ↔ L.Curve (S.holeTop p) :=
  (L.curve_step _ _ (.inr (.inr ⟨p, rfl, rfl⟩))).symm

theorem not_curve_holePartner {p : S.HoleItem} (h : ¬ L.Curve (S.holeTop p)) :
    ¬ L.Curve (S.holeTop (L.holePartner p)) := by
  by_cases hp : ∃ q, L.HoleJoined p q
  · obtain ⟨q, hq⟩ := hp
    rw [L.holePartner_eq hq]
    rcases hq with ⟨e, _, _, rfl, rfl⟩ | ⟨e, _, _, rfl, rfl⟩ | ⟨v, w, rfl, rfl, hvw⟩
    · exact (L.slotOrigin_spec _).1
    · exact (L.slotOrigin_spec _).1
    · have := L.not_curve_partner h
      rwa [L.partner_eq hvw] at this
  · rwa [show L.holePartner p = p from dif_neg hp]

theorem holePartner_eq_self_iff {p : S.HoleItem} (hp : ¬ L.Curve (S.holeTop p)) :
    p ∈ Set.range L.holeOrigin ↔ L.holePartner p = p := by
  constructor
  · rintro ⟨x, rfl⟩
    refine dif_neg ?_
    rintro ⟨q, h | h | ⟨v, w, hv, -, h⟩⟩
    · obtain ⟨e, hc, h2, he, -⟩ := h
      rcases x with ⟨e', i⟩ | x <;> have := L.slotOrigin_injective he <;>
        simp only [toSlot, Sum.inl.injEq, reduceCtorEq] at this
      obtain rfl : e' = e := congrArg Sigma.fst this
      simp [Fin.ext_iff] at this
      omega
    · obtain ⟨e, hc, h2, -, he⟩ := h
      rcases x with ⟨e', i⟩ | x <;> have := L.slotOrigin_injective he <;>
        simp only [toSlot, Sum.inl.injEq, reduceCtorEq] at this
      obtain rfl : e' = e := congrArg Sigma.fst this
      simp [Fin.ext_iff] at this
      omega
    · exact L.partner_eq_self_iff.1 ((L.slotOrigin_spec _).2 v hv) ⟨_, h⟩
  · intro hfix
    have hno : ∀ q, ¬ L.HoleJoined p q := fun q hq => by
      have hne : p ≠ q := by
        rintro rfl
        rcases hq with ⟨e, _, _, h, h'⟩ | ⟨e, _, _, h, h'⟩ | ⟨v, w, rfl, hw, hvw⟩
        · cases L.slotOrigin_injective (h.symm.trans h')
        · cases L.slotOrigin_injective (h.symm.trans h')
        · cases hw
          exact hvw.ne L rfl
      exact hne (hfix ▸ (L.holePartner_eq hq).symm ▸ rfl)
    obtain ⟨x, hx⟩ := L.exists_slotOrigin hp fun v hv => L.partner_eq_self_iff.2 fun ⟨r, hr⟩ => by
      obtain ⟨w, rfl⟩ : ∃ w, r = .inr w := by
        rcases hr with ⟨k, a, b, -, h, -⟩ | ⟨k, a, b, h, -, -⟩ <;> exact ⟨_, h⟩
      exact hno (.inr w) (.inr (.inr ⟨v, w, hv, rfl, hr⟩))
    rcases x with ⟨e, i⟩ | v
    swap
    · exact ⟨.inr v, hx⟩
    obtain ⟨h02, hsum⟩ := L.numCancel_spec e
    by_cases hi : L.numCancel e ≤ i
    · refine ⟨.inl ⟨e, ⟨i - L.numCancel e, by have := i.isLt; omega⟩⟩, ?_⟩
      rw [← hx]
      exact congrArg L.slotOrigin (congrArg Sum.inl (congrArg (Sigma.mk e)
        (Fin.ext (Nat.sub_add_cancel hi))))
    · exfalso
      have h2 : L.numCancel e = 2 := by omega
      have hlt : 1 < (L.slots e).card := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show (i : ℕ) ≤ 1 by omega) with h0 | h1
      · exact hno _ (.inl ⟨e, h2, hlt, hx.symm.trans (congrArg L.slotOrigin
          (congrArg Sum.inl (congrArg (Sigma.mk e) (Fin.ext h0)))), rfl⟩)
      · exact hno _ (.inr (.inl ⟨e, h2, hlt, rfl, hx.symm.trans (congrArg L.slotOrigin
          (congrArg Sum.inl (congrArg (Sigma.mk e) (Fin.ext h1))))⟩))

/-- The black faces of a point that comes and of the point it comes from agree. -/
theorem holeCorner_slotOrigin_inl (e : C × Bool) (i : Fin (L.slots e).card) :
    Relation.EqvGen (fun a b => F.under a = b) e (S.holeCorner (L.slotOrigin (.inl ⟨e, i⟩))) := by
  rcases L.slotOrigin_inl_cases e i with
    ⟨j, -, -, -, -, ho⟩ | ⟨j, -, -, -, -, ho⟩ | ⟨p, -, -, ho⟩ <;> rw [ho]
  · exact .refl _
  · exact .rel _ _ rfl
  · exact .refl _

theorem holeCorner_holePartner (p : S.HoleItem) :
    Relation.EqvGen (fun a b => F.under a = b) (S.holeCorner p)
      (S.holeCorner (L.holePartner p)) := by
  by_cases hp : ∃ q, L.HoleJoined p q
  · obtain ⟨q, hq⟩ := hp
    rw [L.holePartner_eq hq]
    rcases hq with ⟨e, _, _, rfl, rfl⟩ | ⟨e, _, _, rfl, rfl⟩ | ⟨v, w, rfl, rfl, hvw⟩
    · exact .trans _ _ _ (.symm _ _ (L.holeCorner_slotOrigin_inl _ _))
        (L.holeCorner_slotOrigin_inl _ _)
    · exact .trans _ _ _ (.symm _ _ (L.holeCorner_slotOrigin_inl _ _))
        (L.holeCorner_slotOrigin_inl _ _)
    · have h := L.faceCorner_partner (.inr v)
      rw [L.partner_eq hvw] at h
      show Relation.EqvGen _ v.1 w.1
      rw [show w.1 = v.1 from h]
      exact .refl _
  · rw [show L.holePartner p = p from dif_neg hp]
    exact .refl _

variable [Finite C]

theorem exists_pushedHoleMate : ∃ g : Equiv.Perm L.pushedMarks.HoleItem,
    IsFirstReturn (S.holeMate.trans L.holeJoinPerm) L.holeOrigin g ∧ (∀ x, g (g x) = x) ∧
      ∀ x, g x ≠ x :=
  exists_joinMate S.holeMate_mate S.holeMate_ne L.holePartner_holePartner
    (L.slotOrigin_injective.comp L.toSlot_injective)
    (Off := fun p => ¬ L.Curve (S.holeTop p)) (fun _ h => fun h' => h ((L.curve_holeMate _).1 h'))
    (fun _ h => L.not_curve_holePartner h) (fun _ => (L.slotOrigin_spec _).1)
    fun _ h => L.holePartner_eq_self_iff h

/-- The chords of the pushed state in black faces. -/
noncomputable def pushedHoleMate : Equiv.Perm L.pushedMarks.HoleItem :=
  L.exists_pushedHoleMate.choose

theorem isFirstReturn_pushedHoleMate :
    IsFirstReturn (S.holeMate.trans L.holeJoinPerm) L.holeOrigin L.pushedHoleMate :=
  L.exists_pushedHoleMate.choose_spec.1

omit [Finite C] in
theorem holeCorner_holeOrigin (x : L.pushedMarks.HoleItem) :
    Relation.EqvGen (fun a b => F.under a = b) (L.pushedMarks.holeCorner x)
      (S.holeCorner (L.holeOrigin x)) := by
  rcases x with ⟨e, i⟩ | ⟨k, i⟩
  · exact L.holeCorner_slotOrigin_inl e _
  · exact .refl _

theorem holeCorner_pushedHoleMate (x : L.pushedMarks.HoleItem) :
    Relation.EqvGen (fun a b => F.under a = b) (L.pushedMarks.holeCorner x)
      (L.pushedMarks.holeCorner (L.pushedHoleMate x)) := by
  let face := fun p : S.HoleItem => Quotient.mk
    (Relation.EqvGen.setoid fun a b => F.under a = b) (S.holeCorner p)
  have h := apply_isFirstReturn L.isFirstReturn_pushedHoleMate (g := face) (fun p =>
    (Quotient.sound (Relation.EqvGen.trans _ _ _ (S.holeMate_same p)
      (L.holeCorner_holePartner (S.holeMate p)))).symm) x
  exact .trans _ _ _ (L.holeCorner_holeOrigin x) (.trans _ _ _ (.symm _ _ (Quotient.exact h))
    (.symm _ _ (L.holeCorner_holeOrigin _)))

/-- The pushed state. -/
noncomputable def pushed : State F where
  toArcSystem := L.pushedSystem
  holeMate := L.pushedHoleMate
  holeMate_mate := L.exists_pushedHoleMate.choose_spec.2.1
  holeMate_ne := L.exists_pushedHoleMate.choose_spec.2.2
  holeMate_same := L.holeCorner_pushedHoleMate

/-- A flip does not raise the size. -/
theorem size_pushed_le : L.pushed.size ≤ S.size :=
  Nat.card_le_card_of_injective L.origin L.origin_injective

end Canon.Flyping.Leaf
