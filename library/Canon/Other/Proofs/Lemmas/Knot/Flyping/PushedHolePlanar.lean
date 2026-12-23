import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedPlanar
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedState

/-!
# The chords of the pushed state do not cross

Round a black face the points of the pushed state come in the order of the points from which they
come. Along an edge these are the front, the letters off the curve and the back; two that cancel
follow each other, as do two joined sides. So contraction keeps the chords from crossing.

## Main results

* `Canon.Flyping.State.isNonCrossing_iff_holeTurn`: not crossing, counted on points alone.
* `Canon.Flyping.Leaf.isFirstReturn_holeTurn_holeOrigin`: the origin keeps the cyclic orders.
* `Canon.Flyping.Leaf.isNonCrossing_pushed`
-/

namespace Canon.Flyping

open Function Relation

variable {C : Type} {F : Frame C}

namespace State

variable [Finite C] (S : State F)

/-- The gaps round black faces. -/
noncomputable def holePerm : Equiv.Perm {g // S.IsHoleGap g} :=
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  Equiv.ofBijective S.holeNext (Finite.injective_iff_bijective.1 S.holeNext_injective)

theorem holePerm_apply (g : {g // S.IsHoleGap g}) : S.holePerm g = S.holeNext g := rfl

theorem exists_holeTurn : ∃ g, IsFirstReturn S.holePerm S.beforeHole g :=
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  exists_isFirstReturn _ S.beforeHole_injective

/-- The next point round a black face. -/
noncomputable def holeTurn : Equiv.Perm S.HoleItem := S.exists_holeTurn.choose

theorem isFirstReturn_holeTurn : IsFirstReturn S.holePerm S.beforeHole S.holeTurn :=
  S.exists_holeTurn.choose_spec

/-- The chords do not cross exactly when those in white faces do not and, in black faces, the
points alone give as many pieces as faces and chords. -/
theorem isNonCrossing_iff_holeTurn :
    S.IsNonCrossing ↔ S.toArcSystem.IsNonCrossing ∧
      2 * classCount (fun a b => (S.holeTurn * S.holeMate) a = b) =
        Nat.card S.HoleItem + 2 * classCount (fun a b => S.holeTurn a = b) := by
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  have hstep : (fun g g' : {g // S.IsHoleGap g} => S.HoleStep g.1 g'.1) = fun g g' =>
      S.HoleSeam g.1 g'.1 ∨
        ∃ p, g = S.beforeHole p ∧ g' = S.holePerm (S.beforeHole (S.holeMate p)) := by
    ext g g'
    refine or_congr Iff.rfl (exists_congr fun p => and_congr ?_ ?_)
    · rw [← S.beforeHole_val, Subtype.ext_iff]
    · rw [Subtype.ext_iff, holePerm_apply, S.holeNext_beforeHole]
  have key := classCount_step_add S.isFirstReturn_holeTurn S.holeMate_mate S.holeSeam_iff
  have hV : classCount (fun a b => S.holePerm a = b) = F.numBlack := S.classCount_holeNext
  refine and_congr Iff.rfl ?_
  rw [hstep]
  omega

end State

namespace Leaf

variable [Finite C] {S : State F} (L : Leaf S)

/-- The gap at a height on a corner, in a black face. -/
abbrev holeCornerGap (k : C × Bool) (a : Fin (S.numEvents k.1 + 1)) : {g // S.IsHoleGap g} :=
  ⟨.corner k a, trivial⟩

/-- The gap at a height on the black side of an edge. -/
abbrev blackGap (e : C × Bool) (a : Fin (S.numLetters e + 1)) : {g // S.IsHoleGap g} :=
  ⟨.blackSide e a, trivial⟩

/-- The gaps before the points off the curve. -/
abbrev offGaps : Set {g // S.IsHoleGap g} :=
  S.beforeHole '' {p | ¬ L.Curve (S.holeTop p)}

/-- The gaps before the points from which the pushed state's come. -/
abbrev keptGaps : Set {g // S.IsHoleGap g} := S.beforeHole '' Set.range L.holeOrigin

omit [Finite C] in
theorem keptGaps_subset : L.keptGaps ⊆ L.offGaps :=
  Set.image_mono fun _ ⟨x, hx⟩ => hx ▸ (L.slotOrigin_spec (L.toSlot x)).1

/-- Down a corner past no point of a set. -/
theorem reaches_corner (k : C × Bool) {K : Set S.HoleItem} {a b : Fin (S.numEvents k.1 + 1)}
    (hab : b ≤ a)
    (h : ∀ l : Fin (S.numEvents k.1), b ≤ l.castSucc → l.succ ≤ a →
      (.inr ⟨k, l⟩ : S.HoleItem) ∉ K) :
    Reaches S.holePerm (S.beforeHole '' K) (holeCornerGap k a) (holeCornerGap k b) := by
  induction a using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hab]; exact .refl _ _ _
  | succ a ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl _ _ _
    have ha : b ≤ a.castSucc := Fin.le_castSucc_iff.2 hlt
    refine Reaches.trans ?_ (ih ha fun l hl hl' => h l hl (hl'.trans Fin.castSucc_lt_succ.le))
    have e : S.holePerm (holeCornerGap k a.succ) = holeCornerGap k a.castSucc := by
      simp [State.holePerm_apply, State.holeNext]
    rw [← e]
    refine .step _ fun ⟨x, hx, hxe⟩ => h a ha le_rfl ?_
    rwa [show (.inr ⟨k, a⟩ : S.HoleItem) = x from
      S.beforeHole_injective ((Subtype.ext rfl).trans hxe.symm)]

/-- Up a side past no point of a set. -/
theorem reaches_black (e : C × Bool) {K : Set S.HoleItem} {a b : Fin (S.numLetters e + 1)}
    (hab : a ≤ b)
    (h : ∀ p : Fin (S.numLetters e), a ≤ p.castSucc → p.succ ≤ b →
      (.inl ⟨e, p⟩ : S.HoleItem) ∉ K) :
    Reaches S.holePerm (S.beforeHole '' K) (blackGap e a) (blackGap e b) := by
  induction b using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hab]; exact .refl _ _ _
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl _ _ _
    have hb : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hlt
    refine (ih hb fun p hp hp' => h p hp (hp'.trans Fin.castSucc_lt_succ.le)).trans ?_
    have e' : S.holePerm (blackGap e b.castSucc) = blackGap e b.succ := by
      simp [State.holePerm_apply, State.holeNext]
    rw [← e']
    refine .step _ fun ⟨x, hx, hxe⟩ => h b hb le_rfl ?_
    rwa [show (.inl ⟨e, b⟩ : S.HoleItem) = x from
      S.beforeHole_injective ((Subtype.ext rfl).trans hxe.symm)]

/-- Across the seam at an over end. -/
theorem reaches_over (k : C × Bool) (K : Set S.HoleItem) :
    Reaches S.holePerm (S.beforeHole '' K) (holeCornerGap k 0) (blackGap k 0) := by
  have e : S.holePerm (holeCornerGap k 0) = blackGap k 0 := by
    simp [State.holePerm_apply, State.holeNext]
  refine e ▸ .step _ fun ⟨x, _, hx⟩ =>
    ((S.holeSeam_iff (holeCornerGap k 0) (blackGap k 0)).1 (Marks.HoleSeam.over k)).2 x hx

/-- Across the seam at an under end. -/
theorem reaches_under (e : C × Bool) (K : Set S.HoleItem) :
    Reaches S.holePerm (S.beforeHole '' K) (blackGap e (Fin.last _))
      (holeCornerGap (F.under e) (Fin.last _)) := by
  have en : S.holePerm (blackGap e (Fin.last _)) = holeCornerGap (F.under e) (Fin.last _) := by
    simp [State.holePerm_apply, State.holeNext]
  refine en ▸ .step _ fun ⟨x, _, hx⟩ =>
    ((S.holeSeam_iff (blackGap e (Fin.last _)) (holeCornerGap (F.under e) (Fin.last _))).1
      (Marks.HoleSeam.under e)).2 x hx

open Classical in
/-- The place in the state before the point with a number on an edge, or after all of them. -/
noncomputable def slotGap (e : C × Bool) : Fin ((L.slots e).card + 1) → {g // S.IsHoleGap g} :=
  Fin.lastCases
    (if h : ∃ l, L.IsBackEnd (F.under e) l then holeCornerGap (F.under e) h.choose.castSucc
      else holeCornerGap (F.under e) (Fin.last _))
    fun s => S.beforeHole (L.slotOrigin (.inl ⟨e, s⟩))

omit [Finite C] in
theorem slotGap_castSucc (e : C × Bool) (s : Fin (L.slots e).card) :
    L.slotGap e s.castSucc = S.beforeHole (L.slotOrigin (.inl ⟨e, s⟩)) := by
  simp [slotGap]

omit [Finite C] in
theorem slotGap_last {e : C × Bool} :
    (∀ l, L.IsBackEnd (F.under e) l →
      L.slotGap e (Fin.last _) = holeCornerGap (F.under e) l.castSucc) ∧
    ((∀ l, ¬ L.IsBackEnd (F.under e) l) →
      L.slotGap e (Fin.last _) = holeCornerGap (F.under e) (Fin.last _)) := by
  refine ⟨fun l hl => ?_, fun h => ?_⟩
  · have he : ∃ l, L.IsBackEnd (F.under e) l := ⟨l, hl⟩
    simp only [slotGap, Fin.lastCases_last, dif_pos he]
    rw [Option.some_injective _ (he.choose_spec.1.symm.trans hl.1)]
  · simp only [slotGap, Fin.lastCases_last]
    exact dif_neg fun ⟨l, hl⟩ => h l hl

/-- Up a side from a height to the next point that comes to it. -/
theorem reaches_letters (e : C × Bool) {a : Fin (S.numLetters e + 1)}
    {n : Fin ((L.slots e).card + 1)} (hn : ∀ s, (L.slot e s : ℕ) ≤ a ↔ s.castSucc < n) :
    Reaches S.holePerm L.offGaps (blackGap e a) (L.slotGap e n) := by
  have hlet : ∀ p : Fin (S.numLetters e), ¬ L.Curve (S.holeTop (.inl ⟨e, p⟩)) →
      ∃ s, (L.slot e s : ℕ) = p + 1 := fun p hp => by
    obtain ⟨s, hs⟩ := L.exists_slot (e := e) (n := ⟨p + 1, by omega⟩) (.inr (.inr ⟨p, rfl, hp⟩))
    exact ⟨s, congrArg Fin.val hs⟩
  induction n using Fin.lastCases with
  | last =>
    have hall : ∀ s, (L.slot e s : ℕ) ≤ a := fun s => (hn s).2 (Fin.castSucc_lt_last s)
    have hnone : ∀ l, ¬ L.IsBackEnd (F.under e) l := fun l hl => by
      obtain ⟨s, hs⟩ := L.exists_slot (e := e) (n := Fin.last _)
        (.inr (.inl ⟨rfl, l, hl.1, hl.2.1, hl.2.2⟩))
      have := hall s
      have := a.isLt
      simp [hs] at *
      omega
    rw [L.slotGap_last.2 hnone]
    refine (reaches_black e (Fin.le_last _) fun p hp _ hk => ?_).trans (reaches_under e _)
    obtain ⟨s, hs⟩ := hlet p hk
    have := hall s
    have := Fin.le_def.1 hp
    simp at this
    omega
  | cast n =>
    have ha : ¬ (L.slot e n : ℕ) ≤ a := fun h => lt_irrefl _ ((hn n).1 h)
    have hup : ∀ b : Fin (S.numLetters e + 1), (b : ℕ) < L.slot e n → a ≤ b →
        Reaches S.holePerm L.offGaps (blackGap e a) (blackGap e b) := fun b hb hab =>
      reaches_black e hab fun p hp hp' hk => by
        obtain ⟨s, hs⟩ := hlet p hk
        have hsn : s < n := (L.slot_strictMono e).lt_iff_lt.1 (Fin.lt_def.2 (by
          have := Fin.le_def.1 hp'; simp at this; omega))
        have := (hn s).2 (Fin.castSucc_lt_castSucc_iff.2 hsn)
        have := Fin.le_def.1 hp
        simp at this
        omega
    rw [L.slotGap_castSucc]
    rcases L.slotOrigin_inl_cases e n with
      ⟨j, h0, -, -, -, ho⟩ | ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨p, h0, -, ho⟩ <;> rw [ho]
    · omega
    · refine (hup (Fin.last _) (by simp [h0]) (Fin.le_last _)).trans
        ((reaches_under e _).trans ?_)
      refine reaches_corner (F.under e) (b := j.succ) (Fin.le_last _) fun x hx _ hk => hk ?_
      exact IsBackEnd.curve_above L ⟨hj, hr, hσ⟩ (F.under e).2 (Fin.succ_le_castSucc_iff.1 hx)
    · exact hup p.castSucc (by simp [h0]) (Fin.le_def.2 (by simp; omega))

/-- From after a point that comes to an edge to the next one, past none off the curve. -/
theorem reaches_next_slot (e : C × Bool) (s : Fin (L.slots e).card) :
    Reaches S.holePerm L.offGaps (S.holePerm (S.beforeHole (L.slotOrigin (.inl ⟨e, s⟩))))
      (L.slotGap e s.succ) := by
  have hs : ∀ s', (L.slot e s' : ℕ) ≤ L.slot e s ↔ s'.castSucc < s.succ := fun s' => by
    rw [Fin.castSucc_lt_succ_iff, ← (L.slot_strictMono e).le_iff_le, Fin.le_def]
  rcases L.slotOrigin_inl_cases e s with
    ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨p, h0, -, ho⟩ <;> rw [ho]
  · rw [show S.holePerm (S.beforeHole (.inr ⟨e, j⟩)) = holeCornerGap e j.castSucc from
      Subtype.ext (S.holeNext_beforeHole _)]
    refine (reaches_corner e (K := {p | ¬ L.Curve (S.holeTop p)}) (Fin.zero_le _)
      fun x _ hx hk => hk ?_).trans
      ((reaches_over e _).trans (L.reaches_letters e fun s' => ?_))
    · exact IsFrontEnd.curve_below L ⟨hj, hr, hσ⟩ e.2 (Fin.succ_le_castSucc_iff.1 hx)
    · simpa [h0] using hs s'
  · rw [show S.holePerm (S.beforeHole (.inr ⟨F.under e, j⟩)) =
      holeCornerGap (F.under e) j.castSucc from Subtype.ext (S.holeNext_beforeHole _)]
    have hlast : s.succ = Fin.last _ := by
      refine le_antisymm (Fin.le_last _) (not_lt.1 fun h => ?_)
      have := L.slot_strictMono e (show s < ⟨s + 1, by simpa [Fin.lt_def] using h⟩ from
        Nat.lt_succ_self _)
      rw [Fin.lt_def, h0] at this
      omega
    rw [hlast, L.slotGap_last.1 j ⟨hj, hr, hσ⟩]
    exact .refl _ _ _
  · rw [show S.holePerm (S.beforeHole (.inl ⟨e, p⟩)) = blackGap e p.succ from
      Subtype.ext (S.holeNext_beforeHole _)]
    exact L.reaches_letters e fun s' => by simpa [h0] using hs s'

open Classical in
/-- The place in the state of a gap of the pushed state. -/
noncomputable def holeGapOrigin : {g // L.pushed.IsHoleGap g} → {g // S.IsHoleGap g}
  | ⟨.corner k i, _⟩ =>
    i.cases (if h : ∃ l, L.IsFrontEnd k l then holeCornerGap k h.choose.succ else blackGap k 0)
      fun j => S.beforeHole (L.holeOrigin (.inr ⟨k, j⟩))
  | ⟨.blackSide e i, _⟩ => L.slotGap e ⟨i + L.numCancel e, by
      have h := i.isLt
      have := (L.numCancel_spec e).2
      change (i : ℕ) < L.pushedMarks.numLetters e + 1 at h
      omega⟩
  | ⟨.whiteSide _ _, h⟩ => False.elim h

theorem holeGapOrigin_zero {k : C × Bool} :
    (∀ l, L.IsFrontEnd k l → L.holeGapOrigin ⟨.corner k 0, trivial⟩ = holeCornerGap k l.succ) ∧
    ((∀ l, ¬ L.IsFrontEnd k l) → L.holeGapOrigin ⟨.corner k 0, trivial⟩ = blackGap k 0) := by
  refine ⟨fun l hl => ?_, fun h => ?_⟩
  · have he : ∃ l, L.IsFrontEnd k l := ⟨l, hl⟩
    simp only [holeGapOrigin, Fin.cases_zero, dif_pos he]
    rw [Option.some_injective _ (he.choose_spec.1.symm.trans hl.1)]
  · simp only [holeGapOrigin, Fin.cases_zero]
    exact dif_neg fun ⟨l, hl⟩ => h l hl

theorem holeGapOrigin_succ (k : C × Bool) (j : Fin (L.pushed.numEvents k.1)) :
    L.holeGapOrigin ⟨.corner k j.succ, trivial⟩ =
      holeCornerGap k (L.stayingOrigin k j).succ := by
  simp only [holeGapOrigin]
  rfl

/-- The kept sides of events in a corner are the front, the back and those of pushed events. -/
theorem keptHole_cases {k : C × Bool} {l : Fin (S.numEvents k.1)}
    (h : (.inr ⟨k, l⟩ : S.HoleItem) ∈ Set.range L.holeOrigin) :
    L.IsFrontEnd k l ∨ L.IsBackEnd k l ∨ ∃ i, L.stayingOrigin k i = l := by
  obtain ⟨x, hx⟩ := h
  unfold holeOrigin at hx
  rcases hy : L.toSlot x with ⟨e, s⟩ | ⟨k', i⟩ <;> rw [hy] at hx
  · rcases L.slotOrigin_inl_cases e s with
      ⟨j, -, hj, hr, hσ, ho⟩ | ⟨j, -, hj, hr, hσ, ho⟩ | ⟨p, -, -, ho⟩ <;> rw [ho] at hx <;>
      cases hx
    · exact .inl ⟨hj, hr, hσ⟩
    · exact .inr (.inl ⟨hj, hr, hσ⟩)
  · change (.inr ⟨k', L.stayingOrigin k' i⟩ : S.HoleItem) = _ at hx
    cases hx
    exact .inr (.inr ⟨i, rfl⟩)

/-- Down a corner from a height to the place of a gap of the pushed state. -/
theorem reaches_down (k : C × Bool) {a : Fin (S.numEvents k.1 + 1)}
    {i : Fin (L.pushed.numEvents k.1 + 1)}
    (hi : ∀ i' : Fin (L.pushed.numEvents k.1), a < (L.stayingOrigin k i').succ ↔ i < i'.succ)
    (hfront : ∀ l, L.IsFrontEnd k l → l.succ ≤ a)
    (hback : ∀ l, L.IsBackEnd k l → a < l.succ) :
    Reaches S.holePerm L.keptGaps (holeCornerGap k a) (L.holeGapOrigin ⟨.corner k i, trivial⟩) := by
  induction i using Fin.cases with
  | zero =>
    have habove : ∀ i', a < (L.stayingOrigin k i').succ := fun i' =>
      (hi i').2 (Fin.succ_pos i')
    by_cases h : ∃ l, L.IsFrontEnd k l
    · obtain ⟨l, hl⟩ := h
      rw [L.holeGapOrigin_zero.1 l hl]
      refine reaches_corner k (hfront l hl) fun x hx hx' hk => ?_
      rcases L.keptHole_cases hk with h | h | ⟨i', rfl⟩
      · obtain rfl := Option.some_injective _ (h.1.symm.trans hl.1)
        exact (hx.trans_lt (Fin.castSucc_lt_succ (i := x))).false
      · exact (hx'.trans_lt (hback x h)).false
      · exact (hx'.trans_lt (habove i')).false
    · rw [L.holeGapOrigin_zero.2 fun l hl => h ⟨l, hl⟩]
      refine (reaches_corner k (Fin.zero_le _) fun x _ hx' hk => ?_).trans (reaches_over k _)
      rcases L.keptHole_cases hk with h' | h' | ⟨i', rfl⟩
      · exact h ⟨x, h'⟩
      · exact (hx'.trans_lt (hback x h')).false
      · exact (hx'.trans_lt (habove i')).false
  | succ i =>
    rw [L.holeGapOrigin_succ]
    refine reaches_corner k (not_lt.1 fun h => lt_irrefl _ ((hi i).1 h)) fun x hx hx' hk => ?_
    have hix : L.stayingOrigin k i < x := Fin.succ_le_castSucc_iff.1 hx
    rcases L.keptHole_cases hk with h | h | ⟨i', rfl⟩
    · exact (hix.trans (h.lt_stayingOrigin L i)).false
    · exact (hx'.trans_lt (hback x h)).false
    · exact (hx'.trans_lt ((hi i').2 (Fin.succ_lt_succ_iff.2
        ((L.stayingOrigin_strictMono k).lt_iff_lt.1 hix)))).false

/-- Past the points that cancel, to the first one kept. -/
theorem reaches_cancelled (k : C × Bool) (n : ℕ) (hn : n ≤ L.numCancel k) :
    Reaches S.holePerm L.keptGaps (L.holeGapOrigin ⟨.corner k 0, trivial⟩)
      (L.slotGap k ⟨n, by have := (L.numCancel_spec k).2; omega⟩) := by
  induction n with
  | zero =>
    by_cases h : ∃ l, L.IsFrontEnd k l
    · obtain ⟨l, hl⟩ := h
      obtain ⟨s, hs⟩ := L.exists_slot (e := k) (n := 0) (.inl ⟨rfl, l, hl.1, hl.2.1, hl.2.2⟩)
      have h0 : (⟨0, by have := (L.numCancel_spec k).2; omega⟩ : Fin ((L.slots k).card + 1)) =
          s.castSucc := by
        refine Fin.ext ?_
        show 0 = (s : ℕ)
        by_contra hne
        have := L.slot_strictMono k (show (⟨0, s.pos⟩ : Fin _) < s from
          Nat.pos_of_ne_zero (Ne.symm hne))
        rw [Fin.lt_def, hs] at this
        simp at this
      rw [h0, L.slotGap_castSucc, L.holeGapOrigin_zero.1 l hl]
      rcases L.slotOrigin_inl_cases k s with
        ⟨j, -, hj, -, -, ho⟩ | ⟨j, h1, -, -, -, -⟩ | ⟨p, h1, -, -⟩
      · rw [ho, Option.some_injective _ (hj.symm.trans hl.1)]
        exact .refl _ _ _
      · simp [hs] at h1
      · simp [hs] at h1
    · rw [L.holeGapOrigin_zero.2 fun l hl => h ⟨l, hl⟩]
      refine (L.reaches_letters k fun s => ?_).mono L.keptGaps_subset
      refine iff_of_false (fun hs => ?_) (Fin.not_lt_zero _)
      rcases L.slot_cases k s with ⟨-, j, hj⟩ | ⟨h1, -⟩ | ⟨p, h1, -⟩
      · exact h ⟨j, hj⟩
      all_goals simp only [Fin.val_zero] at hs; omega
  | succ n ih =>
    refine (ih (by omega)).trans ?_
    let s : Fin (L.slots k).card := ⟨n, by have := (L.numCancel_spec k).2; omega⟩
    change Reaches _ _ (L.slotGap k s.castSucc) (L.slotGap k s.succ)
    rw [L.slotGap_castSucc]
    refine (Reaches.step _ ?_).trans ((L.reaches_next_slot k s).mono L.keptGaps_subset)
    rintro ⟨-, ⟨x, rfl⟩, hxe⟩
    have hx := L.slotOrigin_injective (S.beforeHole_injective hxe)
    rcases x with ⟨e, i⟩ | v <;> simp only [toSlot, Sum.inl.injEq, reduceCtorEq] at hx
    obtain rfl : e = k := congrArg Sigma.fst hx
    simp [s, Fin.ext_iff] at hx
    omega

/-- **The origin keeps the cyclic orders.** Round the black faces of the state the origins of the
points of the pushed state come in their order. -/
theorem isFirstReturn_holeTurn_holeOrigin :
    IsFirstReturn S.holePerm (S.beforeHole ∘ L.holeOrigin) L.pushed.holeTurn := by
  refine isFirstReturn_of_map L.pushed.isFirstReturn_holeTurn
    (S.beforeHole_injective.comp (L.slotOrigin_injective.comp L.toSlot_injective))
    L.holeGapOrigin ?_ ?_ ?_
  · rintro (⟨e, i⟩ | ⟨k, i⟩)
    · change Fin (L.pushedMarks.numLetters e) at i
      exact L.slotGap_castSucc e ⟨i + L.numCancel e, by
        have := (L.numCancel_spec e).2
        have := i.isLt
        omega⟩
    · exact L.holeGapOrigin_succ k i
  · -- from a point to the next gap
    intro x
    show Reaches _ (Set.range (S.beforeHole ∘ L.holeOrigin)) _ _
    rw [Set.range_comp]
    rcases x with ⟨e, i⟩ | ⟨k, i⟩
    · change Fin (L.pushedMarks.numLetters e) at i
      have hn : L.pushed.holePerm (L.pushed.beforeHole (.inl ⟨e, i⟩)) =
          ⟨.blackSide e i.succ, trivial⟩ :=
        Subtype.ext (L.pushed.holeNext_beforeHole _)
      refine (congrArg (Reaches _ _ _) (congrArg L.holeGapOrigin hn)).mpr ?_
      convert (L.reaches_next_slot e _).mono L.keptGaps_subset using 1
      · rfl
      · simp only [holeGapOrigin]
        congr 1
        refine Fin.ext ?_
        simp
        omega
    · change Fin (L.pushed.numEvents k.1) at i
      have hn : L.pushed.holePerm (L.pushed.beforeHole (.inr ⟨k, i⟩)) =
          ⟨.corner k i.castSucc, trivial⟩ :=
        Subtype.ext (L.pushed.holeNext_beforeHole _)
      refine (congrArg (Reaches _ _ _) (congrArg L.holeGapOrigin hn)).mpr ?_
      have e₁ : S.holePerm ((S.beforeHole ∘ L.holeOrigin) (.inr ⟨k, i⟩)) =
          holeCornerGap k (L.stayingOrigin k i).castSucc :=
        Subtype.ext (S.holeNext_beforeHole _)
      rw [e₁]
      refine L.reaches_down k (fun i' => ?_) (fun l hl => ?_) fun l hl => ?_
      · rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_succ_iff]
        exact (L.stayingOrigin_strictMono k).le_iff_le
      · exact Fin.succ_le_castSucc_iff.2 (hl.lt_stayingOrigin L i)
      · exact Fin.castSucc_lt_succ_iff.2 (hl.stayingOrigin_lt L i).le
  · -- across the seams
    rintro ⟨g, hg⟩ hfree
    show Reaches _ (Set.range (S.beforeHole ∘ L.holeOrigin)) _ _
    rw [Set.range_comp]
    cases g with
    | whiteSide _ _ => exact hg.elim
    | corner k i =>
      induction i using Fin.cases with
      | succ i => exact absurd ⟨.inr ⟨k, i⟩, rfl⟩ hfree
      | zero =>
        have hn : L.pushed.holePerm ⟨.corner k 0, hg⟩ = ⟨.blackSide k 0, trivial⟩ := by
          simp [State.holePerm_apply, State.holeNext]
        refine (congrArg (Reaches _ _ _) (congrArg L.holeGapOrigin hn)).mpr ?_
        convert L.reaches_cancelled k _ le_rfl using 1
        simp [holeGapOrigin]
    | blackSide e i =>
      induction i using Fin.lastCases with
      | cast i => exact absurd ⟨.inl ⟨e, i⟩, rfl⟩ hfree
      | last =>
        have hn : L.pushed.holePerm ⟨.blackSide e (Fin.last _), hg⟩ =
            ⟨.corner (F.under e) (Fin.last _), trivial⟩ := by
          simp [State.holePerm_apply, State.holeNext]
        refine (congrArg (Reaches _ _ _) (congrArg L.holeGapOrigin hn)).mpr ?_
        have hlast :
            L.holeGapOrigin ⟨.blackSide e (Fin.last _), hg⟩ = L.slotGap e (Fin.last _) := by
          simp only [holeGapOrigin]
          exact congrArg _ (Fin.ext (L.numCancel_spec e).2)
        rw [hlast]
        by_cases h : ∃ l, L.IsBackEnd (F.under e) l
        · obtain ⟨l, hl⟩ := h
          rw [L.slotGap_last.1 l hl]
          refine L.reaches_down _ (fun i' => ?_) (fun l' hl' => ?_) fun l' hl' => ?_
          · exact iff_of_false (fun h => ((Fin.castSucc_lt_succ_iff.1 h).trans_lt
              (hl.stayingOrigin_lt L i')).false) (Fin.le_last _).not_gt
          · exact Fin.succ_le_castSucc_iff.2 (hl'.lt_back L hl)
          · obtain rfl := Option.some_injective _ (hl'.1.symm.trans hl.1)
            exact Fin.castSucc_lt_succ
        · rw [L.slotGap_last.2 fun l hl => h ⟨l, hl⟩]
          exact L.reaches_down _
            (fun i' => iff_of_false (Fin.le_last _).not_gt (Fin.le_last _).not_gt)
            (fun _ _ => Fin.le_last _) fun l' hl' => absurd ⟨l', hl'⟩ h

/-- **The pushed state is planar:** its chords in faces of both colours do not cross. -/
theorem isNonCrossing_pushed (hS : S.IsNonCrossing) : L.pushed.IsNonCrossing := by
  rw [State.isNonCrossing_iff_holeTurn] at hS ⊢
  refine ⟨L.isNonCrossing_pushedSystem hS.1, le_antisymm (two_mul_classCount_mul_le _
    L.pushed.holeMate_mate L.pushed.holeMate_ne) ?_⟩
  refine two_mul_classCount_contract (f := L.holeOrigin) (J := L.holeJoinPerm)
    (D := {p | L.Curve (S.holeTop p)}) S.holeMate_mate S.holeMate_ne L.holePartner_holePartner
    (fun p hp => (L.curve_holeMate p).2 hp) (fun p hp => dif_neg ?_) (fun p hp => ?_)
    (fun p => ?_) (S.isFirstReturn_holeTurn.of_comp L.isFirstReturn_holeTurn_holeOrigin)
    L.isFirstReturn_pushedHoleMate hS.2.ge
  · -- no point on the curve is joined or cancelled
    rintro ⟨q, ⟨e, _, _, rfl, -⟩ | ⟨e, _, _, -, rfl⟩ | ⟨v, w, rfl, -, h⟩⟩
    · exact (L.slotOrigin_spec _).1 hp
    · exact (L.slotOrigin_spec _).1 hp
    · rcases h with h | h
      exacts [(L.not_curve_of_isJoin h).1 hp, (L.not_curve_of_isJoin h).2 hp]
  · -- between two that are joined or cancel all is on the curve
    have hp' : ∃ q, L.HoleJoined p q := not_not.1 fun h => hp (dif_neg h)
    obtain ⟨q, hq⟩ := hp'
    have hJ : L.holeJoinPerm p = q := L.holePartner_eq hq
    obtain ⟨a, b, hab, hreach⟩ : ∃ a b, ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ∧
        Reaches S.holePerm L.offGaps (S.holePerm (S.beforeHole a)) (S.beforeHole b) := by
      have cancel : ∀ {p q}, L.IsCancelled p q →
          Reaches S.holePerm L.offGaps (S.holePerm (S.beforeHole p)) (S.beforeHole q) := by
        rintro _ _ ⟨e, -, h2, rfl, rfl⟩
        rw [← L.slotGap_castSucc e ⟨1, h2⟩]
        exact L.reaches_next_slot e ⟨0, by omega⟩
      have join : ∀ {v w : S.Event}, L.IsJoin (.inr v) (.inr w) →
          Reaches S.holePerm L.offGaps (S.holePerm (S.beforeHole (.inr w)))
            (S.beforeHole (.inr v)) := by
        rintro v w ⟨k, j, j', hv, hw, hs, hn, -, -⟩
        cases hv; cases hw
        rw [show S.holePerm (S.beforeHole (.inr ⟨k, j'⟩)) = holeCornerGap k j'.castSucc from
          Subtype.ext (S.holeNext_beforeHole _)]
        exact reaches_corner k (b := j.succ) (Fin.succ_le_castSucc_iff.2 (L.nextEnd_spec hn).2.1)
          fun x hx hx' hk => hk (L.curve_between hs hn (Fin.succ_le_castSucc_iff.1 hx)
            (Fin.succ_le_castSucc_iff.1 hx'))
      rcases hq with h | h | ⟨v, w, rfl, rfl, h | h⟩
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, cancel h⟩, ⟨_, _, .inr ⟨rfl, rfl⟩, cancel h⟩,
        ⟨_, _, .inr ⟨rfl, rfl⟩, join h⟩, ⟨_, _, .inl ⟨rfl, rfl⟩, join h⟩]
    obtain ⟨l, hl, hli⟩ := hreach.iterate S.isFirstReturn_holeTurn
    exact ⟨a, b, l, hJ.symm ▸ hab, hl, fun i hi =>
      not_not.1 fun h => hli i hi ⟨_, h, rfl⟩⟩
  · refine ⟨?_, fun ⟨h1, h2⟩ => (L.holePartner_eq_self_iff h1).2 h2⟩
    rintro ⟨x, rfl⟩
    have h := (L.slotOrigin_spec (L.toSlot x)).1
    exact ⟨h, (L.holePartner_eq_self_iff h).1 ⟨x, rfl⟩⟩

end Leaf

end Canon.Flyping
