import Canon.Other.Proofs.Lemmas.Knot.Flyping.DoublePerm
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedPlanar
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedUnion

/-!
# The orders of the kept arcs and the pushed system side by side

Each point of the union is one of the two neighbours of a point of the state: a kept point the
one off the side of its copy, a pushed one the copy of the point it comes from. Round the white
faces they come in the same cyclic orders.

## Main results

* `Canon.Flyping.Leaf.CopySide.isFirstReturn_faceTurn_double`: the union keeps the doubled orders.
-/

namespace Canon.Flyping

open Function Relation

namespace Leaf.CopySide

open scoped Classical

variable {C : Type} {F : Frame C} {S : State F} {L : Leaf S} {keep : S.FaceItem → Bool}
  (K : L.CopySide keep) [Finite C]
include K

/-- The point of the doubled state that a point of the union is: a kept point off its copy's
side, or the copy of the origin of a pushed one. -/
noncomputable def doubleItem (x : K.union.FaceItem) : S.FaceItem × Bool :=
  Sum.elim (fun p => (p.1, !K.side p.1)) (fun y => (L.origin y, K.side (L.origin y)))
    (K.partEquiv x)

theorem doubleItem_injective : Injective K.doubleItem := by
  intro x x' h
  unfold doubleItem at h
  refine K.partEquiv.injective ?_
  rcases hx : K.partEquiv x with p | y <;> rcases hx' : K.partEquiv x' with p' | y' <;>
    simp only [hx, hx', Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · rw [Subtype.ext h.1]
  · exact absurd h.2 (by rw [h.1]; simp)
  · exact absurd h.2 (by rw [h.1]; simp)
  · rw [L.origin_injective h.1]

/-- The gaps of the doubled state. -/
noncomputable abbrev turn2 : Equiv.Perm ({g // S.IsFaceGap g} × Bool) :=
  doublePerm S.toArcSystem.facePerm

/-- The gap before a point of the doubled state. -/
abbrev before2 (y : S.FaceItem × Bool) : {g // S.IsFaceGap g} × Bool :=
  Prod.map S.beforeGap (id : Bool → Bool) y

/-- The gaps before the points of the union. -/
abbrev keptGaps2 : Set ({g // S.IsFaceGap g} × Bool) := Set.range (before2 ∘ K.doubleItem)

/-- The doubled gaps along a corner, by height. -/
def cornerPath (k : C × Bool) (h : ℕ) : {g // S.IsFaceGap g} × Bool :=
  (cornerGap k ⟨min (h / 2) (S.numEvents k.1), by omega⟩, decide (h % 2 = 1))

/-- The doubled gaps along a white side, from the under end. -/
def sidePath (e : C × Bool) (d : ℕ) : {g // S.IsFaceGap g} × Bool :=
  (sideGap e ⟨S.numEnds e - d / 2, by omega⟩, decide (d % 2 = 1))

omit K [Finite C] in
theorem before2_event (k : C × Bool) (l : Fin (S.numEvents k.1)) (b : Bool) :
    before2 (.inr ⟨k, l⟩, b) = cornerPath (S := S) k (2 * l + b.toNat) := by
  refine Prod.ext (Subtype.ext (congrArg (Marks.Gap.corner k) (Fin.ext ?_))) ?_
  · cases b <;> simp
    omega
  · cases b <;> simp [cornerPath]

omit K [Finite C] in
theorem before2_end (e : C × Bool) (p : Fin (S.numEnds e)) (b : Bool) :
    before2 (.inl ⟨e, p⟩, b) = sidePath (S := S) e (2 * (S.numEnds e - 1 - p) + b.toNat) := by
  refine Prod.ext (Subtype.ext (congrArg (Marks.Gap.whiteSide e) (Fin.ext ?_))) ?_
  · cases b <;> simp <;> omega
  · cases b <;> simp [sidePath]

omit K in
theorem turn2_cornerPath {k : C × Bool} {h : ℕ} (hh : h ≤ 2 * S.numEvents k.1) :
    turn2 (cornerPath (S := S) k h) = cornerPath k (h + 1) := by
  rcases Nat.even_or_odd' h with ⟨i, rfl | rfl⟩
  · have : (2 * i + 1) / 2 = i := by omega
    simp [cornerPath, doublePerm_apply, this]
  · have hi : i < S.numEvents k.1 := by omega
    have e : S.toArcSystem.facePerm (cornerGap k (⟨i, hi⟩ : Fin (S.numEvents k.1)).castSucc) =
        cornerGap k (⟨i, hi⟩ : Fin (S.numEvents k.1)).succ := by
      simp only [ArcSystem.facePerm_apply, ArcSystem.faceNext, Fin.lastCases_castSucc]
    have e1 : (2 * i + 1) / 2 = i := by omega
    have e2 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
    have e4 : (2 * i + 1 + 1) % 2 = 0 := by omega
    simpa [cornerPath, doublePerm_apply, e1, e2, e4, Nat.min_eq_left hi.le,
      Nat.min_eq_left (show i + 1 ≤ S.numEvents k.1 from hi)] using e

omit K in
theorem turn2_sidePath {e : C × Bool} {d : ℕ} (hd : d ≤ 2 * S.numEnds e) :
    turn2 (sidePath (S := S) e d) = sidePath e (d + 1) := by
  rcases Nat.even_or_odd' d with ⟨i, rfl | rfl⟩
  · have : (2 * i + 1) / 2 = i := by omega
    simp [sidePath, doublePerm_apply, this]
  · have hi : S.numEnds e - (i + 1) < S.numEnds e := by omega
    have e' : S.toArcSystem.facePerm (sideGap e (⟨_, hi⟩ : Fin (S.numEnds e)).succ) =
        sideGap e (⟨_, hi⟩ : Fin (S.numEnds e)).castSucc := by
      simp [ArcSystem.facePerm_apply, ArcSystem.faceNext]
    have e1 : (2 * i + 1) / 2 = i := by omega
    have e2 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
    have e3 : S.numEnds e - (i + 1) + 1 = S.numEnds e - i := by omega
    have e4 : (2 * i + 1 + 1) % 2 = 0 := by omega
    simpa [sidePath, doublePerm_apply, e1, e2, e3, e4] using e'

omit K in
theorem turn2_cornerPath_last (e : C × Bool) :
    turn2 (cornerPath (S := S) (F.under e) (2 * S.numEvents (F.under e).1 + 1)) = sidePath e 0 := by
  have e1 : (2 * S.numEvents (F.under e).1 + 1) / 2 = S.numEvents (F.under e).1 := by omega
  have en : S.toArcSystem.facePerm (cornerGap (F.under e) (Fin.last _)) =
      sideGap e (Fin.last _) := by
    refine Subtype.ext ?_
    simp only [ArcSystem.facePerm_apply, ArcSystem.faceNext, Fin.lastCases_last]
    exact S.whiteSide_symm_under e
  simpa [cornerPath, sidePath, doublePerm_apply, e1, Fin.last] using en

omit K in
theorem turn2_sidePath_last (e : C × Bool) :
    turn2 (sidePath (S := S) e (2 * S.numEnds e + 1)) = cornerPath (Frame.flip e) 0 := by
  have e1 : (2 * S.numEnds e + 1) / 2 = S.numEnds e := by omega
  have en : S.toArcSystem.facePerm (sideGap e 0) = cornerGap (Frame.flip e) 0 := by
    simp [ArcSystem.facePerm_apply, ArcSystem.faceNext]
  refine Prod.ext ?_ ?_
  · simp [sidePath, doublePerm_apply, e1]
    exact en.trans (Subtype.ext rfl)
  · simp [sidePath, cornerPath, doublePerm_apply]

/-- The height of an event of the union in its corner of the doubled state. -/
noncomputable def height (k : C × Bool) (i : Fin (K.union.numEvents k.1)) : ℕ :=
  match K.eventEquiv k.1 i with
  | .inl j => 2 * j.1 + (!K.side (.inr ⟨k, j.1⟩)).toNat
  | .inr i => 2 * L.stayingOrigin k i + (K.side (.inr ⟨k, L.stayingOrigin k i⟩)).toNat

theorem doubleItem_inr (k : C × Bool) (i : Fin (K.union.numEvents k.1)) :
    ∃ l b, K.doubleItem (.inr ⟨k, i⟩) = (.inr ⟨k, l⟩, b) ∧
      K.height k i = 2 * (l : ℕ) + b.toNat := by
  unfold doubleItem height
  rcases h : K.eventEquiv k.1 i with j | i' <;>
    refine ⟨_, _, ?_, rfl⟩ <;> simp [partEquiv, part, h]
  exact ⟨rfl, rfl⟩

theorem before2_inr (k : C × Bool) (i : Fin (K.union.numEvents k.1)) :
    before2 (K.doubleItem (.inr ⟨k, i⟩)) = cornerPath k (K.height k i) := by
  obtain ⟨l, b, h, h'⟩ := K.doubleItem_inr k i
  rw [h, before2_event, h']

theorem height_lt (k : C × Bool) (i : Fin (K.union.numEvents k.1)) :
    K.height k i < 2 * S.numEvents k.1 := by
  obtain ⟨l, b, -, h⟩ := K.doubleItem_inr k i
  have := l.isLt
  cases b <;> simp at h <;> omega

/-- The rank of an endpoint of the union on its side, from the under end. -/
noncomputable def rank (e : C × Bool) (i : Fin (K.union.numEnds e)) : ℕ :=
  match K.endEquiv e i with
  | .inl p => 1 + (2 * (S.numEnds e - 1 - p.1) + (!K.side (.inl ⟨e, p.1⟩)).toNat)
  | .inr i =>
    if h0 : (L.place e i : ℕ) = 0 then 2 * S.numEnds e + 2
    else if h1 : (L.place e i : ℕ) = S.numEnds e + 1 then 0
    else 1 + (2 * (S.numEnds e - (L.place e i : ℕ)) + (K.side (.inl ⟨e, ⟨(L.place e i : ℕ) - 1, by
      have := (L.place e i).isLt; omega⟩⟩)).toNat)

theorem doubleItem_inl_cases (e : C × Bool) (i : Fin (K.union.numEnds e)) :
    (∃ l, L.IsFrontEnd (Frame.flip e) l ∧ K.rank e i = 2 * S.numEnds e + 2 ∧
      K.doubleItem (.inl ⟨e, i⟩) = (.inr ⟨Frame.flip e, l⟩, K.side (.inr ⟨Frame.flip e, l⟩))) ∨
    (∃ l, L.IsBackEnd (F.under e) l ∧ K.rank e i = 0 ∧
      K.doubleItem (.inl ⟨e, i⟩) = (.inr ⟨F.under e, l⟩, K.side (.inr ⟨F.under e, l⟩))) ∨
    ∃ (p : Fin (S.numEnds e)) (b : Bool), K.doubleItem (.inl ⟨e, i⟩) = (.inl ⟨e, p⟩, b) ∧
      K.rank e i = 1 + (2 * (S.numEnds e - 1 - p) + b.toNat) := by
  unfold doubleItem rank
  rcases h : K.endEquiv e i with p | i'
  · exact .inr (.inr ⟨p.1, _, by simp [partEquiv, part, h], rfl⟩)
  rcases L.origin_inl_cases e i' with
    ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨p, h0, -, ho⟩
  · refine .inl ⟨j, ⟨hj, hr, hσ⟩, by simp [h0], ?_⟩
    simp [partEquiv, part, h, ho, Frame.flip]
    exact ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨j, ⟨hj, hr, hσ⟩, by simp [h0], by simp [partEquiv, part, h, ho]⟩)
  · refine .inr (.inr ⟨p, K.side (.inl ⟨e, p⟩), by simp [partEquiv, part, h, ho], ?_⟩)
    have := p.isLt
    simp [h0, show (p : ℕ) ≠ S.numEnds e by omega]
    omega

theorem rank_le (e : C × Bool) (i : Fin (K.union.numEnds e)) :
    K.rank e i ≤ 2 * S.numEnds e + 2 := by
  rcases K.doubleItem_inl_cases e i with ⟨_, -, h, -⟩ | ⟨_, -, h, -⟩ | ⟨p, b, -, h⟩
  · omega
  · omega
  · have := p.isLt
    cases b <;> simp at h <;> omega

/-- Along a side the ranks decrease. -/
theorem rank_strictAnti (e : C × Bool) : StrictAnti (K.rank e) := by
  intro i i' hii
  have hkey := (key_rankEquiv_lt_iff (K.endKey e) (K.endKey_injective e) i i').2 hii
  change K.endKey e (K.endEquiv e i) < K.endKey e (K.endEquiv e i') at hkey
  unfold rank
  rcases h : K.endEquiv e i with p | x <;> rcases h' : K.endEquiv e i' with p' | x' <;>
    rw [h, h'] at hkey <;> simp only [endKey] at hkey ⊢
  · have := p'.1.isLt
    cases K.side (.inl ⟨e, p.1⟩) <;> cases K.side (.inl ⟨e, p'.1⟩) <;> simp <;> omega
  · have := (L.place e x').isLt
    have := p.1.isLt
    split_ifs at hkey ⊢ with h0 h1 hs <;> try omega
    all_goals
      by_cases hp : (L.place e x' : ℕ) - 1 = p.1
      · rw [show p.1 = ⟨(L.place e x' : ℕ) - 1, by omega⟩ from Fin.ext hp.symm] at hkey ⊢
        simp [hs] at hkey ⊢ <;> omega
      · have := Bool.toNat_le (!K.side (.inl ⟨e, p.1⟩))
        simp [hs]
        omega
  · have := (L.place e x).isLt
    have := p'.1.isLt
    split_ifs at hkey ⊢ with h0 h1 hs <;> try omega
    · have := Bool.toNat_le (!K.side (.inl ⟨e, p'.1⟩))
      omega
    all_goals
      by_cases hp : (L.place e x : ℕ) - 1 = p'.1
      · rw [show p'.1 = ⟨(L.place e x : ℕ) - 1, by omega⟩ from Fin.ext hp.symm] at hkey ⊢
        simp [hs] at hkey ⊢ <;> omega
      · have := Bool.toNat_le (!K.side (.inl ⟨e, p'.1⟩))
        simp [hs]
        omega
  · have := (L.place e x).isLt
    have := (L.place e x').isLt
    split_ifs at hkey ⊢ <;> simp_all <;> omega

omit [Finite C] in
theorem keep_event {k : C × Bool} (j : {j : Fin (S.numEvents k.1) //
    keep (.inr ⟨(k.1, false), j⟩) = true}) : keep (.inr ⟨k, j.1⟩) = true :=
  (K.keep_flip k.1 k.2 j.1).trans j.2

/-- A kept event and a pushed one: the heights are in the order of the places. -/
theorem height_mixed (k : C × Bool)
    (j : {j : Fin (S.numEvents k.1) // keep (.inr ⟨(k.1, false), j⟩) = true})
    (i : Fin (L.pushedMarks.numEvents k.1)) :
    (K.eventKey k.1 (.inl j) < K.eventKey k.1 (.inr i) →
      2 * (j.1 : ℕ) + (!K.side (.inr ⟨k, j.1⟩)).toNat <
        2 * L.stayingOrigin k i + (K.side (.inr ⟨k, L.stayingOrigin k i⟩)).toNat) ∧
    (K.eventKey k.1 (.inr i) < K.eventKey k.1 (.inl j) →
      2 * L.stayingOrigin k i + (K.side (.inr ⟨k, L.stayingOrigin k i⟩)).toNat <
        2 * (j.1 : ℕ) + (!K.side (.inr ⟨k, j.1⟩)).toNat) := by
  obtain ⟨o, ho, hc⟩ := L.origin_inr_cases k i
  change (.inr ⟨k, L.stayingOrigin k i⟩ : S.FaceItem) = _ at ho
  cases ho
  have hkey : ∀ a : Bool, (a = true ↔ L.IsRunEnd k.1 (L.stayingEvent k.1 i) ∨
      K.side (.inr ⟨(k.1, false), L.stayingEvent k.1 i⟩) = true) →
      K.eventKey k.1 (.inr i) = 3 * (L.stayingEvent k.1 i : ℕ) + 2 * a.toNat := by
    intro a ha
    simp only [eventKey]
    cases a
    · rw [if_neg fun h => Bool.false_ne_true (ha.2 h)]; simp
    · rw [if_pos (ha.1 rfl)]; simp
  have hj : K.eventKey k.1 (.inl j) = 3 * j.1 + 1 := rfl
  have hjk := K.keep_event j
  rcases hc with ⟨he, hne, -⟩ | ⟨he, hs, hσ, -⟩ | ⟨hs, hn, -, hσ⟩
  · set o := L.stayingOrigin k i
    by_cases hjo : j.1 = o
    · have hside : K.side (.inr ⟨(k.1, false), o⟩) = K.side (.inr ⟨k, o⟩) := by
        rw [hjo] at hjk
        obtain ⟨c, _ | _⟩ := k
        · rfl
        · exact K.side_eventFlip ⟨(c, true), o⟩ hjk
      rw [hj, hjo, hkey (K.side (.inr ⟨k, o⟩)) (by rw [← he, hside]; simp [hne]), ← he]
      cases K.side (.inr ⟨k, o⟩) <;> simp
    · have : (j.1 : ℕ) ≠ o := fun h => hjo (Fin.ext h)
      rw [hj]
      simp only [eventKey, ← he]
      cases K.side (.inr ⟨k, j.1⟩) <;> cases K.side (.inr ⟨k, o⟩) <;> split_ifs <;>
        simp <;> omega
  · set o := L.stayingOrigin k i
    rw [hj, hkey true (by rw [← he]; simp [hs.1]), ← he]
    by_cases hjo : j.1 = o
    · rw [hjo] at hjk ⊢
      rw [K.side_runEnd k o hjk hs.1 hσ, decide_eq_true hs]
      simp
    · have : (j.1 : ℕ) ≠ o := fun h => hjo (Fin.ext h)
      cases K.side (.inr ⟨k, j.1⟩) <;> cases K.side (.inr ⟨k, o⟩) <;> simp <;> omega
  · set o := L.stayingOrigin k i
    rw [hj, hkey true (by simp [hs.1])]
    have hlt : (L.stayingEvent k.1 i : ℕ) < o := (L.nextEnd_spec hn).2.1
    have hout : (j.1 : ℕ) ≤ L.stayingEvent k.1 i ∨ (o : ℕ) ≤ j.1 := by
      by_contra h
      push Not at h
      exact K.not_both k j.1 hjk ⟨L.curve_between hs hn h.1 h.2,
        L.curve_between (k := Frame.flip k) hs hn h.1 h.2⟩
    by_cases hjo : j.1 = o
    · rw [hjo] at hjk ⊢
      rw [K.side_runEnd k o hjk (L.nextEnd_spec hn).1 hσ, decide_eq_false fun h =>
        L.not_isRunStart_and_isRunStop _ _ ⟨h, L.isRunStop_nextEnd hs hn⟩]
      simp
      omega
    · have : (j.1 : ℕ) ≠ o := fun h => hjo (Fin.ext h)
      cases K.side (.inr ⟨k, j.1⟩) <;> cases K.side (.inr ⟨k, o⟩) <;> simp <;> omega

/-- Along a corner the heights increase. -/
theorem height_strictMono (k : C × Bool) : StrictMono (K.height k) := by
  intro i i' hii
  have hkey := (key_rankEquiv_lt_iff (K.eventKey k.1) (K.eventKey_injective k.1) i i').2 hii
  change K.eventKey k.1 (K.eventEquiv k.1 i) < K.eventKey k.1 (K.eventEquiv k.1 i') at hkey
  unfold height
  rcases h : K.eventEquiv k.1 i with j | x <;> rcases h' : K.eventEquiv k.1 i' with j' | x' <;>
    rw [h, h'] at hkey <;> dsimp only
  · simp only [eventKey] at hkey
    have := Bool.toNat_le (!K.side (.inr ⟨k, j.1⟩))
    omega
  · exact (K.height_mixed k j x').1 hkey
  · exact (K.height_mixed k j' x).2 hkey
  · have hx : x < x' := by
      refine lt_of_not_ge fun hle => ?_
      rcases hle.eq_or_lt with rfl | hlt
      · exact hkey.false
      · have : (L.stayingEvent k.1 x' : ℕ) < L.stayingEvent k.1 x :=
          ((L.stayingEvents k.1).orderEmbOfFin rfl).strictMono
            (show (⟨(x' : ℕ), _⟩ : Fin (L.stayingEvents k.1).card) < ⟨(x : ℕ), _⟩ from hlt)
        simp only [eventKey] at hkey
        split_ifs at hkey <;> omega
    have : (L.stayingOrigin k x : ℕ) < L.stayingOrigin k x' := L.stayingOrigin_strictMono k hx
    cases K.side (.inr ⟨k, L.stayingOrigin k x⟩) <;>
      cases K.side (.inr ⟨k, L.stayingOrigin k x'⟩) <;> simp <;> omega

/-- The copy of the front comes before every event of its corner. -/
theorem front_lt_height {k : C × Bool} {l : Fin (S.numEvents k.1)} (h : L.IsFrontEnd k l)
    (i : Fin (K.union.numEvents k.1)) :
    2 * (l : ℕ) + (K.side (.inr ⟨k, l⟩)).toNat < K.height k i := by
  unfold height
  rcases K.eventEquiv k.1 i with j | x <;> dsimp only
  · have hjk := K.keep_event j
    have hlj : (l : ℕ) ≤ j.1 := Fin.le_def.1 (not_lt.1 fun hlt => K.not_both k j.1 hjk
      ⟨h.curve_below L k.2 hlt, h.curve_below L (Frame.flip k).2 hlt⟩)
    by_cases hjl : j.1 = l
    · rw [hjl] at hjk ⊢
      rw [K.side_runEnd k l hjk (L.firstEnd_spec h.1).1 h.2.2, decide_eq_false fun hs =>
        L.not_isRunStart_and_isRunStop _ _ ⟨hs, L.isRunStop_firstEnd h.1 h.2.1⟩]
      simp
    · have : (j.1 : ℕ) ≠ l := fun e => hjl (Fin.ext e)
      cases K.side (.inr ⟨k, l⟩) <;> simp <;> omega
  · have : (l : ℕ) < L.stayingOrigin k x := h.lt_stayingOrigin L x
    cases K.side (.inr ⟨k, l⟩) <;> simp <;> omega

/-- The copy of the back comes after every event of its corner. -/
theorem height_lt_back {k : C × Bool} {l : Fin (S.numEvents k.1)} (h : L.IsBackEnd k l)
    (i : Fin (K.union.numEvents k.1)) :
    K.height k i < 2 * (l : ℕ) + (K.side (.inr ⟨k, l⟩)).toNat := by
  unfold height
  rcases K.eventEquiv k.1 i with j | x <;> dsimp only
  · have hjk := K.keep_event j
    have hlj : (j.1 : ℕ) ≤ l := Fin.le_def.1 (not_lt.1 fun hlt => K.not_both k j.1 hjk
      ⟨h.curve_above L k.2 hlt, h.curve_above L (Frame.flip k).2 hlt⟩)
    by_cases hjl : j.1 = l
    · rw [hjl] at hjk ⊢
      rw [K.side_runEnd k l hjk (L.lastEnd_spec h.1).1 h.2.2,
        decide_eq_true (L.isRunStart_lastEnd h.1 h.2.1).1]
      simp
    · have : (j.1 : ℕ) ≠ l := fun e => hjl (Fin.ext e)
      cases K.side (.inr ⟨k, j.1⟩) <;> simp <;> omega
  · have : (L.stayingOrigin k x : ℕ) < l := h.stayingOrigin_lt L x
    cases K.side (.inr ⟨k, L.stayingOrigin k x⟩) <;> simp <;> omega

/-- The points of the union on the doubled corner are the front, the back and its events. -/
theorem kept_cornerPath {k : C × Bool} {h : ℕ} (hk : cornerPath k h ∈ K.keptGaps2) :
    h < 2 * S.numEvents k.1 + 2 → (∃ i, K.height k i = h) ∨
      (∃ l, L.IsFrontEnd k l ∧ h = 2 * (l : ℕ) + (K.side (.inr ⟨k, l⟩)).toNat) ∨
      ∃ l, L.IsBackEnd k l ∧ h = 2 * (l : ℕ) + (K.side (.inr ⟨k, l⟩)).toNat := by
  intro hh
  obtain ⟨x, hx⟩ := hk
  have key : ∀ {k' : C × Bool} {l : Fin (S.numEvents k'.1)} {b : Bool},
      cornerPath (S := S) k' (2 * (l : ℕ) + b.toNat) = cornerPath k h →
      k' = k ∧ 2 * (l : ℕ) + b.toNat = h := by
    intro k' l b he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    obtain ⟨rfl, h3⟩ := Marks.Gap.corner.inj (congrArg Subtype.val h1)
    have := congrArg Fin.val (eq_of_heq h3)
    have := l.isLt
    simp only [cornerPath, decide_eq_decide] at h2
    cases b <;> simp at * <;> omega
  rcases x with ⟨e, i⟩ | ⟨k', i⟩
  · rcases K.doubleItem_inl_cases e i with
      ⟨l, hl, -, hi⟩ | ⟨l, hl, -, hi⟩ | ⟨p, b, hi, -⟩ <;>
      rw [comp_apply, hi] at hx
    · rw [before2_event] at hx
      obtain ⟨rfl, rfl⟩ := key hx
      exact .inr (.inl ⟨l, hl, rfl⟩)
    · rw [before2_event] at hx
      obtain ⟨rfl, rfl⟩ := key hx
      exact .inr (.inr ⟨l, hl, rfl⟩)
    · have := congrArg (fun g => g.1.1) hx
      cases this
  · obtain ⟨l, b, hi, hh'⟩ := K.doubleItem_inr k' i
    rw [comp_apply, hi, before2_event] at hx
    obtain ⟨rfl, rfl⟩ := key hx
    exact .inl ⟨i, hh'⟩

/-- The points of the union on a doubled side are its endpoints. -/
theorem kept_sidePath {e : C × Bool} {d : ℕ} (hk : sidePath e d ∈ K.keptGaps2) :
    d < 2 * S.numEnds e + 2 → d < 2 * S.numEnds e ∧ ∃ i, K.rank e i = d + 1 := by
  intro hd
  obtain ⟨x, hx⟩ := hk
  rcases x with ⟨e', i⟩ | ⟨k', i⟩
  · rcases K.doubleItem_inl_cases e' i with
      ⟨l, -, -, hi⟩ | ⟨l, -, -, hi⟩ | ⟨p, b, hi, hr⟩ <;> rw [comp_apply, hi] at hx
    · have := congrArg (fun g => g.1.1) hx
      cases this
    · have := congrArg (fun g => g.1.1) hx
      cases this
    · rw [before2_end] at hx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
      obtain ⟨rfl, h3⟩ := Marks.Gap.whiteSide.inj (congrArg Subtype.val h1)
      have := congrArg Fin.val (eq_of_heq h3)
      have := p.isLt
      simp only [sidePath, decide_eq_decide] at h2
      refine ⟨?_, i, ?_⟩ <;>
      cases b <;> simp at * <;> omega
  · obtain ⟨l, b, hi, -⟩ := K.doubleItem_inr k' i
    rw [comp_apply, hi] at hx
    have := congrArg (fun g => g.1.1) hx
    cases this

/-- The front is an endpoint of the union on the side before its corner. -/
theorem exists_rank_front {e : C × Bool} {l : Fin (S.numEvents e.1)}
    (h : L.IsFrontEnd (Frame.flip e) l) : ∃ i, K.rank e i = 2 * S.numEnds e + 2 := by
  obtain ⟨n, hn⟩ := L.exists_place (e := e) (n := 0) (.inl ⟨rfl, l, h.1, h.2.1, h.2.2⟩)
  exact ⟨(K.endEquiv e).symm (.inr n), by simp [rank, hn]⟩

/-- The back is an endpoint of the union on the side after its corner. -/
theorem exists_rank_back {e : C × Bool} {l : Fin (S.numEvents (F.under e).1)}
    (h : L.IsBackEnd (F.under e) l) : ∃ i, K.rank e i = 0 := by
  obtain ⟨n, hn⟩ := L.exists_place (e := e) (n := Fin.last _)
    (.inr (.inl ⟨rfl, l, h.1, h.2.1, h.2.2⟩))
  exact ⟨(K.endEquiv e).symm (.inr n), by simp [rank, hn]⟩

/-- The place in the doubled state of a gap of the union. -/
noncomputable def gap2 :
    {g // K.union.IsFaceGap g} → {g // S.IsFaceGap g} × Bool
  | ⟨.corner k i, _⟩ =>
    Fin.lastCases
      (if h : ∃ l, L.IsBackEnd k l then
        cornerPath k (2 * (h.choose : ℕ) + (K.side (.inr ⟨k, h.choose⟩)).toNat)
      else cornerPath k (2 * S.numEvents k.1))
      (fun i => before2 (K.doubleItem (.inr ⟨k, i⟩))) i
  | ⟨.whiteSide e i, _⟩ =>
    i.cases
      (if h : ∃ l, L.IsFrontEnd (Frame.flip e) l then
        cornerPath (Frame.flip e)
          (2 * (h.choose : ℕ) + (K.side (.inr ⟨Frame.flip e, h.choose⟩)).toNat + 1)
      else sidePath e (2 * S.numEnds e))
      fun i => before2 (K.doubleItem (.inl ⟨e, i⟩))
  | ⟨.blackSide _ _, h⟩ => False.elim h

theorem gap2_corner_last {k : C × Bool} :
    (∀ l, L.IsBackEnd k l → K.gap2 ⟨.corner k (Fin.last _), trivial⟩ =
      cornerPath k (2 * (l : ℕ) + (K.side (.inr ⟨k, l⟩)).toNat)) ∧
    ((∀ l, ¬ L.IsBackEnd k l) → K.gap2 ⟨.corner k (Fin.last _), trivial⟩ =
      cornerPath k (2 * S.numEvents k.1)) := by
  refine ⟨fun l hl => ?_, fun h => ?_⟩
  · have he : ∃ l, L.IsBackEnd k l := ⟨l, hl⟩
    simp only [gap2, Fin.lastCases_last, dif_pos he]
    rw [Option.some_injective _ (he.choose_spec.1.symm.trans hl.1)]
  · simp only [gap2, Fin.lastCases_last]
    exact dif_neg fun ⟨l, hl⟩ => h l hl

theorem gap2_side_zero {e : C × Bool} :
    (∀ l, L.IsFrontEnd (Frame.flip e) l → K.gap2 ⟨.whiteSide e 0, trivial⟩ =
      cornerPath (Frame.flip e) (2 * (l : ℕ) + (K.side (.inr ⟨Frame.flip e, l⟩)).toNat + 1)) ∧
    ((∀ l, ¬ L.IsFrontEnd (Frame.flip e) l) → K.gap2 ⟨.whiteSide e 0, trivial⟩ =
      sidePath e (2 * S.numEnds e)) := by
  refine ⟨fun l hl => ?_, fun h => ?_⟩
  · have he : ∃ l, L.IsFrontEnd (Frame.flip e) l := ⟨l, hl⟩
    simp only [gap2, Fin.cases_zero, dif_pos he]
    rw [Option.some_injective _ (he.choose_spec.1.symm.trans hl.1)]
  · simp only [gap2, Fin.cases_zero]
    exact dif_neg fun ⟨l, hl⟩ => h l hl

/-- Along a corner past no point of the union. -/
theorem reaches_cornerPath {k : C × Bool} {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ 2 * S.numEvents k.1 + 1)
    (h : ∀ x, a ≤ x → x < b → cornerPath k x ∉ K.keptGaps2) :
    Reaches turn2 K.keptGaps2 (cornerPath k a) (cornerPath k b) :=
  Reaches.path (cornerPath k) hab fun x hx hx' => ⟨turn2_cornerPath (by omega), h x hx hx'⟩

/-- Along a side past no point of the union. -/
theorem reaches_sidePath {e : C × Bool} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * S.numEnds e + 1)
    (h : ∀ x, a ≤ x → x < b → sidePath e x ∉ K.keptGaps2) :
    Reaches turn2 K.keptGaps2 (sidePath e a) (sidePath e b) :=
  Reaches.path (sidePath e) hab fun x hx hx' => ⟨turn2_sidePath (by omega), h x hx hx'⟩

/-- Up a corner from a height to the place of a gap of the union. -/
theorem reaches_up2 (k : C × Bool) {a : ℕ} {i : Fin (K.union.numEvents k.1 + 1)}
    (ha : a ≤ 2 * S.numEvents k.1)
    (hi : ∀ i', K.height k i' < a ↔ i'.castSucc < i)
    (hfront : ∀ l, L.IsFrontEnd k l → 2 * (l : ℕ) + (K.side (.inr ⟨k, l⟩)).toNat < a)
    (hback : ∀ l, L.IsBackEnd k l → a ≤ 2 * (l : ℕ) + (K.side (.inr ⟨k, l⟩)).toNat) :
    Reaches turn2 K.keptGaps2 (cornerPath k a) (K.gap2 ⟨.corner k i, trivial⟩) := by
  induction i using Fin.lastCases with
  | last =>
    have hall : ∀ i', K.height k i' < a := fun i' => (hi i').2 (Fin.castSucc_lt_last i')
    by_cases h : ∃ l, L.IsBackEnd k l
    · obtain ⟨l, hl⟩ := h
      rw [K.gap2_corner_last.1 l hl]
      have := l.isLt
      have hb : (K.side (.inr ⟨k, l⟩)).toNat ≤ 1 := Bool.toNat_le _
      refine K.reaches_cornerPath (hback l hl) (by omega) fun x hx hx' hk => ?_
      rcases K.kept_cornerPath hk (by omega) with ⟨i', rfl⟩ | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
      · have := hall i'; omega
      · have := hfront l' hl'; omega
      · obtain rfl := Option.some_injective _ (hl'.1.symm.trans hl.1)
        omega
    · rw [K.gap2_corner_last.2 fun l hl => h ⟨l, hl⟩]
      refine K.reaches_cornerPath ha (by omega) fun x hx hx' hk => ?_
      rcases K.kept_cornerPath hk (by omega) with ⟨i', rfl⟩ | ⟨l', hl', rfl⟩ | ⟨l', hl', -⟩
      · have := hall i'; omega
      · have := hfront l' hl'; omega
      · exact h ⟨l', hl'⟩
  | cast i =>
    have hia : a ≤ K.height k i := not_lt.1 fun h => lt_irrefl _ ((hi i).1 h)
    have e : K.gap2 ⟨.corner k i.castSucc, trivial⟩ = cornerPath k (K.height k i) := by
      rw [← K.before2_inr]
      simp [gap2]
    rw [e]
    have := K.height_lt k i
    refine K.reaches_cornerPath hia (by omega) fun x hx hx' hk => ?_
    rcases K.kept_cornerPath hk (by omega) with ⟨i', rfl⟩ | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
    · have := (hi i').2 (Fin.castSucc_lt_castSucc_iff.2 ((K.height_strictMono k).lt_iff_lt.1 hx'))
      omega
    · have := hfront l' hl'; omega
    · have := K.height_lt_back hl' i; omega

/-- Down a side from a rank to the place of a gap of the union. -/
theorem reaches_down2 (e : C × Bool) {d : ℕ} {i : Fin (K.union.numEnds e + 1)}
    (hd : d ≤ 2 * S.numEnds e) (hi : ∀ i', K.rank e i' ≤ d ↔ i ≤ i'.castSucc) :
    Reaches turn2 K.keptGaps2 (sidePath e d) (K.gap2 ⟨.whiteSide e i, trivial⟩) := by
  induction i using Fin.cases with
  | zero =>
    have hall : ∀ i', K.rank e i' ≤ d := fun i' => (hi i').2 (Fin.zero_le _)
    rw [K.gap2_side_zero.2 fun l hl => ?_]
    · refine K.reaches_sidePath hd (by omega) fun x hx hx' hk => ?_
      obtain ⟨hdlt, i', hi'⟩ := K.kept_sidePath hk (by omega)
      have := hall i'
      omega
    · obtain ⟨i', hi'⟩ := K.exists_rank_front hl
      have := hall i'
      omega
  | succ i =>
    have hdi : d < K.rank e i := by
      refine lt_of_not_ge fun h => ?_
      have := Fin.le_def.1 ((hi i).1 h)
      simp at this
    have hno : ∀ x, d ≤ x → x + 1 < K.rank e i → sidePath e x ∉ K.keptGaps2 := fun x hx hx' hk => by
      have := K.rank_le e i
      obtain ⟨hdlt, i', hi'⟩ := K.kept_sidePath hk (by omega)
      have hlt : i < i' := (K.rank_strictAnti e).lt_iff_gt.1 (by omega)
      have := (hi i').2 (Fin.succ_le_castSucc_iff.2 hlt)
      omega
    have e' : K.gap2 ⟨.whiteSide e i.succ, trivial⟩ = before2 (K.doubleItem (.inl ⟨e, i⟩)) := by
      simp [gap2]
    rw [e']
    rcases K.doubleItem_inl_cases e i with
      ⟨l, hl, hr, ho⟩ | ⟨l, -, hr, -⟩ | ⟨p, b, ho, hr⟩
    · rw [ho, before2_event]
      have := l.isLt
      have hb : (K.side (.inr ⟨Frame.flip e, l⟩)).toNat ≤ 1 := Bool.toNat_le _
      refine (K.reaches_sidePath (b := 2 * S.numEnds e + 1) (by omega) le_rfl
        fun x hx hx' => hno x hx (by omega)).trans ?_
      have hseam : sidePath e (2 * S.numEnds e + 1) ∉ K.keptGaps2 := fun hk => by
        have := (K.kept_sidePath hk (by omega)).1
        omega
      refine Reaches.trans (turn2_sidePath_last e ▸ Reaches.step _ hseam)
        (K.reaches_cornerPath (Nat.zero_le _) (by simp only [Frame.flip] at *; omega)
          fun x _ hx' hk => ?_)
      rcases K.kept_cornerPath hk (by simp only [Frame.flip] at *; omega) with
          ⟨i', rfl⟩ | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
      · have := K.front_lt_height hl i'; omega
      · obtain rfl := Option.some_injective _ (hl'.1.symm.trans hl.1)
        omega
      · have h1 : (l : ℕ) < l' := hl.lt_back L hl'
        omega
    · omega
    · rw [ho, before2_end]
      have := p.isLt
      have hb : b.toNat ≤ 1 := Bool.toNat_le _
      exact K.reaches_sidePath (by omega) (by omega) fun x hx hx' => hno x hx (by omega)

/-- **The union keeps the doubled orders.** -/
theorem isFirstReturn_faceTurn_double :
    IsFirstReturn turn2 (before2 ∘ K.doubleItem) K.union.faceTurn := by
  refine isFirstReturn_of_map K.union.isFirstReturn_faceTurn
    ((S.beforeGap_injective.prodMap injective_id).comp K.doubleItem_injective) K.gap2 ?_ ?_ ?_
  · rintro (⟨e, i⟩ | ⟨k, i⟩) <;> simp [gap2, ArcSystem.beforeGap, Marks.faceBefore]
  · -- from a point to the next gap
    rintro (⟨e, i⟩ | ⟨k, i⟩)
    · change Fin (K.union.numEnds e) at i
      have hn : K.union.facePerm (K.union.beforeGap (.inl ⟨e, i⟩)) =
          ⟨.whiteSide e i.castSucc, trivial⟩ :=
        Subtype.ext (K.union.faceNext_beforeGap _)
      show Reaches turn2 K.keptGaps2 (turn2 (before2 (K.doubleItem (.inl ⟨e, i⟩)))) (K.gap2 _)
      refine (congrArg (Reaches _ _ _) (congrArg K.gap2 hn)).mpr ?_
      have hanti : ∀ i', K.rank e i' ≤ K.rank e i ↔ i.castSucc ≤ i'.castSucc := fun i' => by
        rw [Fin.castSucc_le_castSucc_iff, (K.rank_strictAnti e).le_iff_ge]
      rcases K.doubleItem_inl_cases e i with
        ⟨l, hl, hr, ho⟩ | ⟨l, hl, hr, ho⟩ | ⟨p, b, ho, hr⟩
      · have hi0 : i.castSucc = 0 := by
          refine Fin.ext ?_
          show (i : ℕ) = 0
          by_contra h
          have := K.rank_strictAnti e (show (⟨0, i.pos⟩ : Fin _) < i from Nat.pos_of_ne_zero h)
          have := K.rank_le e ⟨0, i.pos⟩
          omega
        rw [ho, before2_event, hi0, K.gap2_side_zero.1 l hl, turn2_cornerPath]
        · exact .refl _ _ _
        · have := l.isLt
          have hb : (K.side (.inr ⟨Frame.flip e, l⟩)).toNat ≤ 1 := Bool.toNat_le _
          simp only [Frame.flip] at *
          omega
      · rw [ho, before2_event]
        have := l.isLt
        have hb : (K.side (.inr ⟨F.under e, l⟩)).toNat ≤ 1 := Bool.toNat_le _
        rw [turn2_cornerPath (by omega)]
        refine (K.reaches_cornerPath (b := 2 * S.numEvents (F.under e).1 + 1) (by omega) le_rfl
          fun x hx hx' hk => ?_).trans ?_
        · rcases K.kept_cornerPath hk (by omega) with
            ⟨i', rfl⟩ | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
          · have := K.height_lt_back hl i'; omega
          · have h1 : (l' : ℕ) < l := hl'.lt_back L hl
            have hb' : (K.side (.inr ⟨F.under e, l'⟩)).toNat ≤ 1 := Bool.toNat_le _
            omega
          · obtain rfl := Option.some_injective _ (hl'.1.symm.trans hl.1)
            omega
        refine Reaches.trans (turn2_cornerPath_last e ▸ Reaches.step _ fun hk => ?_)
          (K.reaches_down2 e (Nat.zero_le _) (by rw [← hr]; exact hanti))
        rcases K.kept_cornerPath hk (by omega) with ⟨i', hh⟩ | ⟨l', -, hh⟩ | ⟨l', -, hh⟩
        · have := K.height_lt (F.under e) i'; omega
        all_goals
          have := l'.isLt
          have := Bool.toNat_le (K.side (.inr ⟨F.under e, l'⟩))
          omega
      · rw [ho, before2_end]
        have := p.isLt
        have hb : b.toNat ≤ 1 := Bool.toNat_le _
        rw [turn2_sidePath (by omega)]
        refine K.reaches_down2 e (by omega) fun i' => ?_
        rw [← hanti i', hr, Nat.add_comm]
    · change Fin (K.union.numEvents k.1) at i
      have hn : K.union.facePerm (K.union.beforeGap (.inr ⟨k, i⟩)) =
          ⟨.corner k i.succ, trivial⟩ :=
        Subtype.ext (K.union.faceNext_beforeGap _)
      show Reaches turn2 K.keptGaps2 (turn2 (before2 (K.doubleItem (.inr ⟨k, i⟩)))) (K.gap2 _)
      refine (congrArg (Reaches _ _ _) (congrArg K.gap2 hn)).mpr ?_
      have := K.height_lt k i
      rw [K.before2_inr, turn2_cornerPath (by omega)]
      refine K.reaches_up2 k (by omega) (fun i' => ?_) (fun l hl => ?_) fun l hl => ?_
      · rw [Fin.castSucc_lt_succ_iff, Nat.lt_succ_iff, (K.height_strictMono k).le_iff_le]
      · have := K.front_lt_height hl i; omega
      · have := K.height_lt_back hl i; omega
  · -- across the seams
    rintro ⟨g, hg⟩ hfree
    show Reaches turn2 K.keptGaps2 (K.gap2 ⟨g, hg⟩) (K.gap2 _)
    cases g with
    | blackSide _ _ => exact hg.elim
    | corner k i =>
      induction i using Fin.lastCases with
      | cast i => exact absurd ⟨.inr ⟨k, i⟩, rfl⟩ hfree
      | last =>
        obtain ⟨e, rfl⟩ := F.under.surjective k
        have hn : K.union.facePerm ⟨.corner (F.under e) (Fin.last _), hg⟩ =
            ⟨.whiteSide e (Fin.last _), trivial⟩ := by
          refine Subtype.ext ?_
          simp only [ArcSystem.facePerm_apply, ArcSystem.faceNext, Fin.lastCases_last]
          exact K.union.whiteSide_symm_under e
        refine (congrArg (Reaches _ _ _) (congrArg K.gap2 hn)).mpr ?_
        by_cases h : ∃ l, L.IsBackEnd (F.under e) l
        · obtain ⟨l, hl⟩ := h
          obtain ⟨i, hi⟩ := K.exists_rank_back hl
          have hlast : Fin.last (K.union.numEnds e) = i.succ := by
            refine le_antisymm (not_lt.1 fun h => ?_) (Fin.le_last _)
            have := K.rank_strictAnti e (show i < ⟨i + 1, by simpa [Fin.lt_def] using h⟩ from
              Nat.lt_succ_self _)
            omega
          have hb : K.gap2 ⟨.whiteSide e (Fin.last _), trivial⟩ =
              before2 (K.doubleItem (.inl ⟨e, i⟩)) := by
            rw [hlast]
            simp [gap2]
          rcases K.doubleItem_inl_cases e i with
            ⟨l', -, hr, -⟩ | ⟨l', hl', -, ho⟩ | ⟨p, b, -, hr⟩
          · omega
          · obtain rfl := Option.some_injective _ (hl'.1.symm.trans hl.1)
            rw [hb, ho, before2_event, K.gap2_corner_last.1 l' hl]
            exact .refl _ _ _
          · omega
        · rw [K.gap2_corner_last.2 fun l hl => h ⟨l, hl⟩]
          refine (K.reaches_cornerPath (b := 2 * S.numEvents (F.under e).1 + 1) (by omega) le_rfl
            fun x hx hx' hk => ?_).trans ?_
          · rcases K.kept_cornerPath hk (by omega) with ⟨i', hh⟩ | ⟨l', -, hh⟩ | ⟨l', hl', -⟩
            · have := K.height_lt (F.under e) i'; omega
            · have := l'.isLt
              have := Bool.toNat_le (K.side (.inr ⟨F.under e, l'⟩))
              omega
            · exact h ⟨l', hl'⟩
          have hseam : cornerPath (F.under e) (2 * S.numEvents (F.under e).1 + 1) ∉ K.keptGaps2 :=
            fun hk => by
            rcases K.kept_cornerPath hk (by omega) with ⟨i', hh⟩ | ⟨l', -, hh⟩ | ⟨l', -, hh⟩
            · have := K.height_lt (F.under e) i'; omega
            all_goals
              have := l'.isLt
              have := Bool.toNat_le (K.side (.inr ⟨F.under e, l'⟩))
              omega
          refine Reaches.trans (turn2_cornerPath_last e ▸ Reaches.step _ hseam)
            (K.reaches_down2 e (Nat.zero_le _) fun i' => iff_of_false (fun hr => ?_)
              (Fin.castSucc_lt_last i').not_ge)
          rcases K.doubleItem_inl_cases e i' with
            ⟨_, -, hr', -⟩ | ⟨l', hl', -, -⟩ | ⟨p, b, -, hr'⟩
          · omega
          · exact h ⟨l', hl'⟩
          · omega
    | whiteSide e i =>
      induction i using Fin.cases with
      | succ i => exact absurd ⟨.inl ⟨e, i⟩, rfl⟩ hfree
      | zero =>
        have hn : K.union.facePerm ⟨.whiteSide e 0, hg⟩ =
            ⟨.corner (Frame.flip e) 0, trivial⟩ := by
          simp [ArcSystem.facePerm_apply, ArcSystem.faceNext]
        refine (congrArg (Reaches _ _ _) (congrArg K.gap2 hn)).mpr ?_
        by_cases h : ∃ l, L.IsFrontEnd (Frame.flip e) l
        · obtain ⟨l, hl⟩ := h
          rw [K.gap2_side_zero.1 l hl]
          have := l.isLt
          have := Bool.toNat_le (K.side (.inr ⟨Frame.flip e, l⟩))
          refine K.reaches_up2 _ (by simp only [Frame.flip] at *; omega)
            (fun i' => iff_of_false (fun h => ?_) (Fin.not_lt_zero _)) (fun l' hl' => ?_)
            fun l' hl' => ?_
          · have := K.front_lt_height hl i'; omega
          · obtain rfl := Option.some_injective _ (hl'.1.symm.trans hl.1)
            omega
          · have h1 : (l : ℕ) < l' := hl.lt_back L hl'
            omega
        · rw [K.gap2_side_zero.2 fun l hl => h ⟨l, hl⟩]
          refine (K.reaches_sidePath (b := 2 * S.numEnds e + 1) (by omega) le_rfl
            fun x hx hx' hk => ?_).trans ?_
          · obtain ⟨hdlt, i', hi'⟩ := K.kept_sidePath hk (by omega)
            rcases K.doubleItem_inl_cases e i' with
              ⟨l', hl', -, -⟩ | ⟨_, -, hr', -⟩ | ⟨p, b, -, hr'⟩
            · exact h ⟨l', hl'⟩
            · omega
            · have := p.isLt
              have := Bool.toNat_le b
              omega
          refine Reaches.trans (turn2_sidePath_last e ▸ Reaches.step _ fun hk => ?_)
            (K.reaches_up2 _ (Nat.zero_le _) (fun i' => iff_of_false (Nat.not_lt_zero _)
              (Fin.not_lt_zero _)) (fun l' hl' => absurd ⟨l', hl'⟩ h) fun _ _ => Nat.zero_le _)
          obtain ⟨hdlt, i', hi'⟩ := K.kept_sidePath hk (by omega)
          rcases K.doubleItem_inl_cases e i' with
            ⟨l', hl', -, -⟩ | ⟨_, -, hr', -⟩ | ⟨p, b, -, hr'⟩
          · exact h ⟨l', hl'⟩
          · omega
          · have := p.isLt
            have := Bool.toNat_le b
            omega

end Leaf.CopySide

end Canon.Flyping
