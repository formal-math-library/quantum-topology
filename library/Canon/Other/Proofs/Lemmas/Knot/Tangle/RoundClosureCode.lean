import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PartialCodeJoins
import Canon.Other.Proofs.QuantumInvariant.RenormalizedInvariant

/-!
# The code of a closed braid closed up on its right

Let the strands of a coloured braid word run upwards, each top end joined round on the right to
the bottom end below it. Turned half round, this is the closure of the word read from the other
side, whose strands run downwards: the two diagrams have the same code, the crossings numbered
alike.

## Main results

* `Canon.BraidWord.linkDiagram_closeUp_cutClosure`
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

/-- A closed diagram whose code has the given signs, free circles and partners is that link
diagram, the crossings numbered alike. -/
theorem linkDiagram_eq_of_joins (d : SlicedTangle κ (NoCoupon κ) [] []) (D : LinkDiagram)
    (hsigns : ((PartialCode.initial []).addWord d.slices d.isPath).signs =
      List.ofFn D.isPositive)
    (hfree : ((PartialCode.initial []).addWord d.slices d.isPath).numFree = D.numFreeCircles)
    (hjoins : ∀ x : Fin D.numCrossings × Fin 4,
      ((PartialCode.initial []).addWord d.slices d.isPath).Joins (.inl (x.1.1, x.2))
        (.inl ((D.edge x).1.1, (D.edge x).2))) :
    d.linkDiagram = D := by
  suffices key : ∀ V : VirtualTangleDiagram _, V = d.code → V.toLinkDiagram = D from key _ rfl
  intro V hV
  unfold code at hV
  split at hV
  rename_i c sgn m σ heq
  rw [heq] at hsigns hfree hjoins
  subst hV
  obtain rfl : c = D.numCrossings := by
    simpa [PartialCode.signs] using congrArg List.length hsigns
  obtain rfl : sgn = D.isPositive := List.ofFn_injective hsigns
  obtain ⟨⟨N, F, edge, h₁, h₂⟩, pos, h₃⟩ := D
  obtain rfl : m = F := hfree
  suffices h : ∀ (e' : Equiv.Perm (Fin N × Fin 4)) h₁' h₂' h₃', (∀ x, e' x = edge x) →
      (LinkDiagram.mk ⟨N, m, e', h₁', h₂'⟩ pos h₃' = ⟨⟨N, m, edge, h₁, h₂⟩, pos, h₃⟩) from
    h _ _ _ _ fun x => ?_
  swap
  · intro e' _ _ _ he
    obtain rfl := Equiv.ext he
    rfl
  obtain ⟨z, hz, hz'⟩ := hjoins x
  obtain rfl : z = Sum.inl x := PartialCode.place_injective hz
  have h : σ.1 (Sum.inl x) = Sum.inl (edge x) := PartialCode.place_injective hz'
  change Equiv.sumEmpty _ (Fin 0)
    (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl x))) = edge x
  rw [h]
  rfl

end Canon.SlicedTangle

namespace Canon.BraidWord

open SlicedTangle BraidGroup

universe u

variable {κ : Type u} {n : ℕ}

/-- The empty word has no slices. -/
theorem wordSlices_nil {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (c : Fin (n + 1) → κ) : wordSlices (Coupon := Coupon) c ([] : BraidWord (n + 1)) = [] :=
  rfl

/-- The slices of a word are that of its first letter and those of the rest above it. -/
theorem wordSlices_cons {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (c : Fin (n + 1) → κ) (l : Fin (n + 1 - 1) × Bool) (w : BraidWord (n + 1)) :
    wordSlices (Coupon := Coupon) c (l :: w) =
      letterSlice c l :: wordSlices (coloursAbove c l.1) w :=
  rfl

namespace Round

variable (w : BraidWord (n + 1))

/-- The place of a slot of the closed word. -/
def slot (x : Fin w.length × Fin 4) : PartialCode.Place := .inl (x.1.1, x.2)

/-- No letter at a level from `c` on and below `c'` moves the position `q`. -/
def Quiet (c c' : ℕ) (q : Fin (n + 1)) : Prop :=
  ∀ d : Fin w.length, c ≤ d → (d : ℕ) < c' → ¬ w.Touches d q

/-- The code below a line when the first `k` letters are drawn and `i` pairs of ends are open: the
upward end of the position `q` of the closed word is the one in place `q.rev`. -/
structure CodeFits {t : List (TangleEnd κ)} (k i : ℕ) (p : PartialCode [] t) : Prop where
  signs : p.signs = (w.take k).map Prod.snd
  mid : ∀ (c c' : Fin w.length) (q : Fin (n + 1)), c < c' → (c' : ℕ) < k → w.Touches c q →
    w.Touches c' q → Quiet w (c + 1) c' q →
      p.Joins (slot w (slotOf w c true q)) (slot w (slotOf w c' false q))
  last : ∀ (c : Fin w.length) (q : Fin (n + 1)), (q.rev : ℕ) < i → (c : ℕ) < k →
    w.Touches c q → Quiet w (c + 1) k q →
      p.Joins (slot w (slotOf w c true q)) (.inr (q.rev : ℕ))
  first : ∀ (c : Fin w.length) (q : Fin (n + 1)), (q.rev : ℕ) < i → (c : ℕ) < k →
    w.Touches c q → Quiet w 0 c q →
      p.Joins (.inr (2 * i - 1 - q.rev)) (slot w (slotOf w c false q))
  free : ∀ q : Fin (n + 1), (q.rev : ℕ) < i → Quiet w 0 k q →
    p.Joins (.inr (q.rev : ℕ)) (.inr (2 * i - 1 - q.rev))
  wrap : ∀ (c c' : Fin w.length) (q : Fin (n + 1)), i ≤ (q.rev : ℕ) → (c : ℕ) < k →
    (c' : ℕ) < k → w.Touches c q → w.Touches c' q → Quiet w (c + 1) k q → Quiet w 0 c' q →
      p.Joins (slot w (slotOf w c true q)) (slot w (slotOf w c' false q))

theorem codeFits_initial : CodeFits w 0 0 (PartialCode.initial ([] : List (TangleEnd κ))) :=
  ⟨by simp [PartialCode.signs, PartialCode.initial],
    fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem codeFits_cup (i : ℕ) (l r : List (TangleEnd κ)) (a : TangleEnd κ) (hl : l.length = i)
    {p : PartialCode [] (l ++ ([] ++ r))} (hp : CodeFits w 0 i p) :
    CodeFits w 0 (i + 1) (p.addCup l r a) := by
  refine ⟨(PartialCode.signs_addCup _ _ _ p).1.trans hp.signs,
    fun c c' q _ h => absurd h (Nat.not_lt_zero _), fun c q _ h => absurd h (Nat.not_lt_zero _),
    fun c q _ h => absurd h (Nat.not_lt_zero _), fun q hi hq => ?_,
    fun c c' q _ h => absurd h (Nat.not_lt_zero _)⟩
  rcases Nat.lt_or_ge (q.rev : ℕ) i with hlt | hge
  · have := PartialCode.joins_addCup l r a (hp.free q hlt hq)
    simp only [PartialCode.cupShift, hl, Sum.map_inr] at this
    rwa [if_pos hlt, if_neg (by omega),
      show 2 * i - 1 - (q.rev : ℕ) + 2 = 2 * (i + 1) - 1 - (q.rev : ℕ) by omega] at this
  · have := PartialCode.joins_addCup_new l r a p
    rw [hl] at this
    rw [show 2 * (i + 1) - 1 - (q.rev : ℕ) = i + 1 by omega, show (q.rev : ℕ) = i by omega]
    exact this

theorem codeFits_letter (c : Fin w.length) (e : Fin (n + 1 - 1)) (b : Bool)
    (hwc : w.get c = (e, b)) (l r : List (TangleEnd κ)) (x y : κ) (hl : l.length + e + 1 = n)
    {p : PartialCode [] (l ++ ([(x, true), (y, true)] ++ r))} (hp : CodeFits w c (n + 1) p) :
    CodeFits w (c + 1) (n + 1) (p.addCrossing l r (x, true) (y, true) b) := by
  have he := e.isLt
  have hnum : p.1 = c.1 := by
    have := congrArg List.length hp.signs
    simpa [PartialCode.signs, c.isLt.le] using this
  set f := PartialCode.crossingShift l.length c.1 (firstSlot (x, true) (y, true) b) with hf
  have step : ∀ {u v}, p.Joins u v →
      (p.addCrossing l r (x, true) (y, true) b).Joins (f u) (f v) := fun h => by
    have := PartialCode.joins_addCrossing l r (x, true) (y, true) b h
    rwa [hnum] at this
  have fslot : ∀ z, f (slot w z) = slot w z := fun z => rfl
  have htouch : ∀ q, w.Touches c q ↔ q = left e ∨ q = right e := fun q => by
    simp only [Touches, hwc]
  have hslot : ∀ (o : Bool) (q : Fin (n + 1)),
      slot w (slotOf w c o q) = .inl (c.1, slotAt b o (decide (q = right e))) := fun o q => by
    have h : w[(c : ℕ)] = (e, b) := hwc
    simp [slot, slotOf, h]
  have fS : ∀ q : Fin (n + 1), f (.inr (q.rev : ℕ)) =
      if w.Touches c q then slot w (slotOf w c false q) else .inr (q.rev : ℕ) := by
    intro q
    have := q.isLt
    by_cases hq : w.Touches c q
    · rw [if_pos hq, hslot]
      rcases (htouch q).1 hq with rfl | rfl
      · simp only [hf, PartialCode.crossingShift, left, right, Fin.ext_iff, Fin.val_rev]
        rw [if_neg (by omega), if_pos (by omega)]
        cases b <;> simp [firstSlot, slotAt] <;> decide
      · simp only [hf, PartialCode.crossingShift, right, Fin.val_rev]
        rw [if_pos (by omega)]
        cases b <;> simp [firstSlot, slotAt]
    · rw [if_neg hq]
      have hq' := not_or.1 fun h => hq ((htouch q).2 h)
      simp only [left, right, Fin.ext_iff] at hq'
      simp only [hf, PartialCode.crossingShift, Fin.val_rev]
      rw [if_neg (by omega), if_neg (by omega)]
  have fC : ∀ q : Fin (n + 1),
      f (.inr (2 * (n + 1) - 1 - (q.rev : ℕ))) = .inr (2 * (n + 1) - 1 - (q.rev : ℕ)) := fun q => by
    have := q.isLt
    simp only [hf, PartialCode.crossingShift, Fin.val_rev]
    rw [if_neg (by omega), if_neg (by omega)]
  have quiet : ∀ {z : ℕ} {q : Fin (n + 1)}, Quiet w z (c + 1) q → Quiet w z c q :=
    fun h d h₁ h₂ => h d h₁ (by omega)
  have quiet' : ∀ {z : ℕ} {q : Fin (n + 1)}, z ≤ c.1 → Quiet w z (c + 1) q → ¬ w.Touches c q :=
    fun hx h => h c hx (Nat.lt_succ_self _)
  refine ⟨?_, fun d d' q hd hd' ht ht' hq => ?_, fun d q hi hd ht hq => ?_,
    fun d q hi hd ht hq => ?_, fun q hi hq => ?_,
    fun d d' q hi => absurd hi (not_le.2 q.rev.isLt)⟩
  · refine (PartialCode.signs_addCrossing _ _ _ _ _ p).trans ?_
    refine (congrArg (· ++ _) hp.signs).trans ?_
    rw [List.take_succ_eq_append_getElem c.isLt]
    have : (w[(c : ℕ)]).2 = b := congrArg Prod.snd hwc
    rw [List.map_append, List.map_singleton, this]
    cases b <;> rfl
  · rcases Nat.lt_or_ge d'.1 c.1 with hlt | hge
    · simpa only [fslot] using step (hp.mid d d' q hd hlt ht ht' hq)
    · obtain rfl : d' = c := Fin.ext (by omega)
      have := step (hp.last d q q.rev.isLt (by exact hd) ht hq)
      rwa [fslot, fS, if_pos ht'] at this
  · rcases Nat.lt_or_ge d.1 c.1 with hlt | hge
    · have := step (hp.last d q hi hlt ht (quiet hq))
      rwa [fslot, fS, if_neg (quiet' (by omega) hq)] at this
    · obtain rfl : d = c := Fin.ext (by omega)
      have hnew := PartialCode.joins_addCrossing_left l r (x, true) (y, true) b p
      rw [hnum] at hnew
      rw [hslot]
      rcases (htouch q).1 ht with rfl | rfl
      · rw [show slotAt b true (decide (left e = right e)) = 1 - firstSlot (x, true) (y, true) b
          by cases b <;> simp [firstSlot, slotAt, left, right, Fin.ext_iff],
          show ((left e).rev : ℕ) = l.length + 1 by simp [left, Fin.val_rev]; omega]
        exact hnew.2.symm
      · rw [show slotAt b true (decide (right e = right e)) = 2 - firstSlot (x, true) (y, true) b
          by cases b <;> simp [firstSlot, slotAt],
          show ((right e).rev : ℕ) = l.length by simp [right, Fin.val_rev]; omega]
        exact hnew.1.symm
  · rcases Nat.lt_or_ge d.1 c.1 with hlt | hge
    · simpa only [fslot, fC] using step (hp.first d q hi hlt ht hq)
    · obtain rfl : d = c := Fin.ext (by omega)
      have := (step (hp.free q hi hq)).symm
      rwa [fC, fS, if_pos ht] at this
  · have := step (hp.free q hi (quiet hq))
    rwa [fC, fS, if_neg (quiet' (Nat.zero_le _) hq)] at this

/-- No letter at all moves the position `q`. -/
def IsUntouched (q : Fin (n + 1)) : Prop := ∀ c, ¬ w.Touches c q

open Classical in
theorem codeFits_cap (i : ℕ) (hi : i < n + 1) (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (hl : l.length = i) {p : PartialCode [] (l ++ ([a, a.flip] ++ r))}
    (hp : CodeFits w w.length (i + 1) p) :
    CodeFits w w.length i (p.addCap l r a) ∧
      (p.addCap l r a).numFree =
        p.numFree + if IsUntouched w (⟨i, hi⟩ : Fin (n + 1)).rev then 1 else 0 := by
  set Q : Fin (n + 1) := (⟨i, hi⟩ : Fin (n + 1)).rev
  have hQ : (Q.rev : ℕ) = i := by simp [Q]
  have kept : ∀ {u v}, p.Joins u v → u ≠ .inr i → u ≠ .inr (i + 1) → v ≠ .inr i →
      v ≠ .inr (i + 1) → (p.addCap l r a).Joins
        (PartialCode.capShift i u) (PartialCode.capShift i v) := by
    intro u v h h₁ h₂ h₃ h₄
    rw [← hl]
    refine PartialCode.joins_addCap_of_kept l r a h ?_ ?_ ?_ ?_ <;> rw [hl] <;> assumption
  have hS : 2 * (i + 1) - 1 - i = i + 1 := by omega
  refine ⟨⟨(PartialCode.signs_addCap _ _ _ p).trans hp.signs,
    fun c c' q h h' t t' hq => ?_, fun c q hq h t hc => ?_, fun c q hq h t hc => ?_,
    fun q hq hc => ?_, fun c c' q hq h h' t t' hc hc' => ?_⟩, ?_⟩
  · exact kept (hp.mid c c' q h h' t t' hq) (by simp [slot]) (by simp [slot]) (by simp [slot])
      (by simp [slot])
  · have := kept (hp.last c q (by omega) h t hc) (by simp [slot]) (by simp [slot])
      (by simp [-Fin.val_rev]; omega) (by simp [-Fin.val_rev]; omega)
    simp only [PartialCode.capShift, slot, Sum.map_inr, Sum.map_inl, _root_.id] at this
    rwa [if_pos hq] at this
  · have := kept (hp.first c q (by omega) h t hc) (by simp [-Fin.val_rev]; omega) (by simp [-Fin.val_rev]; omega)
      (by simp [slot]) (by simp [slot])
    simp only [PartialCode.capShift, slot, Sum.map_inr, Sum.map_inl, _root_.id] at this
    rwa [if_neg (by omega),
      show 2 * (i + 1) - 1 - (q.rev : ℕ) - 2 = 2 * i - 1 - (q.rev : ℕ) by omega] at this
  · have := kept (hp.free q (by omega) hc) (by simp [-Fin.val_rev]; omega) (by simp [-Fin.val_rev]; omega)
      (by simp [-Fin.val_rev]; omega) (by simp [-Fin.val_rev]; omega)
    simp only [PartialCode.capShift, Sum.map_inr] at this
    rwa [if_pos hq, if_neg (by omega),
      show 2 * (i + 1) - 1 - (q.rev : ℕ) - 2 = 2 * i - 1 - (q.rev : ℕ) by omega] at this
  · rcases Nat.lt_or_ge i (q.rev : ℕ) with hlt | hge
    · exact kept (hp.wrap c c' q hlt h h' t t' hc hc') (by simp [slot]) (by simp [slot])
        (by simp [slot]) (by simp [slot])
    · obtain rfl : i = (q.rev : ℕ) := by omega
      have h₁ := (hp.last c q (Nat.lt_succ_self _) h t hc).symm
      have h₂ := hp.first c' q (Nat.lt_succ_self _) h' t' hc'
      rw [hS] at h₂
      exact PartialCode.joins_addCap_of_bridge l r a (by rw [hl]; exact h₁.symm)
        (by rw [hl]; exact h₂) (by simp [slot]) (by simp [slot]) (by simp [slot]) (by simp [slot])
  · by_cases hu : IsUntouched w Q
    · rw [if_pos hu]
      have h := hp.free Q (by omega) fun c _ _ => hu c
      rw [hQ, hS] at h
      exact PartialCode.numFree_addCap_of_joins l r a (by rw [hl]; exact h)
    · rw [if_neg hu, Nat.add_zero]
      obtain ⟨c, hc⟩ := exists_isFirst (w := w) (p := Q) (by simpa [IsUntouched] using hu)
      have h := hp.first c Q (by omega) c.isLt hc.1 fun d _ hd => hc.2 d hd
      rw [hQ, hS] at h
      have hne : slot w (slotOf w c false Q) ≠ .inr i := by simp [slot]
      by_cases hl' : Quiet w 0 w.length Q
      · exact absurd hc.1 (hl' c (Nat.zero_le _) c.isLt)
      · obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image
          (Finset.univ.filter fun j : Fin w.length => w.Touches j Q) _root_.id
          ⟨c, by simp [hc.1]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₀ hmax
        have h₀ := hp.last c₀ Q (by omega) c₀.isLt hc₀
          fun d hd _ ht => absurd (Fin.le_def.1 (hmax d ht)) (by simp [-Fin.val_rev]; omega)
        rw [hQ] at h₀
        exact PartialCode.numFree_addCap_of_joins_ne l r a (by rw [hl]; exact h₀.symm)
          (by simp [slot]) (by simp [slot])

theorem codeFits_cupsWord : ∀ (s l r : List (TangleEnd κ)) (W : List (Slice κ (NoCoupon κ)))
    (_ : W = (cupsWord s).map (Slice.whisker · l r)) {t u : List (TangleEnd κ)} (h : IsPath t W u)
    (p : PartialCode [] t), CodeFits w 0 l.length p → p.numFree = 0 →
      CodeFits w 0 (l.length + s.length) (p.addWord W h) ∧ (p.addWord W h).numFree = 0
  | [], l, r, _, hW, _, _, h, p, hp, hn => by
    subst hW; cases h; exact ⟨hp, hn⟩
  | a :: s, l, r, _, hW, _, _, h, p, hp, hn => by
    subst hW
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    have := codeFits_cupsWord s (l ++ [a]) (a.flip :: r) _
      (by simp [List.map_map, Function.comp_def, Slice.whisker]) h₂
      (PartialCode.addSlice _ p)
      (by
        rw [List.length_append, List.length_singleton]
        exact codeFits_cup w l.length (l ++ []) ([] ++ r) a (by simp) hp)
      ((PartialCode.signs_addCup _ _ _ p).2.trans hn)
    rw [show l.length + (a :: s).length = (l ++ [a]).length + s.length by simp; omega]
    exact this

theorem codeFits_wordSlices : ∀ (rest : BraidWord (n + 1)) (k : ℕ), k ≤ w.length →
    w.drop k = rest → ∀ (c : Fin (n + 1) → κ) (R : List (TangleEnd κ))
    {t u : List (TangleEnd κ)} (W : List (Slice κ (NoCoupon κ)))
    (_ : W = (wordSlices c (rest.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))).map
      (Slice.whisker · [] R))
    (h : IsPath t W u) (p : PartialCode [] t), CodeFits w k (n + 1) p → p.numFree = 0 →
      CodeFits w w.length (n + 1) (p.addWord W h) ∧ (p.addWord W h).numFree = 0
  | [], k, hk, hd, c, R, _, _, _, hW, h, p, hp, hn => by
    obtain rfl : k = w.length := le_antisymm hk (List.drop_eq_nil_iff.1 hd)
    subst hW; cases h; exact ⟨hp, hn⟩
  | (e, b) :: rest, k, hk, hd, c, R, _, _, _, hW, h, p, hp, hn => by
    subst hW
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    have hk' : k < w.length := lt_of_le_of_ne hk fun e => by simp [e] at hd
    rw [List.drop_eq_getElem_cons hk', List.cons.injEq] at hd
    have := e.isLt
    exact codeFits_wordSlices rest (k + 1) hk' hd.2 _ R _ rfl h₂ (PartialCode.addSlice _ p)
      (codeFits_letter w ⟨k, hk'⟩ e b hd.1 _ _ _ _
        (by simp [letterSlice, Slice.whisker, upEnds_eq_ofFn, Fin.val_rev]; omega) hp)
      ((PartialCode.numFree_addCrossing _ _ _ _ _ p).trans hn)

open Classical in
/-- One if the position in the given place is moved by no letter. -/
noncomputable def circleAt (i : ℕ) : ℕ :=
  if h : i < n + 1 then if IsUntouched w (⟨i, h⟩ : Fin (n + 1)).rev then 1 else 0 else 0

theorem codeFits_capsWord : ∀ (s l r : List (TangleEnd κ)) (W : List (Slice κ (NoCoupon κ)))
    (_ : W = (capsWord s).map (Slice.whisker · l r)) {t u : List (TangleEnd κ)} (h : IsPath t W u)
    (p : PartialCode [] t), l.length + s.length ≤ n + 1 →
    CodeFits w w.length (l.length + s.length) p →
      CodeFits w w.length l.length (p.addWord W h) ∧ (p.addWord W h).numFree =
        p.numFree + ∑ k ∈ Finset.Ico l.length (l.length + s.length), circleAt w k
  | [], l, r, _, hW, _, _, h, p, _, hp => by
    subst hW; cases h; exact ⟨hp, by simp; rfl⟩
  | a :: s, l, r, _, hW, _, _, h, p, hle, hp => by
    subst hW
    simp only [List.length_cons, ← Nat.add_assoc] at hle hp ⊢
    obtain ⟨W, hW⟩ : ∃ W, W = (capsWord s).map (Slice.whisker (Coupon := NoCoupon κ) ·
      (l ++ [a]) (a.flip :: r)) := ⟨_, rfl⟩
    have key : (capsWord (a :: s)).map (Slice.whisker (Coupon := NoCoupon κ) · l r) =
        W ++ [⟨l, .cap a, r⟩] := by
      simp [hW, capsWord, List.map_map, Function.comp_def, Slice.whisker]
    revert h
    rw [key]
    intro h
    obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1 h
    obtain ⟨e₁, e₂⟩ := h₂
    subst e₁
    cases e₂
    rw [PartialCode.addWord_append W [(⟨l, .cap a, r⟩ : Slice κ (NoCoupon κ))] h₁
      (show IsPath _ [_] _ from ⟨rfl, rfl⟩)]
    obtain ⟨f₁, f₂⟩ := codeFits_capsWord s (l ++ [a]) (a.flip :: r) W hW h₁ p
      (by simp; omega) (by simpa [Nat.add_right_comm] using hp)
    obtain ⟨g₁, g₂⟩ := codeFits_cap w l.length (by omega) l r a rfl
      (by rw [List.length_append, List.length_singleton] at f₁; exact f₁)
    refine ⟨g₁, g₂.trans ((congrArg (· + _) f₂).trans ?_)⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l.length < l.length + s.length + 1),
      List.length_append, List.length_singleton, Nat.add_right_comm _ 1, circleAt,
      dif_pos (by omega)]
    omega

theorem sum_circleAt :
    ∑ k ∈ Finset.Ico 0 (n + 1), circleAt w k = w.closureDiagram.numFreeCircles := by
  classical
  rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (Finset.card_filter (fun p => ∀ c, ¬ w.Touches c p) Finset.univ).symm
  refine Fintype.sum_equiv Fin.revPerm _ _ fun q => ?_
  by_cases h : ∀ c, ¬ w.Touches c q.rev <;> simp [h, circleAt, IsUntouched, q.isLt, Fin.revPerm]

theorem joins_edge {t : List (TangleEnd κ)} {p : PartialCode [] t}
    (hp : CodeFits w w.length 0 p) (x : Fin w.length × Fin 4) :
    p.Joins (slot w x) (slot w (w.closureDiagram.edge x)) := by
  suffices out : ∀ x, w.slotIsOut x = true →
      p.Joins (slot w x) (slot w (w.closureDiagram.edge x)) by
    rcases h : w.slotIsOut x
    · have := out (w.closureDiagram.edge x) (by
        show w.slotIsOut (w.closureEdge x) = true
        rw [slotIsOut_closureEdge, h]; rfl)
      rw [show slot w (w.closureDiagram.edge (w.closureDiagram.edge x)) = slot w x from
        congrArg (slot w) (w.closureDiagram.edge_edge x)] at this
      exact this.symm
    · exact out x h
  intro x hx
  have h := w.touches_slotPos x
  rw [← slotOf_slotPos x, hx, edge_slotOf_out h]
  rcases nextCrossing_spec h with ⟨hlt, hb⟩ | ⟨ha, hb⟩
  · exact hp.mid _ _ _ hlt (Fin.isLt _) h (w.touches_nextCrossing h)
      fun d h₁ h₂ => hb d h₁ h₂
  · exact hp.wrap _ _ _ (Nat.zero_le _) x.1.isLt (Fin.isLt _) h (w.touches_nextCrossing h)
      (fun d h₁ _ => ha d h₁) fun d _ h₂ => hb d h₂

end Round

variable (c : Fin (n + 1) → κ)

theorem slices_closeUp_cutClosure {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (w : BraidWord (n + 1)) (h : topColours c w = c) :
    (closeUp (cutClosure (Coupon := Coupon) c w h)).slices =
      (cupsWord (upEnds c)).map (Slice.whisker · [] []) ++
        ((wordSlices c w).map (Slice.whisker · [] (dualEnds (upEnds c))) ++
          (capsWord (upEnds c)).map (Slice.whisker · [] [])) := by
  have e : upEnds c = (c 0, true) :: upEnds (Fin.tail c) := rfl
  simp [e, closeUp, cutClosure, cupsWord, capsWord, comp, whiskerRight, ofGenerator,
    List.map_map, Function.comp_def, Slice.whisker]

/-- **The closed braid closed up on its right.** Its diagram is that of the closure of the word
read from the other side. -/
theorem linkDiagram_closeUp_cutClosure (w : BraidWord (n + 1))
    (h : topColours c (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = c) :
    (closeUp (cutClosure (Coupon := NoCoupon κ) c
      (w.map (Prod.map Fin.rev _root_.id)) h)).linkDiagram = w.closureDiagram := by
  set d := closeUp (cutClosure (Coupon := NoCoupon κ) c
    (w.map (Prod.map Fin.rev _root_.id)) h)
  have hlen : (upEnds c).length = n + 1 := by simp [upEnds_eq_ofFn]
  suffices key : ∀ (W : List (Slice κ (NoCoupon κ))) (hW : IsPath [] W []),
      W = d.slices →
      Round.CodeFits w w.length 0 ((PartialCode.initial []).addWord W hW) ∧
        ((PartialCode.initial []).addWord W hW).numFree = w.closureDiagram.numFreeCircles by
    obtain ⟨hf, hn⟩ := key _ d.isPath rfl
    refine linkDiagram_eq_of_joins d w.closureDiagram ?_ hn (Round.joins_edge w hf)
    rw [hf.signs, List.take_length]
    exact List.ext_getElem (by simp [closureDiagram]) fun i _ _ => by simp [closureDiagram]
  intro W hW e
  obtain rfl : W = _ := e.trans (slices_closeUp_cutClosure c _ h)
  obtain ⟨_, h₁, h₂⟩ := isPath_append_iff.1 hW
  obtain ⟨_, h₂, h₃⟩ := isPath_append_iff.1 h₂
  rw [PartialCode.addWord_append _ _ h₁ (h₂.append h₃), PartialCode.addWord_append _ _ h₂ h₃]
  obtain ⟨f₁, g₁⟩ := Round.codeFits_cupsWord w (upEnds c) [] [] _ rfl h₁ _
    (Round.codeFits_initial w) rfl
  obtain ⟨f₂, g₂⟩ := Round.codeFits_wordSlices w w 0 (Nat.zero_le _) rfl c _ _ rfl h₂ _
    (by rwa [List.length_nil, Nat.zero_add, hlen] at f₁) g₁
  obtain ⟨f₃, g₃⟩ := Round.codeFits_capsWord w (upEnds c) [] [] _ rfl h₃ _
    (by simp [hlen]) (by rwa [List.length_nil, Nat.zero_add, hlen])
  refine ⟨f₃, g₃.trans ?_⟩
  rw [g₂, hlen]
  simpa using Round.sum_circleAt w

end Canon.BraidWord
