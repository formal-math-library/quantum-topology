import Canon.Lyubashenko.Proofs.Contraction.MinimaMate

/-!
# Two remote minima commute when their arcs are not one loop

If both minima close arcs the two factorisations through the legs of the coend are made one after
the other; if one does, the other passes its closing; if none does, the colours agree.

## Main results

* `Lyubashenko.Contraction.sim_cupShift`: a minimum is carried one place to the left.
* `Lyubashenko.Contraction.sim_cup_cup_of_not_loop`: two minima commute.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

theorem del2_del2 {i q : ℕ} (r : ℕ) (h : i ≤ q) :
    del2 q (del2 i r) = del2 i (del2 (q + 2) r) := by
  rcases lt_or_ge r i with h₀ | h₀
  · have h₁ := h₀.trans_le h
    rw [del2_of_lt h₀, del2_of_lt h₁, del2_of_lt (Nat.lt_add_right 2 h₁), del2_of_lt h₀]
  have e : ∀ p ≤ r, del2 p r = r - 2 := fun p hp => if_neg hp.not_gt
  rw [e i h₀]
  rcases lt_or_ge r (q + 2) with h₁ | h₁
  · rw [del2_of_lt h₁, e i h₀]
    unfold del2
    split_ifs
    · rfl
    · omega
  · have h₂ := Nat.le_sub_of_add_le h₁
    rw [e _ h₁]
    exact (if_neg h₂.not_gt).trans (if_neg (h.trans h₂).not_gt).symm

theorem insert2_insert2 {β : Type u} {L : List β} {i q : ℕ} (x y z w : β) (h : i ≤ q)
    (hq : q ≤ L.length) :
    insert2 (insert2 L i x y) (q + 2) z w = insert2 (insert2 L q z w) i x y := by
  have hl := length_insert2 (show i ≤ L.length by omega) x y
  have hl' := length_insert2 hq z w
  have h₁ : q + 2 ≤ (insert2 L i x y).length := by omega
  have h₂ : i ≤ (insert2 L q z w).length := by omega
  obtain ⟨e0, e1⟩ : ins2 (q + 2) i = i ∧ ins2 (q + 2) (i + 1) = i + 1 :=
    ins2_far (.inl ⟨by omega, rfl⟩)
  obtain ⟨e2, e3⟩ : ins2 i q = q + 2 ∧ ins2 i (q + 1) = q + 2 + 1 := ins2_far (.inr ⟨h, rfl⟩)
  refine ext_ins2 i ?_ ?_ fun n => ?_
  · rw [getElem?_insert2_left h₂]
    have := getElem?_insert2 h₁ z w i
    rw [e0] at this
    rw [this, getElem?_insert2_left (by omega)]
  · rw [getElem?_insert2_right h₂]
    have := getElem?_insert2 h₁ z w (i + 1)
    rw [e1] at this
    rw [this, getElem?_insert2_right (by omega)]
  · rw [getElem?_insert2 h₂]
    rcases eq_or_ne n q with rfl | n₀
    · rw [e2, getElem?_insert2_left h₁, getElem?_insert2_left hq]
    rcases eq_or_ne n (q + 1) with rfl | n₁
    · rw [e3, getElem?_insert2_right h₁, getElem?_insert2_right hq]
    obtain ⟨k, rfl⟩ : ∃ k, n = ins2 q k := ⟨_, (ins2_del2 n₀ n₁).symm⟩
    rw [← ins2_ins2 h, getElem?_insert2 h₁, getElem?_insert2 (by omega), getElem?_insert2 hq]

/-- Across a minimum whose ends have one colour, colours agree. -/
theorem Fit.jump {κ : Type u} {m : ℕ → ℕ} {L : List (TangleEnd κ)} (h : Fit m L) {i n : ℕ}
    (hi : i + 1 < L.length) (hn : n < L.length) (he : L[i]?.map Prod.fst = L[i + 1]?.map Prod.fst) :
    L[Contraction.jump m i n]?.map Prod.fst = L[n]?.map Prod.fst := by
  have a0 := h i (by omega)
  have a1 := h (i + 1) hi
  have an := h n hn
  unfold Contraction.jump
  split_ifs with e e'
  · rw [a1, ← he, ← an, e]
  · rw [a0, he, ← an, e']
  · exact an

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A minimum is carried one place to the left under two crossings. -/
theorem sim_cupShift (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {k : ℕ} {d : Bool}
    (hV : Valid (.cup (k + 1) d :: a) D) :
    Sim j α D (.cup (k + 1) d :: a)
      (.cup k d :: .cross (k + 1) false :: .cross k false :: a) := by
  obtain ⟨hk, ha⟩ := hV
  have hk' : k < D.length := by omega
  obtain ⟨l, r, x, rfl, rfl⟩ : ∃ l r x, D = l ++ x :: r ∧ l.length = k := by
    obtain ⟨l, r, e, e'⟩ := exists_split (L := D) (p := k) (a := D[k]) (by simp)
    exact ⟨l, r, _, e, e'⟩
  rw [show l ++ x :: r = (l ++ [x]) ++ r by simp, show l.length + 1 = (l ++ [x]).length by simp,
    insert2_append] at ha
  have hV' : Valid (.cup l.length d :: .cross (l.length + 1) false :: .cross l.length false :: a)
      (l ++ x :: r) := by
    refine ⟨by simp, ?_⟩
    rw [insert2_append]
    refine ⟨by simp; omega, ?_⟩
    rw [show l ++ d :: (!d) :: x :: r = (l ++ [d]) ++ (!d) :: x :: r by simp,
      show l.length + 1 = (l ++ [d]).length by simp, swapAt_append]
    refine ⟨by simp, ?_⟩
    rw [show (l ++ [d]) ++ x :: (!d) :: r = l ++ d :: x :: (!d) :: r by simp, swapAt_append]
    simpa using ha
  have s := sim_slideCup (α := α) hj true hk' hV'
  refine Sim.trans (Sim.symm ?_) s
  refine Sim.trans (Sim.append [Ev.cup (l.length + 1) d, Ev.cross l.length true] s.left
    fun E hE => sim_crossingPair true hE.1 ?_) ?_
  · have := hE.2.2
    have e : swapAt (swapAt E (l.length + 1)) (l.length + 1) = E := by
      refine List.ext_getElem? fun n => ?_
      rw [getElem?_swapAt _ _ _ (by rw [length_swapAt]; exact hE.1),
        getElem?_swapAt _ _ _ hE.1, Equiv.swap_apply_self]
    rwa [e] at this
  refine Sim.append [Ev.cup (l.length + 1) d] ⟨by simp, ?_⟩ fun E hE =>
    sim_crossingPair true hE.1 ?_
  · rw [show l ++ x :: r = (l ++ [x]) ++ r by simp,
      show l.length + 1 = (l ++ [x]).length by simp, insert2_append]
    refine ⟨by simp, ?_⟩
    rw [show l ++ [x] ++ d :: (!d) :: r = l ++ x :: d :: (!d) :: r by simp, swapAt_append]
    refine ⟨by simp, ?_⟩
    rw [swapAt_append]
    simpa using ha
  · have := hE.2.2
    have e : swapAt (swapAt E l.length) l.length = E := by
      refine List.ext_getElem? fun n => ?_
      rw [getElem?_swapAt _ _ _ (by rw [length_swapAt]; exact hE.1),
        getElem?_swapAt _ _ _ hE.1, Equiv.swap_apply_self]
    rwa [e] at this

open Classical in
/-- On each line with an end of the coend after `l`, a factorisation through the legs there. -/
def liftV (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (l : List (TangleEnd C)) (d : Bool) (K : Val C) :
    Val C := fun L =>
  if h : ∃ H, IsLift j l (L.drop (l.length + 1)) d K H then h.choose L else 0

theorem isLift_liftV {l t : List (TangleEnd C)} {d : Bool} {K : Val C}
    (h : ∃ H, IsLift j l t d K H) : IsLift j l t d K (liftV j l d K) := by
  intro X
  refine Eq.trans (pullW_congr (t := l ++ (F, true) :: t) ?_ ?_) (h.choose_spec X)
  · exact ⟨by simp [legS, Slice.src, Generator.src],
      by simp [IsPath, legS, Slice.tgt, Generator.tgt]⟩
  · have e : (l ++ (F, true) :: t).drop (l.length + 1) = t := by simp [← List.drop_drop]
    have key : ∀ t', t' = t → ∀ h' : ∃ H, IsLift j l t' d K H,
        h'.choose (l ++ (F, true) :: t) = h.choose (l ++ (F, true) :: t) := by
      rintro _ rfl _; rfl
    unfold liftV
    rw [dif_pos (e.symm ▸ h)]
    exact key _ e _

/-- A morphism on a strand to the right passes the legs. -/
theorem isLift_arrV {l u r : List (TangleEnd C)} {d : Bool} {K H : Val C} {a b : TangleEnd C}
    (f : endObject id a ⟶ endObject id b) (hH : IsLift j l (u ++ b :: r) d K H) {p : ℕ}
    (hp : p = l.length + 2 + u.length) :
    IsLift j l (u ++ a :: r) d (arrV p f K) (pullW [arrowS (l ++ (F, true) :: u) r f] H) := by
  intro X
  rw [pullW_run]
  have hp' : p = (l ++ (pairLine d X X ++ u)).length := by
    cases d <;> simp <;> omega
  have e := pullW_interchange (.coupon (legBox j d X)) (.coupon (arrow f)) l u r H
  refine Eq.trans e (Eq.trans ?_ (eq_of_line_eq
    (show l ++ (pairLine d X X ++ (u ++ a :: r)) = (l ++ (pairLine d X X ++ u)) ++ a :: r by simp)
    (hp' ▸ arrV_append f K _ r)).symm)
  refine Eq.trans (congrFun (pullW_append [_] [_] H) _) (pullW_congr
    (t := l ++ (pairLine d X X ++ (u ++ b :: r))) ?_ (hH X))
  exact ⟨by simp [Slice.src], by simp [IsPath, Slice.tgt]; rfl⟩

/-- Two closed arcs may be closed in either order. -/
theorem zv_closeClose (hj : IsRightDualCoend F j) {a : List Ev} {l u r : List (TangleEnd C)}
    {d e : Bool} {p q : ℕ} (hp : p = l.length + 2 + u.length) (hq : q + 2 = p)
    (hV : Valid a (l.map Prod.snd ++ d :: (!d) :: (u.map Prod.snd ++ e :: (!e) :: r.map Prod.snd)))
    (hP : mate a l.length = l.length + 1) (hQ : mate a p = p + 1)
    (hA : mate (.cup p e :: a) l.length = l.length + 1)
    (hB : mate (.cup l.length d :: a) q = q + 1) :
    zv j α (.cup l.length d :: .cup p e :: a) (l ++ (u ++ r)) =
      zv j α (.cup q e :: .cup l.length d :: a) (l ++ (u ++ r)) := by
  obtain rfl : q = (l ++ ([] ++ u)).length := by simp; omega
  have hex : ∀ A B : TangleEnd C, A.2 = e → B.2 = (!e) →
      ∃ H, IsLift j l (u ++ A :: B :: r) d (zv j α a) H := fun A B hA hB =>
    exists_isLift_zv hj (by simpa [hA, hB] using hV) hP
  have hspec : ∀ Y : C, IsLift j l (u ++ (pairLine e Y Y ++ r)) d (zv j α a)
      (liftV j l d (zv j α a)) := fun Y => isLift_liftV (by
    rw [pairLine_self]; exact hex _ _ rfl rfl)
  -- the family behind the first legs is dinatural in the colour of the second arc
  obtain ⟨H, hH⟩ : ∃ H, IsLift j (l ++ (F, true) :: u) r e (liftV j l d (zv j α a)) H := by
    refine exists_isLift hj _ _ _ _ fun A B g => ?_
    have hspec' : ∀ Y : C, IsLift j l (u ++ [(Y, e), (Y, !e)] ++ r) d (zv j α a)
        (liftV j l d (zv j α a)) := fun Y => by simpa [pairLine_self] using hspec Y
    cases e
    · have up := isLift_arrV (j := j) (a := (A, true)) (b := (B, true)) (u := u ++ [(B, false)])
        (r := r) g (by simpa using hspec' B) (p := p + 1) (by simp; omega)
      have down := isLift_arrV (j := j) (a := (B, false)) (b := (A, false)) (u := u)
        (r := (A, true) :: r) (rightAdjointMate g) (by simpa using hspec' A) (p := p) hp
      simp only [List.append_assoc, List.singleton_append] at up
      have hd : IsLift j l (u ++ (B, false) :: (A, true) :: r) d
          (arrV p (a := (B, false)) (b := (A, false)) (rightAdjointMate g) (zv j α a))
          (pullW [upS (l ++ (F, true) :: (u ++ [(B, false)])) r g] (liftV j l d (zv j α a))) := by
        intro X
        refine (up X).trans (slide hj hV g (by simp [pairLine_self]) ?_ ?_ ?_)
        · rw [pairLine_self, hp, List.getElem?_append_right (by omega)]
          simp [show l.length + 2 + u.length + 1 - l.length = u.length + 1 + 2 by omega]
        · rw [pairLine_self, hp, List.getElem?_append_right (by omega)]
          simp [show l.length + 2 + u.length - l.length = u.length + 2 by omega]
        · rw [← hQ, hV.mate.inv _ (by simp; omega)]
      have := hd.ext hj down
      simp [upW, downW, upS, downS, arrowS, Slice.whisker] at this ⊢
      exact eq_of_line_eq (by simp) this
    · have up := isLift_arrV (j := j) (a := (A, true)) (b := (B, true)) (u := u)
        (r := (B, false) :: r) g (by simpa using hspec' B) (p := p) hp
      have down := isLift_arrV (j := j) (a := (B, false)) (b := (A, false))
        (u := u ++ [(A, true)]) (r := r) (rightAdjointMate g) (by simpa using hspec' A)
        (p := p + 1) (by simp; omega)
      simp only [List.append_assoc, List.singleton_append] at down
      have hd : IsLift j l (u ++ (A, true) :: (B, false) :: r) d
          (arrV (p + 1) (a := (B, false)) (b := (A, false)) (rightAdjointMate g) (zv j α a))
          (pullW [upS (l ++ (F, true) :: u) ((B, false) :: r) g] (liftV j l d (zv j α a))) := by
        intro X
        refine (up X).trans (slide hj hV g (by simp [pairLine_self]) ?_ ?_ hQ)
        · rw [pairLine_self, hp, List.getElem?_append_right (by omega)]
          simp [show l.length + 2 + u.length - l.length = u.length + 2 by omega]
        · rw [pairLine_self, hp, List.getElem?_append_right (by omega)]
          simp [show l.length + 2 + u.length + 1 - l.length = u.length + 1 + 2 by omega]
      have := hd.ext hj down
      simp [upW, downW, upS, downS, arrowS, Slice.whisker] at this ⊢
      exact eq_of_line_eq (by simp) this
  -- the inner closing factors through the first legs
  have hlift : IsLift j l (u ++ r) d (zv j α (.cup p e :: a))
      (closeV j α (l ++ ([(F, true)] ++ u)).length e (liftV j l d (zv j α a))) := by
    intro X
    have ep : p = (l ++ ((Generator.coupon (legBox j d X)).src ++ u)).length := by
      cases d <;> simp [Generator.src] <;> omega
    rw [zv_cup_closeV _ _ hQ, ep]
    have e' := closeV_slice_left (α := α) hj (.coupon (legBox j d X)) l u r e
      (K := liftV j l d (zv j α a)) (K₀ := zv j α a) (fun Y => (hspec Y X).symm) hH
    exact e'.symm
  rw [zv_cup_close hj _ _ _ _ hA hlift, zv_cup_closeV _ _ hB]
  refine (closeV_slice_left (α := α) hj
    (.coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv)) l u r e
    (K := liftV j l d (zv j α a)) (K₀ := zv j α (.cup l.length d :: a)) (fun Y => ?_) hH).symm
  exact zv_cup_close hj a d l _ hP (hspec Y)

omit [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem endAt_insert2 {L : List (TangleEnd C)} {i : ℕ} (hi : i ≤ L.length) (a b : TangleEnd C)
    {y : ℕ} (h₀ : y ≠ i) (h₁ : y ≠ i + 1) : endAt (insert2 L i a b) y = endAt L (del2 i y) := by
  simp only [endAt, List.getD_eq_getElem?_getD]
  conv_lhs => rw [← ins2_del2 h₀ h₁]
  rw [getElem?_insert2 hi]

/-- Two minima commute when their arcs are not one loop. -/
theorem sim_cup_cup_of_not_loop (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool}
    {i q : ℕ} {d e : Bool} (h : i ≤ q) (hV : Valid (.cup i d :: .cup (q + 2) e :: a) D)
    (hloop : mate a i ≠ i + 1 → jump (mate a) (q + 2) i ≠ i + 1) :
    Sim j α D (.cup i d :: .cup (q + 2) e :: a) (.cup q e :: .cup i d :: a) := by
  obtain ⟨hi, hp, ha⟩ := hV
  have hlen := length_insert2 hi d (!d)
  have hq : q ≤ D.length := Nat.le_of_add_le_add_right (hlen ▸ hp)
  have hlen' := length_insert2 hp e (!e)
  have ha' : Valid a (insert2 (insert2 D q e !e) i d !d) := by
    rwa [← insert2_insert2 _ _ _ _ h hq]
  have hm := ha.mate
  have hqP : q + 2 + 1 < (insert2 (insert2 D i d !d) (q + 2) e !e).length := by
    rw [hlen']
    exact (Nat.lt_succ_self _).trans_le (Nat.add_le_add_right hp 2)
  have hiq : i + 1 < q + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le h)
  have hqP' := Nat.lt_of_succ_lt hqP
  have hiP : i + 1 < (insert2 (insert2 D i d !d) (q + 2) e !e).length := hiq.trans hqP'
  have hiP' := Nat.lt_of_succ_lt hiP
  obtain ⟨i₀, i₁⟩ : ins2 (q + 2) i = i ∧ ins2 (q + 2) (i + 1) = i + 1 := ins2_far (.inl ⟨hiq, rfl⟩)
  obtain ⟨q₀, q₁⟩ : ins2 i q = q + 2 ∧ ins2 i (q + 1) = q + 2 + 1 := ins2_far (.inr ⟨h, rfl⟩)
  refine ⟨⟨hi, hp, ha⟩, ⟨hq, by rw [length_insert2 hq]; exact Nat.le_add_right_of_le hi, ha'⟩,
    fun n hn => mate_cup_cup hm d e h hqP (by rw [hlen', hlen]; exact ins2_lt i (ins2_lt q hn)),
    fun L hL hf => ?_⟩
  subst hL
  obtain ⟨j0, j1, -⟩ := hm.jump_ne hqP hiP' (Nat.lt_of_succ_lt hiq).ne
    (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hiq)).ne
  obtain ⟨k0, k1, -⟩ := hm.jump_ne hiP hqP' (Nat.lt_of_succ_lt hiq).ne' hiq.ne'
  have hA : mate (.cup (q + 2) e :: a) i = i + 1 ↔ mate a i = i + 1 := by
    rw [mate_cup, i₀]
    refine ⟨fun c => by_contra fun hc => hloop hc ?_, fun c => ?_⟩
    · rw [← ins2_del2 j0 j1, c, i₁]
    · rw [jump, c, if_neg hiq.ne, if_neg (Nat.lt_succ_of_lt hiq).ne, del2_of_lt hiq]
  -- across the first minimum the ends of the second are paired only if they were before
  have hz : jump (mate a) i (q + 2) = q + 2 + 1 ↔ mate a (q + 2) = q + 2 + 1 := by
    unfold jump
    split_ifs with c c'
    · refine iff_of_false (fun c₁ => ?_) (c ▸ (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hiq)).ne)
      have e₁ := hm.inv _ hiP
      have e₂ := hm.inv _ hqP'
      rw [c₁] at e₁
      rw [c] at e₂
      exact hloop (e₂ ▸ hiq.ne') (by rw [jump, if_pos e₂, e₁])
    · refine iff_of_false (fun c₁ => ?_) (c' ▸ (Nat.lt_succ_of_lt hiq).ne)
      exact hloop (c₁ ▸ (Nat.lt_succ_of_lt hiq).ne')
        (by rw [jump, c₁, if_neg (Nat.succ_ne_self _), if_pos rfl, c'])
    · rfl
  have hz' : jump (mate a) i (q + 2) ≠ q + 2 := by
    unfold jump
    split_ifs with c c'
    · intro c₁
      have e₁ := hm.inv _ hiP
      rw [c₁, c] at e₁
      exact Nat.succ_ne_self i e₁.symm
    · intro c₁
      have e₁ := hm.inv _ hiP'
      rw [c₁, c'] at e₁
      exact Nat.succ_ne_self i e₁
    · exact hm.ne hqP'
  have hB : mate (.cup i d :: a) q = q + 1 ↔ mate a (q + 2) = q + 2 + 1 := by
    rw [mate_cup, q₀, ← hz]
    exact ⟨fun c => by rw [← ins2_del2 k0 k1, c, q₁],
      fun c => by rw [c]; exact del2_add_two (Nat.le_succ_of_le h)⟩
  have hiL : i ≤ L.length := by simpa using hi
  have hqL : q ≤ L.length := by simpa using hq
  obtain ⟨l, t, rfl, rfl⟩ : ∃ l t, L = l ++ t ∧ l.length = i :=
    ⟨L.take i, L.drop i, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨u, r, rfl, rfl⟩ : ∃ u r, t = u ++ r ∧ l.length + u.length = q :=
    ⟨t.take (q - l.length), t.drop (q - l.length), (List.take_append_drop _ _).symm, by
      simp at hqL ⊢; omega⟩
  have hline : insert2 (insert2 ((l ++ (u ++ r)).map Prod.snd) l.length d !d)
      (l.length + u.length + 2) e (!e) =
      l.map Prod.snd ++ d :: (!d) :: (u.map Prod.snd ++ e :: (!e) :: r.map Prod.snd) := by
    rw [List.map_append, show l.length = (l.map Prod.snd).length by simp, insert2_append,
      show (l.map Prod.snd).length + u.length + 2 =
        (l.map Prod.snd ++ d :: (!d) :: u.map Prod.snd).length by simp; omega,
      show l.map Prod.snd ++ d :: (!d) :: (u ++ r).map Prod.snd =
        (l.map Prod.snd ++ d :: (!d) :: u.map Prod.snd) ++ r.map Prod.snd by simp,
      insert2_append]
    simp
  rw [hline] at ha hm hiP hiP' hqP hqP'
  have hins : ∀ X, l ++ (pairLine d X X ++ (u ++ r)) =
      insert2 (l ++ (u ++ r)) l.length (X, d) (X, !d) := fun X => by
    rw [insert2_append, pairLine_self]; rfl
  have hins' : ∀ Y, l ++ (u ++ (pairLine e Y Y ++ r)) =
      insert2 (l ++ (u ++ r)) (l.length + u.length) (Y, e) (Y, !e) := fun Y => by
    rw [← List.append_assoc l u r, show l.length + u.length = (l ++ u).length by simp,
      insert2_append, pairLine_self]
    simp
  by_cases hcP : mate a l.length = l.length + 1 <;>
    by_cases hcQ : mate a (l.length + u.length + 2) = l.length + u.length + 2 + 1
  · exact zv_closeClose hj (by omega) (by omega) ha hcP hcQ (hA.2 hcP) (hB.2 hcQ)
  · -- the first arc closes, the second minimum continues an arc
    have hcP' : mate a (l.length + 1) = l.length := by rw [← hcP, hm.inv _ hiP']
    have hr : mate a (l.length + u.length + 2) ≠ l.length ∧
        mate a (l.length + u.length + 2) ≠ l.length + 1 :=
      ⟨fun c => hiq.ne (hcP.symm.trans ((congrArg (mate a) c).symm.trans (hm.inv _ hqP'))),
        fun c => (Nat.lt_of_succ_lt hiq).ne
          (hcP'.symm.trans ((congrArg (mate a) c).symm.trans (hm.inv _ hqP')))⟩
    have hcol : ∀ X : C, joinColour a (l ++ (pairLine d X X ++ (u ++ r)))
        (l.length + u.length + 2) =
          joinColour (.cup l.length d :: a) (l ++ (u ++ r)) (l.length + u.length) := fun X => by
      have e₀ : jump (mate a) l.length (l.length + u.length + 2) =
          mate a (l.length + u.length + 2) := by simp [jump, hr]
      rw [hins, joinColour, joinColour, mate_cup, q₀, e₀,
        endAt_insert2 (y := del2 (l.length + u.length + 2) (mate a (l.length + u.length + 2)))
          hiL _ _ (del2_ne (hm.ne hqP') hcQ i₀ hr.1) (del2_ne (hm.ne hqP') hcQ i₁ hr.2),
        ← del2_del2 (i := l.length) (q := l.length + u.length) _ h]
    generalize hc₀ : joinColour (.cup l.length d :: a) (l ++ (u ++ r)) (l.length + u.length) = c
      at hcol
    obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (l := l)
      (r := u ++ (Generator.tgt (.cup (c, e) : Generator C (Box C)) ++ r)) (d := d) (w := a)
      (by simpa [Generator.tgt, TangleEnd.flip] using ha) hcP
    have hB' : zv j α (.cup (l.length + u.length) e :: .cup l.length d :: a) (l ++ (u ++ r)) =
        pullW [⟨l ++ u, .cup (c, e), r⟩] (zv j α (.cup l.length d :: a)) (l ++ (u ++ r)) :=
      zv_cup_read _ e (by simp) (by simp) (fun e' => hcQ (hB.1 e')) hc₀
    rw [zv_cup_closeV _ _ (hA.2 hcP), hB']
    refine Eq.trans ?_ (pullW_congr (t := l ++ (u ++ ((c, e) :: (c, !e) :: r))) ?_
      (zv_cup_closeV (j := j) (α := α) d _ hcP).symm)
    · have e' := closeV_slice_right (α := α) hj (.cup (c, e)) l u r d (K := zv j α a)
        (K₀ := zv j α (.cup (l.length + u.length + 2) e :: a))
        (fun X => zv_cup_read _ e (by cases d <;> simp <;> omega) (by simp [Generator.src])
          (by simpa using hcQ) (by simpa [Generator.src] using hcol X)) hH
      simpa [Generator.src] using e'
    · exact ⟨by simp [Slice.src, Generator.src],
        by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
  · -- the second arc closes, the first minimum continues an arc
    have hcQ' : mate a (l.length + u.length + 2 + 1) = l.length + u.length + 2 := by
      rw [← hcQ, hm.inv _ hqP']
    have hr : mate a l.length ≠ l.length + u.length + 2 ∧
        mate a l.length ≠ l.length + u.length + 2 + 1 :=
      ⟨fun c => (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hiq)).ne'
          (hcQ.symm.trans ((congrArg (mate a) c).symm.trans (hm.inv _ hiP'))),
        fun c => (Nat.lt_of_succ_lt hiq).ne'
          (hcQ'.symm.trans ((congrArg (mate a) c).symm.trans (hm.inv _ hiP')))⟩
    have hcol : ∀ Y : C, joinColour a (l ++ (u ++ (pairLine e Y Y ++ r))) l.length =
          joinColour (.cup (l.length + u.length + 2) e :: a) (l ++ (u ++ r)) l.length := fun Y => by
      have e₀ : jump (mate a) (l.length + u.length + 2) l.length = mate a l.length := by
        simp [jump, hr]
      rw [hins', joinColour, joinColour, mate_cup, i₀, e₀,
        endAt_insert2 (y := del2 l.length (mate a l.length))
          hqL _ _ (del2_ne (hm.ne hiP') hcP q₀ hr.1) (del2_ne (hm.ne hiP') hcP q₁ hr.2),
        del2_del2 (i := l.length) (q := l.length + u.length) _ h]
    generalize hc₀ : joinColour (.cup (l.length + u.length + 2) e :: a) (l ++ (u ++ r)) l.length = c
      at hcol
    obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj
      (l := l ++ (Generator.tgt (.cup (c, d) : Generator C (Box C)) ++ u)) (r := r) (d := e)
      (w := a) (by simpa [Generator.tgt, TangleEnd.flip] using ha)
      (by rw [show (l ++ (Generator.tgt (.cup (c, d) : Generator C (Box C)) ++ u)).length =
          l.length + u.length + 2 by simp [Generator.tgt]; omega]; exact hcQ)
    have hA' : zv j α (.cup l.length d :: .cup (l.length + u.length + 2) e :: a) (l ++ (u ++ r)) =
        pullW [⟨l, .cup (c, d), u ++ r⟩] (zv j α (.cup (l.length + u.length + 2) e :: a))
          (l ++ (u ++ r)) :=
      zv_cup_read _ d rfl rfl (fun e' => hcP (hA.1 e')) hc₀
    rw [hA', zv_cup_closeV _ _ (hB.2 hcQ)]
    refine Eq.trans (pullW_congr (t := l ++ ((c, d) :: (c, !d) :: (u ++ r))) ?_
      (zv_cup_closeV (j := j) (α := α) e _ hcQ)) ?_
    · exact ⟨by simp [Slice.src, Generator.src],
        by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
    have e' := closeV_slice_left (α := α) hj (.cup (c, d)) l u r e (K := zv j α a)
        (K₀ := zv j α (.cup l.length d :: a))
        (fun Y => zv_cup_read _ d rfl (by simp [Generator.src]) hcP
          (by simpa [Generator.src] using hcol Y)) hH
    simpa [Generator.src, Generator.tgt, add_comm, add_left_comm, add_assoc] using e'.symm
  · -- both minima continue arcs
    have hcA : mate (.cup (l.length + u.length + 2) e :: a) l.length ≠ l.length + 1 :=
      fun e' => hcP (hA.1 e')
    have hV₁ : Valid (.cup (l.length + u.length + 2) e :: a)
        (insert2 ((l ++ (u ++ r)).map Prod.snd) l.length d !d) := ⟨hp, hline.symm ▸ ha⟩
    generalize hx₀ : joinColour (.cup (l.length + u.length + 2) e :: a) (l ++ (u ++ r)) l.length = x
    have hx : (l ++ (u ++ r))[del2 l.length (mate (.cup (l.length + u.length + 2) e :: a)
        l.length)]?.map Prod.fst = some x := by
      rw [← hx₀]
      exact getElem?_map_joinColour (by simpa using del2_mate_lt hi hV₁ hcA)
    have hf₁ := Fit.insert2_join d x (by simp) hcA hV₁ hx hf
    generalize hy₀ : joinColour a (insert2 (l ++ (u ++ r)) l.length (x, d) (x, !d))
      (l.length + u.length + 2) = y
    have hmap₁ : (insert2 (l ++ (u ++ r)) l.length (x, d) (x, !d)).map Prod.snd =
        insert2 ((l ++ (u ++ r)).map Prod.snd) l.length d !d := by
      simp [Contraction.insert2]
    have hlen₁ := congrArg List.length hmap₁
    rw [List.length_map] at hlen₁
    have hy := getElem?_map_joinColour (w := a) (i := l.length + u.length + 2)
      (L := insert2 (l ++ (u ++ r)) l.length (x, d) (x, !d))
      (hlen₁.symm ▸ del2_mate_lt (D := insert2 ((l ++ (u ++ r)).map Prod.snd) l.length
        d !d) hp (hline.symm ▸ ha) hcQ)
    rw [hy₀] at hy
    have hf₂ := Fit.insert2_join e y (hlen₁.symm ▸ hp) hcQ
      (by rw [hmap₁, hline]; exact ha) hy hf₁
    have hx₁ : insert2 (l ++ (u ++ r)) l.length (x, d) (x, !d) =
        (l ++ (x, d) :: (x, !d) :: u) ++ r := by rw [insert2_append]; simp
    rw [hx₁, show l.length + u.length + 2 = (l ++ (x, d) :: (x, !d) :: u).length by
      simp; omega, insert2_append] at hf₂
    simp only [List.append_assoc, List.cons_append] at hf₂
    have hP₁ : (l ++ (x, d) :: (x, !d) :: (u ++ (y, e) :: (y, !e) :: r))[l.length]?.map Prod.fst =
        some x ∧ (l ++ (x, d) :: (x, !d) :: (u ++ (y, e) :: (y, !e) :: r))[l.length + 1]?.map
          Prod.fst = some x := by simp
    have hQ₁ := getElem?_far (l := l) (m := u) (r := r) (x := (x, d)) (y := (x, !d))
      (a := (y, e)) (b := (y, !e)) (p := l.length + u.length + 2) (by omega)
    -- places of the line of both minima read in the lines of one and none
    have hget : ∀ z, z ≠ l.length → z ≠ l.length + 1 →
        (l ++ (x, d) :: (x, !d) :: (u ++ (y, e) :: (y, !e) :: r))[z]? =
          (l ++ (u ++ (y, e) :: (y, !e) :: r))[del2 l.length z]? := fun z z₀ z₁ => by
      conv_lhs => rw [← insert2_append, ← ins2_del2 z₀ z₁]
      rw [getElem?_insert2 (by simp)]
    have hget' : ∀ z, z ≠ l.length + u.length → z ≠ l.length + u.length + 1 →
        (l ++ (u ++ (y, e) :: (y, !e) :: r))[z]? =
          (l ++ (u ++ r))[del2 (l.length + u.length) z]? := fun z z₀ z₁ => by
      conv_lhs => rw [show l ++ (u ++ (y, e) :: (y, !e) :: r) =
        (l ++ u) ++ (y, e) :: (y, !e) :: r by simp, ← insert2_append, List.length_append,
        ← ins2_del2 z₀ z₁]
      rw [getElem?_insert2 (by simp), List.append_assoc]
    have hcolP : joinColour a (l ++ (u ++ (y, e) :: (y, !e) :: r)) l.length = x := by
      have e₁ := hf₂ l.length (by simp)
      rw [hget _ (hm.ne hiP') hcP, hP₁.1] at e₁
      rw [joinColour, endAt, List.getD_eq_getElem?_getD]
      obtain ⟨w, hw, hw'⟩ := Option.map_eq_some_iff.1 e₁
      rw [hw]; exact hw'
    have hcolQ : joinColour (.cup l.length d :: a) (l ++ (u ++ r)) (l.length + u.length) = y := by
      have e₁ := hf₂.jump (i := l.length) (n := l.length + u.length + 2) (by simp)
        (by simp; omega) (hP₁.1.trans hP₁.2.symm)
      rw [hQ₁.1, hget _ k0 k1, hget' _ (del2_ne k0 k1 q₀ hz')
        (del2_ne k0 k1 q₁ fun c => hcQ (hz.1 c))] at e₁
      rw [joinColour, mate_cup, q₀, endAt, List.getD_eq_getElem?_getD]
      obtain ⟨w, hw, hw'⟩ := Option.map_eq_some_iff.1 e₁
      rw [hw]; exact hw'
    exact zv_interchange (.cup (x, d)) (.cup (y, e)) l u r
      (zv_cup_read _ d rfl rfl hcA hx₀)
      (zv_cup_read _ e (by simp [Generator.tgt]; omega)
        (by simp [Generator.src, Generator.tgt]) hcQ
        (by rw [← hy₀, insert2_append]; simp [Generator.src, Generator.tgt, TangleEnd.flip]))
      (zv_cup_read _ e (by simp [Generator.src]) (by simp [Generator.src])
        (fun e' => hcQ (hB.1 e')) hcolQ)
      (zv_cup_read _ d rfl (by simp [Generator.src]) hcP
        (by simpa [Generator.src, Generator.tgt, TangleEnd.flip] using hcolP))

end Lyubashenko.Contraction
