import Canon.Lyubashenko.Proofs.Contraction.Sim

/-!
# Moves of events on neighbouring strands keep the contraction

The second and third moves, the straightening of a strand, the framed first move and a strand
that passes a maximum or a minimum give similar words.  When the minimum closes an arc, the legs
of the coend and the element put in pass the strand by naturality of the braiding.

## Main results

* `Lyubashenko.Contraction.sim_crossingPair`, `Lyubashenko.Contraction.sim_triangle`,
  `Lyubashenko.Contraction.sim_zigzagLeft`, `Lyubashenko.Contraction.sim_zigzagRight`,
  `Lyubashenko.Contraction.sim_curl`, `Lyubashenko.Contraction.sim_slideCap`,
  `Lyubashenko.Contraction.sim_slideCup`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

theorem swapAt_append {β : Type u} : ∀ (l r : List β) (a b : β),
    swapAt (l ++ a :: b :: r) l.length = l ++ b :: a :: r
  | [], _, _, _ => rfl
  | c :: l, r, a, b => congrArg (List.cons c) (swapAt_append l r a b)

theorem erase2_append {β : Type u} (l r : List β) (a b : β) :
    erase2 (l ++ a :: b :: r) l.length = l ++ r := by
  simp [erase2]

theorem insert2_append {β : Type u} (l r : List β) (a b : β) :
    insert2 (l ++ r) l.length a b = l ++ a :: b :: r := by
  simp [insert2]

/-- A minimum and then a maximum on its left keep the pairing of the ends. -/
theorem mate_zigzagLeft {a : List Ev} {k n : ℕ} {d : Bool} (hk : mate a k ≠ k) :
    mate (.cup (k + 1) d :: .cap k :: a) n = mate a n := by
  have e : ins2 k k = k + 1 + 1 := ins2_of_le le_rfl
  have hd : ∀ {r}, r ≠ k → del2 (k + 1) (ins2 k r) = r := fun h => by
    rw [← ins2_succ h, del2_ins2]
  rw [mate_cup, jump]
  rcases eq_or_ne n k with rfl | h
  · rw [ins2_of_lt (Nat.lt_succ_self n), mate_cap_left, if_pos rfl, ← e, mate_cap_ins2, hd hk]
  rw [ins2_succ h, mate_cap_ins2, if_neg (ins2_ne _ _).2]
  rcases eq_or_ne (mate a n) k with h' | h'
  · rw [h', if_pos e, mate_cap_right, del2_of_lt (Nat.lt_succ_self k)]
  · rw [if_neg fun q => h' (ins2_injective k (q.trans e.symm)), hd h']

/-- A minimum and then a maximum on its right keep the pairing of the ends. -/
theorem mate_zigzagRight {a : List Ev} {k n : ℕ} {d : Bool} (hk : mate a k ≠ k) :
    mate (.cup k d :: .cap (k + 1) :: a) n = mate a n := by
  have e : ins2 (k + 1) k = k := ins2_of_lt (Nat.lt_succ_self k)
  have e' : mate (.cap (k + 1) :: a) k = ins2 (k + 1) (mate a k) := by rw [← mate_cap_ins2, e]
  have hd : ∀ {r}, r ≠ k → del2 k (ins2 (k + 1) r) = r := fun h => by rw [ins2_succ h, del2_ins2]
  rw [mate_cup, jump]
  rcases eq_or_ne n k with rfl | h
  · rw [ins2_of_le le_rfl, mate_cap_right, if_neg (Nat.succ_ne_self n), if_pos rfl, e', hd hk]
  rw [← ins2_succ h, mate_cap_ins2]
  rcases eq_or_ne (mate a n) k with h' | h'
  · rw [h', if_pos e, mate_cap_left, del2_add_two le_rfl]
  · rw [if_neg fun q => h' (ins2_injective _ (q.trans e.symm)), if_neg (ins2_ne _ _).1, hd h']

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A slice followed by a word. -/
theorem pullW_cons_congr {L t : List (TangleEnd C)} {x : Sl C} (h : IsPath L [x] t) {K K' : Val C}
    {w : List (Sl C)} (hK : K t = pullW w K' t) : pullW [x] K L = pullW (x :: w) K' L :=
  pullW_congr h hK

/-- A crossing followed by the opposite crossing may be taken away. -/
theorem sim_crossingPair {a : List Ev} {D : List Bool} {k : ℕ} (o : Bool) (hk : k + 1 < D.length)
    (ha : Valid a D) : Sim j α D (.cross k o :: .cross k (!o) :: a) a := by
  have hs : swapAt (swapAt D k) k = D := by
    refine List.ext_getElem? fun n => ?_
    rw [getElem?_swapAt _ _ _ (by rw [Canon.SlicedTangle.length_swapAt]; exact hk),
      getElem?_swapAt _ _ _ hk, Equiv.swap_apply_self]
  refine ⟨⟨hk, by rw [Canon.SlicedTangle.length_swapAt]; exact hk, hs.symm ▸ ha⟩, ha,
    fun n _ => by simp [mate], fun L hL hf => ?_⟩
  obtain ⟨l, x, y, r, rfl, rfl⟩ : ∃ l x y r, L = l ++ x :: y :: r ∧ l.length = k := by
    have hk' : k + 1 < L.length := by simpa [← hL] using hk
    obtain ⟨l, r, e, e'⟩ := exists_split (L := L) (p := k) (a := L[k]'(by omega)) (by simp)
    cases r with
    | nil => rw [e] at hk'; simp at hk'; omega
    | cons y r => exact ⟨l, _, y, r, e, e'⟩
  have p₁ : IsPath (l ++ x :: y :: r) [(⟨l, .crossing x y o, r⟩ : Sl C)] (l ++ y :: x :: r) :=
    ⟨rfl, rfl⟩
  rw [zv_cross_append, pullW_cons_congr p₁ (zv_cross_append a (!o) l r y x)]
  have e := pullW_eq_of_evalEq (evalEq_crossingPair id boxMap x y o) l r
    (L := l ++ x :: y :: r) (t := l ++ x :: y :: r) (t' := l ++ x :: y :: r)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath]) (zv j α a)
  simpa [Slice.whisker] using e

/-- The third move. -/
theorem sim_triangle {a : List Ev} {D : List Bool} {k : ℕ}
    (hV : Valid (.cross k true :: .cross (k + 1) true :: .cross k true :: a) D) :
    Sim j α D (.cross k true :: .cross (k + 1) true :: .cross k true :: a)
      (.cross (k + 1) true :: .cross k true :: .cross (k + 1) true :: a) := by
  obtain ⟨h1, h2, -, ha⟩ := hV
  rw [Canon.SlicedTangle.length_swapAt] at h2
  have hs : swapAt (swapAt (swapAt D (k + 1)) k) (k + 1) =
      swapAt (swapAt (swapAt D k) (k + 1)) k := by
    refine List.ext_getElem? fun n => ?_
    have h1' : ∀ L : List Bool, L.length = D.length → k + 1 < L.length := fun L h => h.symm ▸ h1
    have h2' : ∀ L : List Bool, L.length = D.length → k + 1 + 1 < L.length :=
      fun L h => h.symm ▸ h2
    rw [getElem?_swapAt _ _ _ (h2' _ (by simp)), getElem?_swapAt _ _ _ (h1' _ (by simp)),
      getElem?_swapAt _ _ _ h2, getElem?_swapAt _ _ _ (h1' _ (by simp)),
      getElem?_swapAt _ _ _ (h2' _ (by simp)), getElem?_swapAt _ _ _ h1]
    congr 1
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨⟨h1, by rwa [Canon.SlicedTangle.length_swapAt], by
      simpa [Canon.SlicedTangle.length_swapAt] using h1, ha⟩,
    ⟨h2, by rwa [Canon.SlicedTangle.length_swapAt], by
      simpa [Canon.SlicedTangle.length_swapAt] using h2, hs.symm ▸ ha⟩,
    fun n _ => ?_, fun L hL hf => ?_⟩
  · have e : ∀ n, Equiv.swap k (k + 1) (Equiv.swap (k + 1) (k + 1 + 1) (Equiv.swap k (k + 1) n)) =
        Equiv.swap (k + 1) (k + 1 + 1) (Equiv.swap k (k + 1) (Equiv.swap (k + 1) (k + 1 + 1) n)) :=
      fun n => by
        have a1 : k + 1 + 1 ≠ k := by omega
        have a2 : k ≠ k + 1 + 1 := by omega
        rcases eq_or_ne n k with rfl | h0
        · simp [Equiv.swap_apply_def, a1, a2]
        rcases eq_or_ne n (k + 1) with rfl | h1'
        · simp [Equiv.swap_apply_def, a1, a2]
        rcases eq_or_ne n (k + 1 + 1) with rfl | h2'
        · simp [Equiv.swap_apply_def, a1, a2]
        simp [Equiv.swap_apply_def, h0, h1', h2']
    simp only [mate, e]
  · obtain ⟨l, x, y, z, r, rfl, rfl⟩ :
        ∃ l x y z r, L = l ++ x :: y :: z :: r ∧ l.length = k := by
      have hk' : k + 1 + 1 < L.length := by simpa [← hL] using h2
      obtain ⟨l, r, e, e'⟩ := exists_split (L := L) (p := k) (a := L[k]'(by omega)) (by simp)
      match r, e with
      | [], e => rw [e] at hk'; simp at hk'; omega
      | [_], e => rw [e] at hk'; simp at hk'; omega
      | y :: z :: r, e => exact ⟨l, _, y, z, r, e, e'⟩
    have hl : ∀ c : TangleEnd C, l.length + 1 = (l ++ [c]).length := fun c => by simp
    have hc : ∀ (c : TangleEnd C) (t : List (TangleEnd C)), l ++ c :: t = (l ++ [c]) ++ t :=
      fun c t => by simp
    have mid : ∀ (w : List Ev) (p q s : TangleEnd C),
        zv j α (.cross (l.length + 1) true :: w) (l ++ p :: q :: s :: r) =
          pullW [⟨l ++ [p], .crossing q s true, r⟩] (zv j α w) (l ++ p :: q :: s :: r) := by
      intro w p q s
      rw [hl p, hc p]
      exact zv_cross_append w true _ r q s
    have pl : ∀ p q s : TangleEnd C, IsPath (l ++ p :: q :: s :: r)
        [(⟨l, .crossing p q true, s :: r⟩ : Sl C)] (l ++ q :: p :: s :: r) := fun _ _ _ =>
      ⟨rfl, rfl⟩
    have pr : ∀ p q s : TangleEnd C, IsPath (l ++ p :: q :: s :: r)
        [(⟨l ++ [p], .crossing q s true, r⟩ : Sl C)] (l ++ p :: s :: q :: r) := fun _ _ _ =>
      ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
    rw [zv_cross_append, pullW_cons_congr (pl x y z) ((mid _ y x z).trans
      (pullW_cons_congr (pr y x z) (zv_cross_append a true l (x :: r) y z))), mid,
      pullW_cons_congr (pr x y z) ((zv_cross_append _ true l (y :: r) x z).trans
        (pullW_cons_congr (pl x z y) (mid a z x y)))]
    have e := pullW_eq_of_evalEq (evalEq_triangle id boxMap x y z) l r
      (L := l ++ x :: y :: z :: r) (t := l ++ z :: y :: x :: r) (t' := l ++ z :: y :: x :: r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (zv j α a)
    simpa [Slice.whisker] using e

/-- A strand with a minimum and then a maximum on its left is straight. -/
theorem sim_zigzagLeft {a : List Ev} {D : List Bool} {k : ℕ} {d : Bool} (hd : D[k]? = some d)
    (ha : Valid a D) : Sim j α D (.cup (k + 1) (!d) :: .cap k :: a) a := by
  obtain ⟨l, r, rfl, rfl⟩ := exists_split hd
  have hins : insert2 (l ++ d :: r) (l.length + 1) (!d) (!!d) = l ++ d :: (!d) :: d :: r := by
    have e : ∀ t : List Bool, l ++ d :: t = (l ++ [d]) ++ t := fun t => by simp
    rw [e, show l.length + 1 = (l ++ [d]).length by simp, insert2_append]
    simp
  refine ⟨⟨by simp, ?_⟩, ha, fun n hn => ?_, fun L hL hf => ?_⟩
  · rw [hins]
    exact ⟨by simp, by simp, by rw [erase2_append]; exact ha⟩
  · exact mate_zigzagLeft (ha.mate.ne (by simp))
  · obtain ⟨l', x, r', rfl, hl'⟩ : ∃ l' x r', L = l' ++ x :: r' ∧ l'.length = l.length := by
      have hk' : l.length < L.length := by
        have := congrArg List.length hL; simp at this; omega
      obtain ⟨l', r', e, e'⟩ := exists_split (L := L) (p := l.length) (a := L[l.length]) (by simp)
      exact ⟨l', _, r', e, e'⟩
    obtain ⟨x, d'⟩ := x
    obtain rfl : d' = d := by
      simp only [List.map_append, List.map_cons] at hL
      exact (List.cons.inj (List.append_inj hL (by simpa using hl')).2).1
    have hm : mate (.cap l.length :: a) (l.length + 1) = l.length := by simp [mate]
    have hjoin : joinColour (.cap l.length :: a) (l' ++ (x, d') :: r') (l.length + 1) = x := by
      rw [joinColour, hm]
      simp [del2, endAt, List.getD_eq_getElem?_getD, ← hl']
    have e1 : zv j α (.cup (l.length + 1) (!d') :: .cap l.length :: a) (l' ++ (x, d') :: r') =
        pullW [⟨l' ++ [(x, d')], .cup (x, !d'), r'⟩] (zv j α (.cap l.length :: a))
          (l' ++ (x, d') :: r') := by
      rw [show l.length + 1 = (l' ++ [(x, d')]).length by simp [hl'],
        show l' ++ (x, d') :: r' = (l' ++ [(x, d')]) ++ r' by simp]
      refine (zv_cup_join _ _ _ _ ?_).trans ?_
      · rw [show (l' ++ [(x, d')]).length = l.length + 1 by simp [hl'], hm]; omega
      · rw [show (l' ++ [(x, d')]).length = l.length + 1 by simp [hl'],
          show (l' ++ [(x, d')]) ++ r' = l' ++ (x, d') :: r' by simp, hjoin]
    have p₁ : IsPath (l' ++ (x, d') :: r') [(⟨l' ++ [(x, d')], .cup (x, !d'), r'⟩ : Sl C)]
        (l' ++ (x, d') :: (x, !d') :: (x, d') :: r') :=
      ⟨by simp [Slice.src, Generator.src],
        by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
    rw [e1, pullW_cons_congr p₁ (hl' ▸ zv_cap_append a l' ((x, d') :: r') (x, d') (x, !d'))]
    have e := pullW_eq_of_evalEq (evalEq_zigzagLeft id boxMap (x, d')) l' r'
      (L := l' ++ (x, d') :: r') (t := l' ++ (x, d') :: r') (t' := l' ++ (x, d') :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip])
      (by simp [IsPath]) (zv j α a)
    simpa [Slice.whisker, TangleEnd.flip] using e

/-- A strand with a minimum and then a maximum on its right is straight. -/
theorem sim_zigzagRight {a : List Ev} {D : List Bool} {k : ℕ} {d : Bool} (hd : D[k]? = some d)
    (ha : Valid a D) : Sim j α D (.cup k d :: .cap (k + 1) :: a) a := by
  obtain ⟨l, r, rfl, rfl⟩ := exists_split hd
  refine ⟨⟨by simp, ?_⟩, ha, fun n hn => ?_, fun L hL hf => ?_⟩
  · rw [insert2_append]
    refine ⟨by simp; omega, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show l.length + 1 + 1 - l.length = 2 by omega, show l.length + 1 - l.length = 1 by omega]
      simp
    rw [show l ++ d :: (!d) :: d :: r = (l ++ [d]) ++ (!d) :: d :: r by simp,
      show l.length + 1 = (l ++ [d]).length by simp, erase2_append]
    simpa using ha
  · exact mate_zigzagRight (ha.mate.ne (by simp))
  · obtain ⟨l', x, r', rfl, hl'⟩ : ∃ l' x r', L = l' ++ x :: r' ∧ l'.length = l.length := by
      have hk' : l.length < L.length := by
        have := congrArg List.length hL; simp at this; omega
      obtain ⟨l', r', e, e'⟩ := exists_split (L := L) (p := l.length) (a := L[l.length]) (by simp)
      exact ⟨l', _, r', e, e'⟩
    obtain ⟨x, d'⟩ := x
    obtain rfl : d' = d := by
      simp only [List.map_append, List.map_cons] at hL
      exact (List.cons.inj (List.append_inj hL (by simpa using hl')).2).1
    have hne := ha.mate.ne (n := l.length) (by simp)
    have hm : mate (.cap (l.length + 1) :: a) l.length =
        ins2 (l.length + 1) (mate a l.length) := by
      rw [← mate_cap_ins2, ins2_of_lt (Nat.lt_succ_self _)]
    have hdel : del2 l.length (ins2 (l.length + 1) (mate a l.length)) = mate a l.length := by
      rw [ins2_succ hne, del2_ins2]
    have hjoin : joinColour (.cap (l.length + 1) :: a) (l' ++ (x, d') :: r') l.length = x := by
      have hlt : mate a l.length < (l' ++ (x, d') :: r').length := by
        have := ha.mate.lt l.length (by simp)
        have := congrArg List.length hL
        simp at *; omega
      have := hf.congr (m' := mate a) (fun n hn => ?_) l.length (by simp; omega)
      · rw [show (l' ++ (x, d') :: r')[l.length]? = some (x, d') by simp [← hl'],
          List.getElem?_eq_getElem hlt] at this
        simp [joinColour, hm, hdel, endAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        simpa using this
      · have hn' : n < (l ++ d' :: r).length := by
          have := congrArg List.length hL; simp at *; omega
        exact mate_zigzagRight (ha.mate.ne (by simp))
    have hc : mate (.cap (l.length + 1) :: a) l'.length ≠ l'.length + 1 := by
      rw [hl', hm]; exact (ins2_ne _ _).1
    have p₁ : IsPath (l' ++ (x, d') :: r') [(⟨l', .cup (x, d'), (x, d') :: r'⟩ : Sl C)]
        (l' ++ (x, d') :: (x, !d') :: (x, d') :: r') := ⟨rfl, rfl⟩
    have e2 : zv j α (.cap (l.length + 1) :: a) (l' ++ (x, d') :: (x, !d') :: (x, d') :: r') =
        pullW [⟨l' ++ [(x, d')], .cap (x, !d'), r'⟩] (zv j α a)
          (l' ++ (x, d') :: (x, !d') :: (x, d') :: r') := by
      rw [show l.length + 1 = (l' ++ [(x, d')]).length by simp [hl'],
        show l' ++ (x, d') :: (x, !d') :: (x, d') :: r' =
          (l' ++ [(x, d')]) ++ (x, !d') :: (x, d') :: r' by simp]
      exact zv_cap_append a _ r' _ _
    have e1 := zv_cup_join (j := j) (α := α) (.cap (l.length + 1) :: a) d' l' ((x, d') :: r') hc
    rw [hl', hjoin] at e1
    rw [e1, pullW_cons_congr p₁ e2]
    have e := pullW_eq_of_evalEq (evalEq_zigzagRight id boxMap (x, d')) l' r'
      (L := l' ++ (x, d') :: r') (t := l' ++ (x, d') :: r') (t' := l' ++ (x, d') :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip])
      (by simp [IsPath]) (zv j α a)
    simpa [Slice.whisker, TangleEnd.flip] using e

end Lyubashenko.Contraction
