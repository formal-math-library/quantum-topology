import Canon.Lyubashenko.Proofs.Contraction.Moves

/-!
# A strand passes a maximum or a minimum, and the framed first move

A strand that passes over or under a maximum, a curl carried from one side of its strand to the
other, and a strand that passes over or under a minimum give similar words.  When the minimum
closes an arc, the legs of the coend and the element put in pass the strand by naturality of the
braiding.

## Main results

* `Lyubashenko.Contraction.sim_slideCap`, `Lyubashenko.Contraction.sim_curl`,
  `Lyubashenko.Contraction.sim_slideCup`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

/-- A place carried by a strand at `k` that passes the two places after it. -/
def passPerm (k n : ℕ) : ℕ := Equiv.swap (k + 1) (k + 2) (Equiv.swap k (k + 1) n)

/-- The inverse of `passPerm`. -/
def passPermInv (k n : ℕ) : ℕ := Equiv.swap k (k + 1) (Equiv.swap (k + 1) (k + 2) n)

theorem passPerm_eq (k : ℕ) :
    passPerm k (k + 1) = k ∧ passPerm k (k + 2) = k + 1 ∧ passPerm k k = k + 2 := by
  simp [passPerm, Equiv.swap_apply_def]

theorem passPerm_ins2 (k n : ℕ) : passPerm k (ins2 (k + 1) n) = ins2 k n := by
  rcases eq_or_ne n k with rfl | h
  · rw [ins2_of_lt (Nat.lt_succ_self n), ins2_of_le le_rfl, (passPerm_eq n).2.2]
  · have e := ins2_ne (k + 1) n
    rw [ins2_succ h] at e ⊢
    rw [passPerm, Equiv.swap_apply_of_ne_of_ne (ins2_ne k n).1 e.1,
      Equiv.swap_apply_of_ne_of_ne e.1 e.2]

theorem passPermInv_ins2 (k n : ℕ) : passPermInv k (ins2 k n) = ins2 (k + 1) n := by
  rw [← passPerm_ins2, passPermInv, passPerm, Equiv.swap_apply_self, Equiv.swap_apply_self]

theorem del2_passPermInv {k n : ℕ} (h : n ≠ k) (h' : n ≠ k + 1) :
    del2 (k + 1) (passPermInv k n) = del2 k n := by
  conv_lhs => rw [← ins2_del2 h h', passPermInv_ins2, del2_ins2]

theorem passPermInv_eq_iff (k n : ℕ) :
    (passPermInv k n = k + 1 ↔ n = k) ∧ (passPermInv k n = k + 2 ↔ n = k + 1) := by
  have e : ∀ x, passPermInv k n = x ↔ n = passPerm k x := fun x => by
    rw [passPermInv, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, passPerm]
  rw [e, e, (passPerm_eq k).1, (passPerm_eq k).2.1]
  exact ⟨.rfl, .rfl⟩

theorem mate_passWord (k : ℕ) (o : Bool) (a : List Ev) (n : ℕ) :
    mate (.cross k o :: .cross (k + 1) o :: a) n = passPermInv k (mate a (passPerm k n)) := rfl

/-- A strand that passes a minimum keeps the pairing of the ends. -/
theorem mate_slideCup {a : List Ev} {E : List Bool} (hm : IsArcPairing (mate a) E) {k n : ℕ}
    (hk : k + 1 < E.length) (hn : ins2 k n < E.length) (o : Bool) (d : Bool) :
    mate (.cup (k + 1) d :: .cross k o :: .cross (k + 1) o :: a) n = mate (.cup k d :: a) n := by
  obtain ⟨e₁, e₂, -⟩ := passPerm_eq k
  have hj : jump (mate (.cross k o :: .cross (k + 1) o :: a)) (k + 1) (ins2 (k + 1) n) =
      passPermInv k (jump (mate a) k (ins2 k n)) := by
    simp only [jump, mate_passWord, passPerm_ins2, e₁, show k + 1 + 1 = k + 2 from rfl, e₂,
      (passPermInv_eq_iff k _).1, (passPermInv_eq_iff k _).2]
    split_ifs <;> rfl
  obtain ⟨j₀, j₁, -⟩ := hm.jump_ne hk hn (ins2_ne _ _).1 (ins2_ne _ _).2
  rw [mate_cup, hj, del2_passPermInv j₀ j₁, mate_cup]

/-- A strand that passes a maximum keeps the pairing of the ends. -/
theorem mate_slideCap (a : List Ev) (k : ℕ) (o : Bool) (n : ℕ) :
    mate (.cross k o :: .cross (k + 1) o :: .cap k :: a) n = mate (.cap (k + 1) :: a) n := by
  obtain ⟨e₁, e₂, -⟩ := passPerm_eq k
  rw [mate_passWord]
  rcases eq_or_ne n (k + 1) with rfl | h₁
  · rw [e₁, mate_cap_left, mate_cap_left, (passPermInv_eq_iff k _).2]
  rcases eq_or_ne n (k + 1 + 1) with rfl | h₂
  · rw [e₂, mate_cap_right, mate_cap_right, (passPermInv_eq_iff k _).1]
  obtain ⟨x, rfl⟩ : ∃ x, ins2 (k + 1) x = n := ⟨_, ins2_del2 h₁ h₂⟩
  rw [passPerm_ins2, mate_cap_ins2, mate_cap_ins2, passPermInv_ins2]

/-- A crossing beside two new ends. -/
theorem swap_ins2_succ {k n : ℕ} (h : n ≠ k) :
    Equiv.swap k (k + 1) (ins2 (k + 1) n) = ins2 (k + 1) n := by
  rw [ins2_succ h]
  exact Equiv.swap_apply_of_ne_of_ne (ins2_ne _ _).1 (ins2_ne _ _).2

/-- A crossing beside two new ends. -/
theorem swap_succ_ins2 {k n : ℕ} (h : n ≠ k) :
    Equiv.swap (k + 1) (k + 1 + 1) (ins2 k n) = ins2 k n := by
  rw [← ins2_succ h]
  exact Equiv.swap_apply_of_ne_of_ne (ins2_ne _ _).1 (ins2_ne _ _).2

/-- The minimum of a curl to the right of its strand continues the strand. -/
theorem mate_curlRight_inner {a : List Ev} {k : ℕ} {o : Bool} (hk : mate a k ≠ k) :
    mate (.cross k o :: .cap (k + 1) :: a) (k + 1) ≠ k + 1 + 1 ∧
      del2 (k + 1) (mate (.cross k o :: .cap (k + 1) :: a) (k + 1)) = mate a k := by
  have e : mate (.cross k o :: .cap (k + 1) :: a) (k + 1) = ins2 (k + 1) (mate a k) := by
    have e' := mate_cap_ins2 a (k + 1) k
    rw [ins2_of_lt (Nat.lt_succ_self k)] at e'
    rw [mate.eq_def (.cross k o :: _)]
    simp only [Equiv.swap_apply_right, e', swap_ins2_succ hk]
  rw [e]
  exact ⟨(ins2_ne _ _).2, del2_ins2 _ _⟩

/-- The minimum of a curl to the left of its strand continues the strand. -/
theorem mate_curlLeft_inner {a : List Ev} {k : ℕ} {o : Bool} (_hk : mate a k ≠ k) :
    mate (.cross (k + 1) o :: .cap k :: a) k ≠ k + 1 ∧
      del2 k (mate (.cross (k + 1) o :: .cap k :: a) k) = k := by
  have a1 : k ≠ k + 1 + 1 := by omega
  simp [mate, del2, Equiv.swap_apply_def, a1]
  omega

/-- A curl to the right of its strand keeps the pairing of the ends. -/
theorem mate_curlRight {a : List Ev} {k : ℕ} {o d : Bool} (hk : mate a k ≠ k) (n : ℕ) :
    mate (.cup (k + 1) d :: .cross k o :: .cap (k + 1) :: a) n = mate a n := by
  have e : ins2 (k + 1) k = k := ins2_of_lt (Nat.lt_succ_self k)
  have h₃ : mate (.cross k o :: .cap (k + 1) :: a) (k + 1 + 1) = k := by
    simp [mate, Equiv.swap_apply_def, show k + 1 + 1 ≠ k by omega]
  rw [mate_cup, jump, h₃]
  rcases eq_or_ne n k with rfl | h
  · have e' : mate (.cross n o :: .cap (n + 1) :: a) n = n + 1 + 1 := by
      simp [mate, Equiv.swap_apply_def, show n + 1 + 1 ≠ n by omega]
    rw [e, e', if_neg (Nat.succ_ne_self _), if_pos rfl, (mate_curlRight_inner hk).2]
  have e' : mate (.cross k o :: .cap (k + 1) :: a) (ins2 (k + 1) n) =
      Equiv.swap k (k + 1) (ins2 (k + 1) (mate a n)) := by
    rw [← mate_cap_ins2, mate.eq_def (.cross k o :: _)]
    simp only [swap_ins2_succ h]
  rw [e']
  rcases eq_or_ne (mate a n) k with h' | h'
  · rw [h', e, Equiv.swap_apply_left, if_pos rfl, del2_of_lt (Nat.lt_succ_self k)]
  · rw [swap_ins2_succ h', if_neg (ins2_ne _ _).1, if_neg (ins2_ne _ _).2, del2_ins2]

/-- A curl to the left of its strand keeps the pairing of the ends. -/
theorem mate_curlLeft {a : List Ev} {k : ℕ} {o d : Bool} (hk : mate a k ≠ k) (n : ℕ) :
    mate (.cup k d :: .cross (k + 1) o :: .cap k :: a) n = mate a n := by
  have e : ins2 k k = k + 1 + 1 := ins2_of_le le_rfl
  have h₃ : mate (.cross (k + 1) o :: .cap k :: a) k = k + 1 + 1 := by
    simp [mate, Equiv.swap_apply_def, show k ≠ k + 1 + 1 by omega]
  rw [mate_cup, jump, h₃]
  rcases eq_or_ne n k with rfl | h
  · have e₁ : mate (.cross (n + 1) o :: .cap n :: a) (n + 1 + 1) = n := by
      simp [mate, Equiv.swap_apply_def, show n ≠ n + 1 + 1 by omega]
    have e₂ : mate (.cross (n + 1) o :: .cap n :: a) (n + 1) = ins2 n (mate a n) := by
      have e' := mate_cap_ins2 a n n
      rw [e] at e'
      rw [mate.eq_def (.cross (n + 1) o :: _)]
      simp only [Equiv.swap_apply_left, e', swap_succ_ins2 hk]
    rw [e, e₁, if_pos rfl, e₂, del2_ins2]
  have e' : mate (.cross (k + 1) o :: .cap k :: a) (ins2 k n) =
      Equiv.swap (k + 1) (k + 1 + 1) (ins2 k (mate a n)) := by
    rw [← mate_cap_ins2, mate.eq_def (.cross (k + 1) o :: _)]
    simp only [swap_succ_ins2 h]
  rw [e']
  rcases eq_or_ne (mate a n) k with h' | h'
  · rw [h', e, Equiv.swap_apply_right, if_neg (Nat.succ_ne_self k), if_pos rfl,
      del2_add_two le_rfl]
  · rw [swap_succ_ins2 h', if_neg (ins2_ne _ _).1, if_neg (ins2_ne _ _).2, del2_ins2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A crossing one place to the right of `l`. -/
theorem zv_cross_succ (w : List Ev) (o : Bool) (l r : List (TangleEnd C)) (c a b : TangleEnd C) :
    zv j α (.cross (l.length + 1) o :: w) (l ++ c :: a :: b :: r) =
      pullW [⟨l ++ [c], .crossing a b o, r⟩] (zv j α w) (l ++ c :: a :: b :: r) := by
  rw [show l.length + 1 = (l ++ [c]).length by simp,
    show l ++ c :: a :: b :: r = (l ++ [c]) ++ a :: b :: r by simp]
  exact zv_cross_append w o _ r a b

/-- A maximum one place to the right of `l`. -/
theorem zv_cap_succ (w : List Ev) (l r : List (TangleEnd C)) (c a b : TangleEnd C) :
    zv j α (.cap (l.length + 1) :: w) (l ++ c :: a :: b :: r) =
      pullW [⟨l ++ [c], .cap a, r⟩] (zv j α w) (l ++ c :: a :: b :: r) := by
  rw [show l.length + 1 = (l ++ [c]).length by simp,
    show l ++ c :: a :: b :: r = (l ++ [c]) ++ a :: b :: r by simp]
  exact zv_cap_append w _ r a b

/-- A minimum one place to the right of `l` that continues an arc. -/
theorem zv_cup_join_succ (w : List Ev) (d : Bool) (l r : List (TangleEnd C)) (c : TangleEnd C)
    (h : mate w (l.length + 1) ≠ l.length + 1 + 1) :
    zv j α (.cup (l.length + 1) d :: w) (l ++ c :: r) =
      pullW [⟨l ++ [c], .cup (joinColour w (l ++ c :: r) (l.length + 1), d), r⟩] (zv j α w)
        (l ++ c :: r) := by
  rw [show l.length + 1 = (l ++ [c]).length by simp,
    show l ++ c :: r = (l ++ [c]) ++ r by simp]
  exact zv_cup_join w d _ r (by simpa using h)

/-- A strand passes over or under a maximum. -/
theorem sim_slideCap {a : List Ev} {D : List Bool} {k : ℕ} (o : Bool)
    (hV : Valid (.cap (k + 1) :: a) D) :
    Sim j α D (.cross k o :: .cross (k + 1) o :: .cap k :: a) (.cap (k + 1) :: a) := by
  obtain ⟨h1, hd, ha⟩ := hV
  obtain ⟨l, x, b, r, rfl, rfl⟩ :
      ∃ l x b r, D = l ++ x :: b :: (!b) :: r ∧ l.length = k := by
    obtain ⟨l, r, e, e'⟩ := exists_split (L := D) (p := k) (a := D[k]'(by omega)) (by simp)
    match r, e with
    | [], e => rw [e] at h1; simp at h1; omega
    | [_], e => rw [e] at h1; simp at h1; omega
    | b :: c :: r, e =>
      subst e'
      refine ⟨l, D[l.length]'(by omega), b, r, ?_, rfl⟩
      rw [e] at hd
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show l.length + 1 + 1 - l.length = 2 by omega,
        show l.length + 1 - l.length = 1 by omega] at hd
      simp at hd
      rw [← hd]
      exact e
  have hs : swapAt (swapAt (l ++ x :: b :: (!b) :: r) l.length) (l.length + 1) =
      l ++ b :: (!b) :: x :: r := by
    rw [swapAt_append, show l ++ b :: x :: (!b) :: r = (l ++ [b]) ++ x :: (!b) :: r by simp,
      show l.length + 1 = (l ++ [b]).length by simp, swapAt_append]
    simp
  have he : erase2 (l ++ x :: b :: (!b) :: r) (l.length + 1) = l ++ x :: r := by
    rw [show l ++ x :: b :: (!b) :: r = (l ++ [x]) ++ b :: (!b) :: r by simp,
      show l.length + 1 = (l ++ [x]).length by simp, erase2_append]
    simp
  refine ⟨⟨by simp, by simp [Canon.SlicedTangle.length_swapAt]; omega, ?_⟩, ⟨h1, hd, ha⟩,
    fun n _ => mate_slideCap a _ o n, fun L hL hf => ?_⟩
  · rw [hs]
    exact ⟨by simp, by simp, by rw [erase2_append, ← he]; exact ha⟩
  obtain ⟨l', x', c, c', r', rfl, hl'⟩ :
      ∃ l' x' c c' r', L = l' ++ x' :: c :: c' :: r' ∧ l'.length = l.length := by
    have hk : l.length + 1 + 1 < L.length := by
      have := congrArg List.length hL; simp at this; omega
    obtain ⟨l', r', e, e'⟩ := exists_split (L := L) (p := l.length) (a := L[l.length]) (by simp)
    match r', e with
    | [], e => rw [e] at hk; simp at hk; omega
    | [_], e => rw [e] at hk; simp at hk; omega
    | c :: c' :: r', e => exact ⟨l', _, c, c', r', e, e'⟩
  obtain rfl : c' = c.flip := by
    simp only [List.map_append, List.map_cons] at hL
    have h2 := (List.cons.inj (List.cons.inj (List.append_inj hL (by simpa using hl')).2).2)
    have h3 := (List.cons.inj h2.2).1
    have e := hf (l.length + 1) (by simp; omega)
    have hm : mate (.cross l.length o :: .cross (l.length + 1) o :: .cap l.length :: a)
        (l.length + 1) = l.length + 1 + 1 := by
      rw [mate_slideCap]; simp [mate]
    rw [hm, ← hl', List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show l'.length + 1 + 1 - l'.length = 2 by omega,
      show l'.length + 1 - l'.length = 1 by omega] at e
    simp at e
    exact Prod.ext e (by rw [h3, h2.1.symm.trans rfl]; rfl)
  rw [← hl']
  have p₁ : IsPath (l' ++ x' :: c :: c.flip :: r')
      [(⟨l', .crossing x' c o, c.flip :: r'⟩ : Sl C)] (l' ++ c :: x' :: c.flip :: r') := ⟨rfl, rfl⟩
  have p₂ : IsPath (l' ++ c :: x' :: c.flip :: r')
      [(⟨l' ++ [c], .crossing x' c.flip o, r'⟩ : Sl C)] (l' ++ c :: c.flip :: x' :: r') :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  rw [zv_cross_append, pullW_cons_congr p₁ ((zv_cross_succ _ o l' r' c x' c.flip).trans
    (pullW_cons_congr p₂ (zv_cap_append a l' (x' :: r') c c.flip))), zv_cap_succ]
  have e := pullW_eq_of_evalEq (evalEq_slideCap id boxMap x' c o) l' r'
    (L := l' ++ x' :: c :: c.flip :: r') (t := l' ++ x' :: r') (t' := l' ++ x' :: r')
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (zv j α a)
  simpa [Slice.whisker] using e

/-- A curl may be carried from one side of its strand to the other. -/
theorem sim_curl {a : List Ev} {D : List Bool} {k : ℕ} {d : Bool} (o : Bool)
    (hd : D[k]? = some d) (ha : Valid a D) :
    Sim j α D (.cup (k + 1) d :: .cross k o :: .cap (k + 1) :: a)
      (.cup k (!d) :: .cross (k + 1) o :: .cap k :: a) := by
  obtain ⟨l, r, rfl, rfl⟩ := exists_split hd
  have hk : mate a l.length ≠ l.length := ha.mate.ne (by simp)
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩, fun n hn => ?_, fun L hL hf => ?_⟩
  · rw [show l ++ d :: r = (l ++ [d]) ++ r by simp,
      show l.length + 1 = (l ++ [d]).length by simp, insert2_append,
      show (l ++ [d]) ++ d :: (!d) :: r = l ++ d :: d :: (!d) :: r by simp]
    refine ⟨by simp, ?_⟩
    rw [swapAt_append, show l ++ d :: d :: (!d) :: r = (l ++ [d]) ++ d :: (!d) :: r by simp]
    exact ⟨by simp; omega, by simp [Nat.add_assoc], by rw [erase2_append]; simpa using ha⟩
  · rw [insert2_append, Bool.not_not,
      show l ++ (!d) :: d :: d :: r = (l ++ [!d]) ++ d :: d :: r by simp,
      show l.length + 1 = (l ++ [!d]).length by simp]
    refine ⟨by simp; omega, ?_⟩
    rw [swapAt_append, show (l ++ [!d]) ++ d :: d :: r = l ++ (!d) :: d :: d :: r by simp]
    exact ⟨by simp, by simp, by rw [erase2_append]; exact ha⟩
  · exact (mate_curlRight hk n).trans (mate_curlLeft hk n).symm
  obtain ⟨l', x, r', rfl, hl'⟩ : ∃ l' x r', L = l' ++ x :: r' ∧ l'.length = l.length := by
    have hk' : l.length < L.length := by
      have := congrArg List.length hL; simp at this; omega
    obtain ⟨l', r', e, e'⟩ := exists_split (L := L) (p := l.length) (a := L[l.length]) (by simp)
    exact ⟨l', _, r', e, e'⟩
  obtain ⟨x, d'⟩ := x
  obtain rfl : d' = d := by
    simp only [List.map_append, List.map_cons] at hL
    exact (List.cons.inj (List.append_inj hL (by simpa using hl')).2).1
  have hx : (endAt (l' ++ (x, d') :: r') l.length).1 = x ∧
      (endAt (l' ++ (x, d') :: r') (mate a l.length)).1 = x := by
    have e : (endAt (l' ++ (x, d') :: r') l.length).1 = x := by
      simp [endAt, List.getD_eq_getElem?_getD, ← hl']
    refine ⟨e, ?_⟩
    have h := hf l.length (by simp; omega)
    rw [mate_curlRight hk, ← hl', List.getElem?_append_right (le_refl l'.length), Nat.sub_self]
      at h
    have hlt : mate a l.length < (l' ++ (x, d') :: r').length := by
      have := ha.mate.lt l.length (by simp)
      have := congrArg List.length hL
      simp at *; omega
    rw [hl', List.getElem?_eq_getElem hlt] at h
    simp at h
    simp [endAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, h]
  have c1 := mate_curlRight_inner (a := a) (k := l.length) (o := o) hk
  have c2 := mate_curlLeft_inner (a := a) (k := l.length) (o := o) hk
  have hj1 : joinColour (.cross l.length o :: .cap (l.length + 1) :: a) (l' ++ (x, d') :: r')
      (l.length + 1) = x := by rw [joinColour, c1.2]; exact hx.2
  have hj2 : joinColour (.cross (l.length + 1) o :: .cap l.length :: a) (l' ++ (x, d') :: r')
      l.length = x := by rw [joinColour, c2.2]; exact hx.1
  rw [← hl'] at c1 c2 hj1 hj2 ⊢
  rw [zv_cup_join_succ _ d' l' r' (x, d') c1.1, hj1]
  have e2 := zv_cup_join (j := j) (α := α) (.cross (l'.length + 1) o :: .cap l'.length :: a) (!d')
    l' ((x, d') :: r') c2.1
  rw [hj2] at e2
  rw [e2]
  have p₁ : IsPath (l' ++ (x, d') :: r') [(⟨l' ++ [(x, d')], .cup (x, d'), r'⟩ : Sl C)]
      (l' ++ (x, d') :: (x, d') :: (x, !d') :: r') :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
  have p₂ : IsPath (l' ++ (x, d') :: (x, d') :: (x, !d') :: r')
      [(⟨l', .crossing (x, d') (x, d') o, (x, !d') :: r'⟩ : Sl C)]
      (l' ++ (x, d') :: (x, d') :: (x, !d') :: r') := ⟨rfl, rfl⟩
  have q₁ : IsPath (l' ++ (x, d') :: r') [(⟨l', .cup (x, !d'), (x, d') :: r'⟩ : Sl C)]
      (l' ++ (x, !d') :: (x, d') :: (x, d') :: r') :=
    ⟨rfl, by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
  have q₂ : IsPath (l' ++ (x, !d') :: (x, d') :: (x, d') :: r')
      [(⟨l' ++ [(x, !d')], .crossing (x, d') (x, d') o, r'⟩ : Sl C)]
      (l' ++ (x, !d') :: (x, d') :: (x, d') :: r') :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  rw [pullW_cons_congr p₁ ((zv_cross_append _ o l' _ (x, d') (x, d')).trans
      (pullW_cons_congr p₂ (zv_cap_succ a l' r' (x, d') (x, d') (x, !d')))),
    pullW_cons_congr q₁ ((zv_cross_succ _ o l' r' (x, !d') (x, d') (x, d')).trans
      (pullW_cons_congr q₂ (zv_cap_append a l' _ (x, !d') (x, d'))))]
  have e := pullW_eq_of_evalEq (evalEq_curl id boxMap (x, d') o) l' r'
    (L := l' ++ (x, d') :: r') (t := l' ++ (x, d') :: r') (t' := l' ++ (x, d') :: r')
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
      TangleEnd.flip])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
      TangleEnd.flip]) (zv j α a)
  simpa [Slice.whisker, TangleEnd.flip] using e

/-- A strand passes over or under a minimum. -/
theorem sim_slideCup (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {k : ℕ} {d : Bool}
    (o : Bool) (hk : k < D.length) (hV : Valid (.cup k d :: a) D) :
    Sim j α D (.cup (k + 1) d :: .cross k o :: .cross (k + 1) o :: a) (.cup k d :: a) := by
  obtain ⟨hkD, ha⟩ := hV
  obtain ⟨l, x, r, rfl, rfl⟩ : ∃ l x r, D = l ++ x :: r ∧ l.length = k := by
    obtain ⟨l, r, e, e'⟩ := exists_split (L := D) (p := k) (a := D[k]) (by simp)
    exact ⟨l, _, r, e, e'⟩
  rw [insert2_append] at ha
  have hVL : Valid (.cup (l.length + 1) d :: .cross l.length o :: .cross (l.length + 1) o :: a)
      (l ++ x :: r) := by
    refine ⟨by simp, ?_⟩
    rw [show l ++ x :: r = (l ++ [x]) ++ r by simp,
      show l.length + 1 = (l ++ [x]).length by simp, insert2_append,
      show (l ++ [x]) ++ d :: (!d) :: r = l ++ x :: d :: (!d) :: r by simp]
    refine ⟨by simp, ?_⟩
    rw [swapAt_append, show l ++ d :: x :: (!d) :: r = (l ++ [d]) ++ x :: (!d) :: r by simp,
      show (l ++ [x]).length = (l ++ [d]).length by simp]
    refine ⟨by simp; omega, ?_⟩
    rw [swapAt_append]
    simpa using ha
  refine ⟨hVL, ⟨hkD, by rw [insert2_append]; exact ha⟩, fun n hn => ?_, fun L hL hf => ?_⟩
  · refine mate_slideCup ha.mate (by simp) ?_ o d
    simp at hn ⊢
    unfold ins2; split_ifs <;> omega
  obtain ⟨l', c, r', rfl, hl'⟩ : ∃ l' c r', L = l' ++ c :: r' ∧ l'.length = l.length := by
    have hk' : l.length < L.length := by
      have := congrArg List.length hL; simp at this; omega
    obtain ⟨l', r', e, e'⟩ := exists_split (L := L) (p := l.length) (a := L[l.length]) (by simp)
    exact ⟨l', _, r', e, e'⟩
  have hsnd : (l' ++ c :: r').map Prod.snd = l'.map Prod.snd ++ c.2 :: r'.map Prod.snd := by simp
  have ha' : Valid a (l'.map Prod.snd ++ d :: (!d) :: (c :: r').map Prod.snd) := by
    rw [hsnd] at hL
    obtain ⟨e1, e2⟩ := List.append_inj hL (by simpa using hl')
    rwa [e1, List.map_cons, e2]
  have hmL : mate (.cross l.length o :: .cross (l.length + 1) o :: a) (l.length + 1) =
      passPermInv l.length (mate a l.length) := by
    rw [mate_passWord, (passPerm_eq l.length).1]
  rw [← hl'] at hmL ⊢
  have hiff := passPermInv_eq_iff l'.length (mate a l'.length)
  -- a slice of a crossing followed by the rest
  have hcr : ∀ p q : TangleEnd C,
      zv j α (.cross l'.length o :: .cross (l'.length + 1) o :: a) (l' ++ c :: p :: q :: r') =
        pullW [⟨l', .crossing c p o, q :: r'⟩, ⟨l' ++ [p], .crossing c q o, r'⟩] (zv j α a)
          (l' ++ c :: p :: q :: r') := by
    intro p q
    have p₁ : IsPath (l' ++ c :: p :: q :: r') [(⟨l', .crossing c p o, q :: r'⟩ : Sl C)]
        (l' ++ p :: c :: q :: r') := ⟨rfl, rfl⟩
    rw [zv_cross_append, pullW_cons_congr p₁ (zv_cross_succ a o l' r' p c q)]
  by_cases hc : mate a l'.length = l'.length + 1
  · -- the minimum closes an arc
    obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (l := l') (r := c :: r') ha' hc
    have hlift : IsLift j (l' ++ [c]) r' d
        (zv j α (.cross l'.length o :: .cross (l'.length + 1) o :: a))
        (pullW [⟨l', .crossing c (F, true) o, r'⟩] H) := by
      intro X
      have hp : l' ++ [c] ++ (pairLine d X X ++ r') = l' ++ c :: (X, d) :: (X, !d) :: r' := by
        simp [pairLine_self]
      refine eq_of_line_eq hp ?_
      rw [hcr, pullW_run]
      have e := pullW_eq_of_evalEq (evalEq_slide id boxMap (legBox j d X) c o) l' r'
        (L := l' ++ c :: (pairLine d X X ++ r')) (t := l' ++ (F, true) :: c :: r')
        (t' := l' ++ (F, true) :: c :: r')
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          passRight])
        (by cases d <;> simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt, passRight]) H
      have e' : pullW [legS j (l' ++ [c]) r' d X, ⟨l', .crossing c (F, true) o, r'⟩] H
          (l' ++ c :: (pairLine d X X ++ r')) =
          pullW ([⟨l', .crossing c (X, d) o, (X, !d) :: r'⟩,
            ⟨l' ++ [(X, d)], .crossing c (X, !d) o, r'⟩] ++ [legS j l' (c :: r') d X]) H
          (l' ++ c :: (pairLine d X X ++ r')) := by
        cases d <;> simpa [Slice.whisker, passRight, legS] using e
      rw [show l' ++ c :: (pairLine d X X ++ r') = l' ++ c :: (X, d) :: (X, !d) :: r' by
        simp [pairLine_self]] at e'
      refine Eq.trans (by simp only [List.cons_append, List.nil_append]) (e'.trans ?_)
      rw [pullW_append]
      refine pullW_congr (t := l' ++ (X, d) :: (X, !d) :: c :: r') ?_ ?_
      · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      · exact eq_of_line_eq (by simp [pairLine_self]) (hH X)
    have hL' : zv j α
        (.cup (l'.length + 1) d :: .cross l'.length o :: .cross (l'.length + 1) o :: a)
        (l' ++ c :: r') = pullW [pointS (l' ++ [c]) r' α]
          (pullW [⟨l', .crossing c (F, true) o, r'⟩] H) (l' ++ c :: r') := by
      rw [show l' ++ c :: r' = (l' ++ [c]) ++ r' by simp,
        show l'.length + 1 = (l' ++ [c]).length by simp]
      refine zv_cup_close hj _ d _ r' ?_ ?_
      · rw [show (l' ++ [c]).length = l'.length + 1 by simp, hmL]
        exact (hiff.2).2 hc
      · rw [show (l' ++ [c]).length = l'.length + 1 by simp]
        exact hlift
    rw [hL', zv_cup_close hj a d l' (c :: r') hc hH, pullW_run]
    have e := pullW_eq_of_evalEq (evalEq_slide id boxMap
      (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv) c o) l' r'
      (L := l' ++ c :: r') (t := l' ++ (F, true) :: c :: r') (t' := l' ++ (F, true) :: c :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        passRight])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        passRight]) H
    simpa [Slice.whisker, passRight, pointS] using e
  · -- the minimum continues an arc
    have hne : mate a l'.length ≠ l'.length := by
      have := ha.mate.ne (n := l'.length) (by simp; omega)
      exact this
    have h1 : mate (.cross l'.length o :: .cross (l'.length + 1) o :: a) (l'.length + 1) ≠
        l'.length + 1 + 1 := by
      rw [hmL]; exact fun e => hc (hiff.2.1 e)
    have hcol : joinColour (.cross l'.length o :: .cross (l'.length + 1) o :: a)
        (l' ++ c :: r') (l'.length + 1) = joinColour a (l' ++ c :: r') l'.length := by
      rw [joinColour, joinColour, hmL, del2_passPermInv hne hc]
    rw [zv_cup_join_succ _ d l' r' c h1, hcol, zv_cup_join a d l' (c :: r') hc]
    generalize joinColour a (l' ++ c :: r') l'.length = X
    have p₁ : IsPath (l' ++ c :: r') [(⟨l' ++ [c], .cup (X, d), r'⟩ : Sl C)]
        (l' ++ c :: (X, d) :: (X, !d) :: r') :=
      ⟨by simp [Slice.src, Generator.src],
        by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
    rw [pullW_cons_congr p₁ (hcr (X, d) (X, !d))]
    have e := pullW_eq_of_evalEq (evalEq_slideCup id boxMap c (X, d) o) l' r'
      (L := l' ++ c :: r') (t := l' ++ (X, d) :: (X, !d) :: c :: r')
      (t' := l' ++ (X, d) :: (X, !d) :: c :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip]) (zv j α a)
    simpa [Slice.whisker, TangleEnd.flip] using e

end Lyubashenko.Contraction
