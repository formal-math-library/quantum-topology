import Canon.Lemmas.WKnot.WordWeight
import Canon.WKnot.Expansion

/-!
# The weight of a wheel

The alternating sum of the weights of the `2 ^ n` words of the wheel with `n ≥ 2` spokes is
the variable `X (n - 1)`.
-/

namespace WKnot

open Finset

/-! ### Positions in a word of a wheel -/

private theorem lawfulBEq_sum {α β : Type*} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] :
    LawfulBEq (α ⊕ β) where
  rfl := by rintro (a | b) <;> simp [BEq.beq, Sum.instBEq.beq]
  eq_of_beq := by rintro (a | b) (c | d) h <;> simp_all [BEq.beq, Sum.instBEq.beq]

attribute [local instance] lawfulBEq_sum

/-- The position of an element in a concatenation of blocks of length two. -/
theorem idxOf_flatMap_pair {α β : Type*} [DecidableEq α] [BEq β] [LawfulBEq β] (g : α → List β)
    (hg : ∀ i, (g i).length = 2) {x : β} {i : α} :
    ∀ {l : List α}, i ∈ l → x ∈ g i → (∀ j ∈ l, x ∈ g j → j = i) →
      (l.flatMap g).idxOf x = 2 * l.idxOf i + (g i).idxOf x
  | [], hi, _, _ => by simp at hi
  | j :: l, hi, hx, h => by
    rw [List.flatMap_cons]
    by_cases hji : j = i
    · subst hji
      rw [List.idxOf_append_of_mem hx, List.idxOf_cons_self, Nat.mul_zero, Nat.zero_add]
    · have hxj : x ∉ g j := fun hxj => hji (h j List.mem_cons_self hxj)
      have hil : i ∈ l := (List.mem_cons.1 hi).resolve_left (Ne.symm hji)
      rw [List.idxOf_append_of_notMem hxj, hg,
        idxOf_flatMap_pair g hg hil hx fun k hk => h k (List.mem_cons_of_mem _ hk),
        List.idxOf_cons_ne _ hji]
      omega

/-- The position of the head of the arrow `b` in a word of a wheel. -/
theorem idxOf_inr_wheelWord {n : ℕ} (s : Finset (Fin n)) (b : Fin n) :
    (wheelWord n s).idxOf (Sum.inr b) = 2 * (b : ℕ) + if b ∈ s then 1 else 0 := by
  unfold wheelWord
  rw [idxOf_flatMap_pair _ (fun i => by split_ifs <;> rfl) (List.mem_finRange b)
    (by split_ifs <;> simp) (fun j _ hj => by split_ifs at hj <;> simp at hj <;> exact hj.symm),
    List.idxOf_finRange]
  split_ifs <;> simp

/-- The position of the tail of the arrow `finRotate n c` in a word of a wheel. -/
theorem idxOf_inl_wheelWord {n : ℕ} (s : Finset (Fin n)) (c : Fin n) :
    (wheelWord n s).idxOf (Sum.inl (finRotate n c)) =
      2 * (c : ℕ) + if c ∈ s then 0 else 1 := by
  unfold wheelWord
  rw [idxOf_flatMap_pair _ (fun i => by split_ifs <;> rfl) (List.mem_finRange c)
    (by split_ifs <;> simp)
    (fun j _ hj => by split_ifs at hj <;> simp at hj <;> exact hj.symm),
    List.idxOf_finRange]
  split_ifs <;> simp

theorem val_finRotate {n : ℕ} (c : Fin n) :
    (finRotate n c : ℕ) = if (c : ℕ) + 1 = n then 0 else (c : ℕ) + 1 := by
  cases n with
  | zero => exact c.elim0
  | succ n =>
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]

/-- The matrix of a word of the wheel with `n` spokes: below the diagonal only the entries
`(a + 1, a)` can be different from `0`, and such an entry is `-1` if the tail comes first at
the vertex `a` and `0` otherwise. -/
theorem spanEntry_wheelWord_of_ne_zero {n : ℕ} (s : Finset (Fin n)) {a b : Fin n}
    (ha : (a : ℕ) ≠ 0) (hab : a ≠ b) :
    spanEntry (wheelWord n s) a b = if (b : ℕ) + 1 = a ∧ b ∈ s then -1 else 0 := by
  obtain ⟨c, rfl⟩ := (finRotate n).surjective a
  have hc := val_finRotate c
  have hb : (b : ℕ) ≠ (finRotate n c : ℕ) := fun h => hab (Fin.ext h.symm)
  rw [spanEntry, if_neg hab, idxOf_inl_wheelWord, idxOf_inr_wheelWord, idxOf_inr_wheelWord]
  by_cases hbc : b = c
  · subst hbc
    by_cases hbs : b ∈ s <;> by_cases has : finRotate n b ∈ s <;>
      simp only [hbs, has, and_true, and_false, if_true, if_false] <;>
      split_ifs at hc ⊢ <;> omega
  · have hbc' : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
    by_cases hbs : b ∈ s <;> by_cases hcs : c ∈ s <;> by_cases has : finRotate n c ∈ s <;>
      simp only [hbs, hcs, has, and_true, and_false, if_true, if_false] <;>
      split_ifs at hc ⊢ <;> omega

/-- The row of the arrow `0` in the matrix of a word of the wheel with `n` spokes: the
entries are `1`, except the last one, which is `0` if the tail comes first at the last
vertex. -/
theorem spanEntry_wheelWord_zero {n : ℕ} (s : Finset (Fin n)) {a b : Fin n}
    (ha : (a : ℕ) = 0) (hab : a ≠ b) :
    spanEntry (wheelWord n s) a b = if (b : ℕ) + 1 = n ∧ b ∈ s then 0 else 1 := by
  obtain ⟨c, rfl⟩ := (finRotate n).surjective a
  have hc := val_finRotate c
  have hb : (b : ℕ) ≠ (finRotate n c : ℕ) := fun h => hab (Fin.ext h.symm)
  have hbn := b.isLt
  rw [spanEntry, if_neg hab, idxOf_inl_wheelWord, idxOf_inr_wheelWord, idxOf_inr_wheelWord]
  by_cases hbc : b = c
  · subst hbc
    by_cases hbs : b ∈ s <;> by_cases has : finRotate n b ∈ s <;>
      simp only [hbs, has, and_true, and_false, if_true, if_false] <;>
      split_ifs at hc ⊢ <;> omega
  · have hbc' : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
    by_cases hbs : b ∈ s <;> by_cases hcs : c ∈ s <;> by_cases has : finRotate n c ∈ s <;>
      simp only [hbs, hcs, has, and_true, and_false, if_true, if_false] <;>
      split_ifs at hc ⊢ <;> omega

/-! ### Sums over paths and cycles for an array with a single chain below the first row -/

section Chain

variable {A : Type*} [CommRing A] {n : ℕ} {B : Fin (n + 1) → Fin (n + 1) → A}
  {c : Fin (n + 1) → A}

/-- If, outside the row of `0` and the diagonal, the only entries of `B` that can be
different from `0` are the entries `c j` at the places `(j + 1, j)`, then the only path from
`w` to `0` runs down through all the points between them. -/
theorem pathSum_zero_of_chain
    (hB : ∀ i j, i ≠ 0 → i ≠ j → B i j = if (j : ℕ) + 1 = i then c j else 0) :
    ∀ (m : ℕ) (V : Finset (Fin (n + 1))) (w : Fin (n + 1)), V.card = m → 0 ∉ V → w ∉ V →
      w ≠ 0 → pathSum B V w 0 = if V = Ioo 0 w then ∏ j ∈ Iio w, c j else 0 := by
  intro m
  induction m with
  | zero =>
    intro V w hV _ _ hw
    obtain rfl := card_eq_zero.1 hV
    have hw' : (w : ℕ) ≠ 0 := fun h => hw (Fin.ext h)
    have hwn := w.isLt
    rw [pathSum_empty, hB w 0 hw hw, Fin.val_zero]
    by_cases h1 : 0 + 1 = (w : ℕ)
    · have e1 : Ioo 0 w = ∅ := by
        ext j; simp only [mem_Ioo, Fin.lt_def, Fin.val_zero, notMem_empty, iff_false]; omega
      have e2 : Iio w = {0} := by
        ext j; simp only [mem_Iio, Fin.lt_def, mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
      rw [if_pos h1, e1, if_pos rfl, e2, prod_singleton]
    · have e1 : (∅ : Finset (Fin (n + 1))) ≠ Ioo 0 w := by
        intro h
        have : (⟨1, by omega⟩ : Fin (n + 1)) ∈ Ioo 0 w := by
          simp only [mem_Ioo, Fin.lt_def, Fin.val_zero]; omega
        rw [← h] at this
        exact notMem_empty _ this
      rw [if_neg h1, if_neg e1]
  | succ m ih =>
    intro V w hV h0 hwV hw
    have hw' : (w : ℕ) ≠ 0 := fun h => hw (Fin.ext h)
    have hwn := w.isLt
    have hne : V.Nonempty := card_pos.1 (by omega)
    rw [pathSum_of_nonempty B hne]
    have hterm : ∀ v ∈ V, B w v * pathSum B (V.erase v) v 0 =
        if (v : ℕ) + 1 = w ∧ V.erase v = Ioo 0 v then c v * ∏ j ∈ Iio v, c j else 0 := by
      intro v hv
      have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
      have hwv : w ≠ v := fun h => hwV (h ▸ hv)
      rw [hB w v hw hwv, ih (V.erase v) v (by rw [card_erase_of_mem hv, hV]; rfl)
        (fun h => h0 (mem_of_mem_erase h)) (notMem_erase v V) hv0]
      by_cases h1 : (v : ℕ) + 1 = w <;> by_cases h2 : V.erase v = Ioo 0 v <;> simp [h1, h2]
    rw [sum_congr rfl hterm]
    by_cases hV' : V = Ioo 0 w
    · have hw2 : 2 ≤ (w : ℕ) := by
        obtain ⟨v, hv⟩ := hne
        rw [hV', mem_Ioo, Fin.lt_def, Fin.lt_def, Fin.val_zero] at hv
        omega
      set p : Fin (n + 1) := ⟨(w : ℕ) - 1, by omega⟩ with hp
      have hpv : (p : ℕ) + 1 = w := by simp only [hp]; omega
      have hpV : p ∈ V := by
        rw [hV', mem_Ioo, Fin.lt_def, Fin.lt_def, Fin.val_zero]; omega
      have e1 : V.erase p = Ioo 0 p := by
        rw [hV']
        ext j
        simp only [mem_erase, mem_Ioo, Fin.lt_def, Fin.val_zero, Fin.ext_iff, ne_eq]; omega
      have e2 : Iio w = insert p (Iio p) := by
        ext j
        simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
      rw [if_pos hV', sum_eq_single_of_mem p hpV, if_pos ⟨hpv, e1⟩, e2,
        prod_insert (by simp)]
      intro v _ hvp
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hvp (Fin.ext (by omega))
    · rw [if_neg hV']
      refine sum_eq_zero fun v hv => if_neg ?_
      rintro ⟨h1, h2⟩
      refine hV' ?_
      have hv0 : (v : ℕ) ≠ 0 := fun h => h0 ((Fin.ext h : v = 0) ▸ hv)
      rw [← insert_erase hv, h2]
      ext j
      simp only [mem_Ioo, mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_zero]; omega

/-- The paths from `0` to `0` through a set `S` of other points: there is one if `S` is the
set of the points from `1` to `w`, for some `w`, and none otherwise. -/
theorem pathSum_zero_zero_of_chain
    (hB : ∀ i j, i ≠ 0 → i ≠ j → B i j = if (j : ℕ) + 1 = i then c j else 0)
    {S : Finset (Fin (n + 1))} (h0 : 0 ∉ S) :
    pathSum B S 0 0 = ∑ w, if S = Ioc 0 w then B 0 w * ∏ j ∈ Iio w, c j else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [pathSum_empty, sum_eq_single_of_mem 0 (mem_univ _), if_pos (Ioc_self _).symm]
    · have : Iio (0 : Fin (n + 1)) = ∅ := by
        ext j; simp only [mem_Iio, Fin.lt_def, Fin.val_zero, notMem_empty, iff_false]; omega
      rw [this, prod_empty, mul_one]
    · intro w _ hw
      refine if_neg fun h => ?_
      have : w ∈ Ioc 0 w := by
        have hw' : (w : ℕ) ≠ 0 := fun h => hw (Fin.ext h)
        simp only [mem_Ioc, Fin.lt_def, Fin.val_zero, le_refl, and_true]; omega
      rw [← h] at this
      exact notMem_empty _ this
  · rw [pathSum_of_nonempty B hne, ← sum_subset (subset_univ S)]
    · refine sum_congr rfl fun w hw => ?_
      have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
      have hw' : (w : ℕ) ≠ 0 := fun h => hw0 (Fin.ext h)
      rw [pathSum_zero_of_chain hB _ (S.erase w) w rfl (fun h => h0 (mem_of_mem_erase h))
        (notMem_erase w S) hw0]
      have hiff : S.erase w = Ioo 0 w ↔ S = Ioc 0 w := by
        constructor
        · intro h
          rw [← insert_erase hw, h]
          ext j
          simp only [mem_Ioo, mem_Ioc, mem_insert, Fin.lt_def, Fin.le_def, Fin.ext_iff,
            Fin.val_zero]
          omega
        · intro h
          rw [h]
          ext j
          simp only [mem_Ioo, mem_Ioc, mem_erase, Fin.lt_def, Fin.le_def, Fin.ext_iff,
            Fin.val_zero, ne_eq]
          omega
      simp only [hiff, mul_ite, mul_zero]
    · intro w _ hw
      refine if_neg fun h => hw ?_
      obtain ⟨v, hv⟩ := hne
      rw [h, mem_Ioc, Fin.lt_def, Fin.le_def, Fin.val_zero] at hv
      rw [h, mem_Ioc, Fin.lt_def, Fin.val_zero]
      exact ⟨by omega, le_refl _⟩

/-- The sum over the permutations of all the points: the cycle of `0` runs from `0` to a
point `w` and then down through all the points below `w`, and the other points are fixed. -/
theorem cycleSum_univ_of_chain (x : ℕ → A)
    (hB : ∀ i j, i ≠ 0 → i ≠ j → B i j = if (j : ℕ) + 1 = i then c j else 0)
    (hd : ∀ i, B i i = 1) :
    cycleSum x B univ =
      ∑ w : Fin (n + 1), x ((w : ℕ) + 1) * x 1 ^ (n - (w : ℕ)) * (B 0 w * ∏ j ∈ Iio w, c j) := by
  rw [cycleSum_eq_sum x B (mem_univ (0 : Fin (n + 1)))]
  have hterm : ∀ S ∈ (univ.erase (0 : Fin (n + 1))).powerset,
      x (S.card + 1) * pathSum B S 0 0 * cycleSum x B (univ \ insert 0 S) =
        ∑ w : Fin (n + 1), if S = Ioc 0 w then
          x ((w : ℕ) + 1) * x 1 ^ (n - (w : ℕ)) * (B 0 w * ∏ j ∈ Iio w, c j) else 0 := by
    intro S hS
    have h0 : (0 : Fin (n + 1)) ∉ S := fun h => notMem_erase _ _ (mem_powerset.1 hS h)
    have hrest : cycleSum x B (univ \ insert 0 S) = x 1 ^ (n - S.card) := by
      rw [cycleSum_eq_prod_of_rank x (fun i : Fin (n + 1) => (i : ℕ))]
      · rw [prod_congr rfl fun u _ => by rw [hd u, mul_one], prod_const, card_univ_sdiff,
          Fintype.card_fin, card_insert_of_notMem h0, Nat.add_sub_add_right]
      · intro i hi j _ hij hle
        have hi0 : i ≠ 0 := fun h => by simp [h] at hi
        rw [hB i j hi0 hij, if_neg]
        omega
    rw [hrest, pathSum_zero_zero_of_chain hB h0, mul_sum, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with h
    · rw [h, Fin.card_Ioc, Fin.val_zero, Nat.sub_zero]
      ring
    · rw [mul_zero, zero_mul]
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_ite_eq', if_pos]
  rw [mem_powerset]
  intro j hj
  rw [mem_Ioc, Fin.lt_def, Fin.val_zero] at hj
  exact mem_erase.2 ⟨fun h => by rw [h, Fin.val_zero] at hj; omega, mem_univ _⟩

end Chain

/-- The alternating sum over the subsets `t` of `Fin n` of the products of the entries along
the cycle of a word of the wheel through the points `0, w, w - 1, …, 1`: only the cycle
through all the points is left. -/
theorem sum_neg_one_pow_card_mul_prod_Iio {R : Type*} [CommRing R] {n : ℕ} (w : Fin n) :
    ∑ t : Finset (Fin n), (-1 : R) ^ t.card *
        ((if (w : ℕ) + 1 = n ∧ w ∈ t then 0 else 1) * ∏ j ∈ Iio w, if j ∈ t then -1 else 0) =
      if (w : ℕ) + 1 = n then 1 else 0 := by
  have key : ∀ t : Finset (Fin n), (-1 : R) ^ t.card *
      ((if (w : ℕ) + 1 = n ∧ w ∈ t then 0 else 1) * ∏ j ∈ Iio w, if j ∈ t then -1 else 0) =
      (∏ i ∈ t, -((if i = w ∧ (w : ℕ) + 1 = n then (0 : R) else 1) *
        if i < w then -1 else 1)) * ∏ i ∈ tᶜ, if i < w then (0 : R) else 1 := by
    intro t
    have e1 : (if (w : ℕ) + 1 = n ∧ w ∈ t then (0 : R) else 1) =
        ∏ i ∈ t, if i = w ∧ (w : ℕ) + 1 = n then (0 : R) else 1 := by
      by_cases h : (w : ℕ) + 1 = n ∧ w ∈ t
      · rw [if_pos h]
        symm
        refine prod_eq_zero h.2 ?_
        exact if_pos ⟨rfl, h.1⟩
      · rw [if_neg h]
        symm
        refine prod_eq_one fun i hi => ?_
        rw [if_neg]
        rintro ⟨rfl, h'⟩
        exact h ⟨h', hi⟩
    have e2 : (∏ j ∈ Iio w, if j ∈ t then (-1 : R) else 0) =
        (∏ i ∈ t, if i < w then (-1 : R) else 1) * ∏ i ∈ tᶜ, if i < w then (0 : R) else 1 := by
      have h1 : (∏ j ∈ Iio w, if j ∈ t then (-1 : R) else 0) =
          ∏ i, if i < w then (if i ∈ t then (-1 : R) else 0) else 1 := by
        rw [← prod_filter]
        refine prod_congr ?_ fun _ _ => rfl
        ext j; simp
      have h2 : ((∏ i ∈ t, if i < w then (-1 : R) else 1) *
          ∏ i ∈ tᶜ, if i < w then (0 : R) else 1) =
          ∏ i, if i < w then (if i ∈ t then (-1 : R) else 0) else 1 := by
        rw [← prod_mul_prod_compl t]
        congr 1
        · exact prod_congr rfl fun i hi => by rw [if_pos hi]
        · exact prod_congr rfl fun i hi => by rw [if_neg (mem_compl.1 hi)]
      rw [h1, h2]
    rw [e1, e2, prod_neg, prod_mul_distrib]
    ring
  rw [sum_congr rfl fun t _ => key t, ← Fintype.prod_add]
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : i = w
    · subst hi
      simp [h]
    · have hlt : i < w := by
        rw [Fin.lt_def]
        have := i.isLt
        have : (i : ℕ) ≠ w := fun h' => hi (Fin.ext h')
        omega
      simp [hi, hlt]
  · exact prod_eq_zero (mem_univ w) (by simp [h])

/-! ### The weight of a word of a wheel -/

theorem toFinset_tails_wheelWord (n : ℕ) (s : Finset (Fin n)) :
    (tails (wheelWord n s)).toFinset = univ := by
  have h : tails (wheelWord n s) = (List.finRange n).map (finRotate n) := by
    unfold wheelWord
    rw [tails_flatMap, ← List.flatMap_singleton' ((List.finRange n).map (finRotate n)),
      List.flatMap_map]
    refine List.flatMap_congr fun i _ => ?_
    split_ifs <;> rfl
  ext a
  simp only [h, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, mem_univ,
    iff_true]
  exact (finRotate n).surjective a

/-- The weight of a word of the wheel with `k + 2` spokes: the sum over the points `w` of
the contributions of the permutations whose only cycle of length at least two runs through
`0, w, w - 1, …, 1`. -/
theorem wordWeight_wheelWord (k : ℕ) (s : Finset (Fin (k + 2))) :
    wordWeight (wheelWord (k + 2) s) =
      ∑ w : Fin (k + 2), MvPolynomial.X (w : ℕ) * MvPolynomial.X 0 ^ (k + 1 - (w : ℕ)) *
        ((if (w : ℕ) + 1 = k + 2 ∧ w ∈ s then 0 else 1) *
          ∏ j ∈ Iio w, if j ∈ s then -1 else 0) := by
  have hB : ∀ i j : Fin (k + 2), i ≠ 0 → i ≠ j →
      ((spanEntry (wheelWord (k + 2) s) i j : ℤ) : MvPolynomial ℕ ℚ) =
        if (j : ℕ) + 1 = i then (if j ∈ s then -1 else 0) else 0 := by
    intro i j hi hij
    have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [spanEntry_wheelWord_of_ne_zero s hi' hij]
    by_cases h1 : (j : ℕ) + 1 = i <;> by_cases h2 : j ∈ s <;> simp [h1, h2]
  have hd : ∀ i : Fin (k + 2),
      ((spanEntry (wheelWord (k + 2) s) i i : ℤ) : MvPolynomial ℕ ℚ) = 1 := by
    intro i
    rw [spanEntry, if_pos rfl, Int.cast_one]
  rw [wordWeight, toFinset_tails_wheelWord,
    cycleSum_univ_of_chain (fun m => MvPolynomial.X (m - 1)) hB hd]
  refine sum_congr rfl fun w _ => ?_
  have h0 : ((spanEntry (wheelWord (k + 2) s) 0 w : ℤ) : MvPolynomial ℕ ℚ) =
      if (w : ℕ) + 1 = k + 2 ∧ w ∈ s then 0 else 1 := by
    by_cases hw : (0 : Fin (k + 2)) = w
    · subst hw
      rw [hd, if_neg]
      rintro ⟨h, -⟩
      rw [Fin.val_zero] at h
      omega
    · rw [spanEntry_wheelWord_zero s (Fin.val_zero _) hw]
      split_ifs <;> simp
  rw [h0, Nat.add_sub_cancel, Nat.sub_self]

/-- The alternating sum of the weights of the words of the wheel with `k + 2` spokes is the
variable `X (k + 1)`. -/
theorem sum_wordWeight_wheelWord (k : ℕ) :
    ∑ s : Finset (Fin (k + 2)), ((-1) ^ s.card : ℚ) • wordWeight (wheelWord (k + 2) s) =
      MvPolynomial.X (k + 1) := by
  have hsmul : ∀ s : Finset (Fin (k + 2)),
      ((-1) ^ s.card : ℚ) • wordWeight (wheelWord (k + 2) s) =
        ∑ w : Fin (k + 2), MvPolynomial.X (w : ℕ) * MvPolynomial.X 0 ^ (k + 1 - (w : ℕ)) *
          ((-1) ^ s.card * ((if (w : ℕ) + 1 = k + 2 ∧ w ∈ s then 0 else 1) *
            ∏ j ∈ Iio w, if j ∈ s then -1 else 0)) := by
    intro s
    rw [wordWeight_wheelWord, MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    ring
  rw [sum_congr rfl fun s _ => hsmul s, sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun w _ => by rw [sum_neg_one_pow_card_mul_prod_Iio w],
    sum_eq_single_of_mem (Fin.last (k + 1)) (mem_univ _)]
  · rw [Fin.val_last, if_pos rfl, Nat.sub_self, pow_zero, mul_one, mul_one]
  · intro w _ hw
    rw [if_neg, mul_zero]
    intro h
    exact hw (Fin.ext (by rw [Fin.val_last]; omega))

end WKnot
