import Canon.Lemmas.WKnot.ArrowDivision

/-!
# The weight of a chain of arrows

For the word `t₀ ⋯ tₖ hₖ₊₁ h₀ ⋯ hₖ tₖ₊₁` of arrow ends on a long line (the tails of the
arrows `0, …, k`, the head of the arrow `k + 1`, the heads of the arrows `0, …, k` and the
tail of the arrow `k + 1`), the weight with the variable `X 0` set to zero is
`(-1) ^ (k + 1) * X (k + 1)` (`WKnot.killArrow_wordWeight_chainWord`): the only permutation of the
arrows without fixed points that contributes to the weight is the cycle
`k + 1 → k → ⋯ → 0 → k + 1`. So, up to a sign and modulo the single arrow, the diagram of
this word is the wheel with `k + 2` spokes.
-/

namespace WKnot

open Finset

variable {A : Type*} [CommRing A]

/-! ### Paths for a triangular array -/

/-- The sum over the paths from `u` through all the points of `V` vanishes when every entry
`B a b` with `a < b` vanishes and some point of `V` is greater than `u`: a path would have to
step up to reach the greatest point. -/
theorem pathSum_eq_zero_of_lt {B : ℕ → ℕ → A} {V : Finset ℕ} {u v : ℕ} (hu : u ∉ V)
    (hB : ∀ a ∈ insert u V, ∀ b ∈ V, a < b → B a b = 0) (h : ∃ w ∈ V, u < w) :
    pathSum B V u v = 0 := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    obtain ⟨w', hw', huw'⟩ := h
    rw [pathSum_of_nonempty B ⟨w', hw'⟩]
    refine sum_eq_zero fun w hw => ?_
    by_cases hlt : u < w
    · rw [hB u (mem_insert_self u V) w hw hlt, zero_mul]
    · have hwu : w < u := lt_of_le_of_ne (not_lt.1 hlt) fun e => hu (e ▸ hw)
      have hne : w' ≠ w := (hwu.trans huw').ne'
      rw [ih (V.erase w) (erase_ssubset hw) (notMem_erase w V) (fun a ha b hb hab => ?_)
        ⟨w', mem_erase.2 ⟨hne, hw'⟩, hwu.trans huw'⟩, mul_zero]
      refine hB a (mem_insert_of_mem ?_) b (mem_of_mem_erase hb) hab
      rcases mem_insert.1 ha with rfl | ha
      · exact hw
      · exact mem_of_mem_erase ha

/-- The sum over the paths from `u` through all the points of `V` to `v`, when `u` is greater
than the points of `V`, the entries `B a b` of the points are `-1` for `b < a` and `0` for
`a < b`, and the entries `B a v` are `-1`: only the decreasing path contributes. -/
theorem pathSum_eq_neg_one_pow {B : ℕ → ℕ → A} {V : Finset ℕ} {u v : ℕ}
    (hu : ∀ w ∈ V, w < u) (h0 : ∀ a ∈ V, ∀ b ∈ V, a < b → B a b = 0)
    (h1 : ∀ a ∈ insert u V, ∀ b ∈ V, b < a → B a b = -1)
    (hv : ∀ a ∈ insert u V, B a v = -1) : pathSum B V u v = (-1) ^ (V.card + 1) := by
  induction V using Finset.strongInduction generalizing u with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · rw [pathSum_empty, card_empty, zero_add, pow_one]
      exact hv u (mem_insert_self u ∅)
    · have hM : V.max' hV ∈ V := V.max'_mem hV
      have hsub : ∀ a ∈ insert (V.max' hV) (V.erase (V.max' hV)), a ∈ V := by
        intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · exact hM
        · exact mem_of_mem_erase ha
      rw [pathSum_of_nonempty B hV, sum_eq_single (V.max' hV)]
      · rw [h1 u (mem_insert_self u V) _ hM (hu _ hM),
          ih (V.erase (V.max' hV)) (erase_ssubset hM)
            (fun w hw => lt_of_le_of_ne (V.le_max' w (mem_of_mem_erase hw)) (ne_of_mem_erase hw))
            (fun a ha b hb hab => h0 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab)
            (fun a ha b hb hab => h1 a (mem_insert_of_mem (hsub a ha)) b (mem_of_mem_erase hb) hab)
            (fun a ha => hv a (mem_insert_of_mem (hsub a ha))),
          card_erase_of_mem hM, Nat.sub_add_cancel (card_pos.2 hV), pow_succ]
        ring
      · intro w hw hne
        have hwM : w < V.max' hV := lt_of_le_of_ne (V.le_max' w hw) hne
        rw [pathSum_eq_zero_of_lt (notMem_erase w V) (fun a ha b hb hab => ?_)
          ⟨V.max' hV, mem_erase.2 ⟨hne.symm, hM⟩, hwM⟩, mul_zero]
        refine h0 a ?_ b (mem_of_mem_erase hb) hab
        rcases mem_insert.1 ha with rfl | ha
        · exact hw
        · exact mem_of_mem_erase ha
      · exact fun h => absurd hM h

/-! ### The positions of the letters of the chain -/

/-- The position of a value of an injective function in the list of its values on
`0, …, n - 1`. -/
theorem idxOf_map_range {α : Type*} [BEq α] [LawfulBEq α] {f : ℕ → α}
    (hf : Function.Injective f) {i n : ℕ} (h : i < n) :
    ((List.range n).map f).idxOf (f i) = i := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [List.idxOf_append_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 h', rfl⟩), ih h']
    · have hm : f i ∉ (List.range i).map f := by
        intro hmem
        obtain ⟨j, hj, hji⟩ := List.mem_map.1 hmem
        exact (List.mem_range.1 hj).ne (hf hji)
      rw [List.idxOf_append_of_notMem hm, List.map_cons, List.map_nil, List.idxOf_cons_self,
        List.length_map, List.length_range, add_zero]

/-- The word `t₀ ⋯ tₙ₋₁ hₙ h₀ ⋯ hₙ₋₁ tₙ` of arrow ends. -/
def chainWord (n : ℕ) : List (ℕ ⊕ ℕ) :=
  ((List.range n).map Sum.inl ++ [Sum.inr n]) ++ ((List.range n).map Sum.inr ++ [Sum.inl n])

/-- The position of the tail of the arrow `i < n` in the chain. -/
theorem idxOf_inl_chainWord {i n : ℕ} (h : i < n) : (chainWord n).idxOf (Sum.inl i) = i := by
  have hm : (Sum.inl i : ℕ ⊕ ℕ) ∈ (List.range n).map Sum.inl :=
    List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩
  have e : ((List.range n).map Sum.inl).idxOf (Sum.inl i : ℕ ⊕ ℕ) = i :=
    idxOf_map_range Sum.inl_injective h
  unfold chainWord
  rw [List.idxOf_append_of_mem (List.mem_append_left _ hm), List.idxOf_append_of_mem hm, e]

/-- The position of the head of the arrow `n` in the chain. -/
theorem idxOf_inr_chainWord_self (n : ℕ) : (chainWord n).idxOf (Sum.inr n) = n := by
  have hm : (Sum.inr n : ℕ ⊕ ℕ) ∉ (List.range n).map Sum.inl := by
    intro h
    obtain ⟨j, -, hj⟩ := List.mem_map.1 h
    cases hj
  unfold chainWord
  rw [List.idxOf_append_of_mem (List.mem_append_right _ List.mem_cons_self),
    List.idxOf_append_of_notMem hm, List.idxOf_cons_self, List.length_map, List.length_range,
    add_zero]

/-- The position of the head of the arrow `i < n` in the chain. -/
theorem idxOf_inr_chainWord {i n : ℕ} (h : i < n) :
    (chainWord n).idxOf (Sum.inr i) = n + 1 + i := by
  have hm : (Sum.inr i : ℕ ⊕ ℕ) ∉ (List.range n).map Sum.inl ++ [Sum.inr n] := by
    intro h'
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨j, -, hj⟩ := List.mem_map.1 h'
      cases hj
    · exact h.ne (Sum.inr.inj (List.mem_singleton.1 h'))
  have hm' : (Sum.inr i : ℕ ⊕ ℕ) ∈ (List.range n).map Sum.inr :=
    List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩
  have e : ((List.range n).map Sum.inr).idxOf (Sum.inr i : ℕ ⊕ ℕ) = i :=
    idxOf_map_range Sum.inr_injective h
  unfold chainWord
  rw [List.idxOf_append_of_notMem hm, List.idxOf_append_of_mem hm', e, List.length_append,
    List.length_map, List.length_range, List.length_singleton]

/-- The position of the tail of the arrow `n` in the chain. -/
theorem idxOf_inl_chainWord_self (n : ℕ) :
    (chainWord n).idxOf (Sum.inl n) = n + 1 + n := by
  have hm : (Sum.inl n : ℕ ⊕ ℕ) ∉ (List.range n).map Sum.inl ++ [Sum.inr n] := by
    intro h'
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨j, hj, hjn⟩ := List.mem_map.1 h'
      exact (List.mem_range.1 hj).ne (Sum.inl.inj hjn)
    · cases List.mem_singleton.1 h'
  have hm' : (Sum.inl n : ℕ ⊕ ℕ) ∉ (List.range n).map Sum.inr := by
    intro h'
    obtain ⟨j, -, hj⟩ := List.mem_map.1 h'
    cases hj
  unfold chainWord
  rw [List.idxOf_append_of_notMem hm, List.idxOf_append_of_notMem hm', List.idxOf_cons_self,
    List.length_append, List.length_map, List.length_map, List.length_range,
    List.length_singleton, add_zero]

/-- The arrows of the chain are `0, …, n`. -/
theorem toFinset_tails_chainWord (n : ℕ) : (tails (chainWord n)).toFinset = range (n + 1) := by
  unfold chainWord
  rw [tails_append, tails_append, tails_append, tails_map_inl, tails_map_inr]
  change (List.range n ++ [] ++ ([] ++ [n])).toFinset = _
  rw [List.append_nil, List.nil_append, ← List.range_succ, List.toFinset_range]

/-- The entries of the matrix of the chain between two of the arrows `0, …, n - 1`. -/
theorem spanEntry_chainWord {i j n : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    spanEntry (chainWord n) i j = if j < i then -1 else 0 := by
  unfold spanEntry
  rw [if_neg hij, idxOf_inr_chainWord hj, idxOf_inl_chainWord hi, idxOf_inr_chainWord hi,
    if_neg (by omega)]
  by_cases h : j < i
  · rw [if_pos (by omega), if_pos h]
    rfl
  · rw [if_neg (by omega), if_neg h]
    rfl

/-- The entry of the matrix of the chain from one of the arrows `0, …, n - 1` to the arrow
`n`. -/
theorem spanEntry_chainWord_right {i n : ℕ} (hi : i < n) : spanEntry (chainWord n) i n = -1 := by
  unfold spanEntry
  rw [if_neg hi.ne, idxOf_inr_chainWord_self, idxOf_inl_chainWord hi, idxOf_inr_chainWord hi,
    if_neg (by omega), if_pos (by omega)]
  rfl

/-- The entry of the matrix of the chain from the arrow `n` to one of the arrows
`0, …, n - 1`. -/
theorem spanEntry_chainWord_left {j n : ℕ} (hj : j < n) : spanEntry (chainWord n) n j = 1 := by
  unfold spanEntry
  rw [if_neg hj.ne', idxOf_inr_chainWord hj, idxOf_inl_chainWord_self, idxOf_inr_chainWord_self,
    if_pos (by omega), if_neg (by omega)]
  rfl

/-! ### The weight of the chain -/

/-- **The weight of the chain**: the weight of the word `t₀ ⋯ tₖ hₖ₊₁ h₀ ⋯ hₖ tₖ₊₁`, with the
variable `X 0` set to zero, is `(-1) ^ (k + 1) * X (k + 1)`. -/
theorem killArrow_wordWeight_chainWord (k : ℕ) :
    ArrowSpace.killArrow (wordWeight (chainWord (k + 1))) =
      (-1) ^ (k + 1) * MvPolynomial.X (k + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, n = k + 1 := ⟨_, rfl⟩
  rw [← hn]
  have hk : k < n := by omega
  let x' : ℕ → MvPolynomial ℕ ℚ := fun m => ArrowSpace.killArrow (MvPolynomial.X (m - 1))
  let B : ℕ → ℕ → MvPolynomial ℕ ℚ :=
    fun i j => ((spanEntry (chainWord n) i j : ℤ) : MvPolynomial ℕ ℚ)
  have h1 : ArrowSpace.killArrow (wordWeight (chainWord n)) = cycleSum x' B (range (n + 1)) := by
    unfold wordWeight
    rw [toFinset_tails_chainWord]
    refine (map_cycleSum ArrowSpace.killArrow.toRingHom (fun m => MvPolynomial.X (m - 1))
      (fun i j => ((spanEntry (chainWord n) i j : ℤ) : MvPolynomial ℕ ℚ)) (range (n + 1))).trans
      (cycleSum_congr fun i _ j _ => ?_)
    exact map_intCast ArrowSpace.killArrow _
  have hx1 : x' 1 = 0 := ArrowSpace.killArrow_X_zero
  have hxn : x' (n + 1) = MvPolynomial.X n := by
    change ArrowSpace.killArrow (MvPolynomial.X n) = _
    rw [hn, ArrowSpace.killArrow_X_succ]
  have hBlow : ∀ i < n, ∀ j < n, i ≠ j → B i j = if j < i then -1 else 0 := by
    intro i hi j hj hij
    change ((spanEntry (chainWord n) i j : ℤ) : MvPolynomial ℕ ℚ) = _
    rw [spanEntry_chainWord hi hj hij]
    split_ifs <;> simp
  have hBr : ∀ i < n, B i n = -1 := by
    intro i hi
    change ((spanEntry (chainWord n) i n : ℤ) : MvPolynomial ℕ ℚ) = _
    rw [spanEntry_chainWord_right hi]
    simp
  have hBl : ∀ j < n, B n j = 1 := by
    intro j hj
    change ((spanEntry (chainWord n) n j : ℤ) : MvPolynomial ℕ ℚ) = _
    rw [spanEntry_chainWord_left hj]
    simp
  have hU : (range (n + 1)).erase n = range n := by
    rw [range_add_one, erase_insert notMem_range_self]
  rw [h1, cycleSum_eq_sum x' B (self_mem_range_succ n), hU, sum_eq_single (range n)]
  · have hsd : range (n + 1) \ insert n (range n) = ∅ := by
      rw [← range_add_one, sdiff_self]
      rfl
    have hp : pathSum B (range n) n n = (-1) ^ n := by
      have he : (range n).erase k = range k := by
        rw [hn, range_add_one, erase_insert notMem_range_self]
      rw [pathSum_of_nonempty B ⟨k, mem_range.2 hk⟩, sum_eq_single k]
      · have hins : ∀ a ∈ insert k (range k), a < n := by
          intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact hk
          · exact (mem_range.1 ha).trans hk
        rw [hBl k hk, one_mul, he, pathSum_eq_neg_one_pow (fun w hw => mem_range.1 hw)
          (fun a ha b hb hab => ?_) (fun a ha b hb hab => ?_) (fun a ha => hBr a (hins a ha)),
          card_range, hn]
        · rw [hBlow a ((mem_range.1 ha).trans hk) b ((mem_range.1 hb).trans hk) hab.ne,
            if_neg (by omega)]
        · rw [hBlow a (hins a ha) b ((mem_range.1 hb).trans hk) hab.ne', if_pos hab]
      · intro w hw hne
        have hwn : w < n := mem_range.1 hw
        have hwk : w < k := by omega
        rw [pathSum_eq_zero_of_lt (notMem_erase w _) (fun a ha b hb hab => ?_)
          ⟨k, mem_erase.2 ⟨fun e => hne e.symm, mem_range.2 hk⟩, hwk⟩, mul_zero]
        have ha' : a < n := by
          rcases mem_insert.1 ha with rfl | ha
          · exact hwn
          · exact mem_range.1 (mem_of_mem_erase ha)
        rw [hBlow a ha' b (mem_range.1 (mem_of_mem_erase hb)) hab.ne, if_neg (by omega)]
      · exact fun h => absurd (mem_range.2 hk) h
    rw [hsd, cycleSum_empty, mul_one, card_range, hxn, hp, mul_comm]
  · intro S hS hne
    have hSR : S ⊆ range n := mem_powerset.1 hS
    obtain ⟨a, haR, haS⟩ : ∃ a ∈ range n, a ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hne (Subset.antisymm hSR hcon)
    have hlt : ∀ i ∈ range (n + 1) \ insert n S, i < n := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
      have h3 : i ≠ n := fun e => hi2 (e ▸ mem_insert_self n S)
      have h4 := mem_range.1 hi1
      omega
    have hmem : a ∈ range (n + 1) \ insert n S := by
      rw [mem_sdiff, mem_insert, not_or]
      exact ⟨mem_range.2 ((mem_range.1 haR).trans (Nat.lt_succ_self n)), (mem_range.1 haR).ne, haS⟩
    rw [cycleSum_eq_prod_of_rank x' id (fun i hi j hj hij hle => ?_),
      prod_eq_zero hmem (by rw [hx1, zero_mul]), mul_zero]
    have hle' : i ≤ j := hle
    rw [hBlow i (hlt i hi) j (hlt j hj) hij, if_neg (by omega)]
  · exact fun h => absurd (mem_powerset.2 (Subset.refl _)) h

end WKnot
