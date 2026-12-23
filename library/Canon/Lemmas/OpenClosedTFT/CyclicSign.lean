/-
A sign for lists of open strings whose charges add up to zero.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic

/-!
# The sign of a list of jumps

Let `m` slots be given, some of them open, and an integer `v i` for every slot, zero at the closed
slots and with total sum zero.  The partial sums of `v` are the heights, and the lowest height at an
open slot decides a sign.  A cyclic shift of the open slots changes this sign by the Koszul sign of
the shift for the degrees `v i` modulo `2`: both are `-1` to the sum of the jumps which the shift
moves to the end.

## Main definitions and results

* `OpenClosedTFT.IsShift`: the permutation shifts the open slots cyclically.
* `OpenClosedTFT.orderSign`: the sign.
* `OpenClosedTFT.IsShift.koszulSign_eq`: the Koszul sign of a shift.
* `OpenClosedTFT.IsShift.orderSign_comp_mul`: the sign after a shift.
-/

open Finset

noncomputable section

namespace OpenClosedTFT

variable {m : ℕ} {isOpen : Fin m → Bool}

/-- The number of open slots before the slot `i`. -/
def openRank (isOpen : Fin m → Bool) (i : Fin m) : ℕ :=
  (univ.filter fun j => isOpen j ∧ j < i).card

/-- The rank of an open slot is less than that of a later slot. -/
theorem openRank_lt_openRank {i j : Fin m} (hi : isOpen i) (h : i < j) :
    openRank isOpen i < openRank isOpen j := by
  refine card_lt_card ⟨fun l hl => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact ⟨hl.1, hl.2.trans h⟩
  · have := hs (by simpa using ⟨hi, h⟩ : i ∈ univ.filter fun l => isOpen l ∧ l < j)
    simp at this

/-- The ranks of open slots are in the order of the slots. -/
theorem openRank_lt_iff {i j : Fin m} (hi : isOpen i) (hj : isOpen j) :
    openRank isOpen i < openRank isOpen j ↔ i < j :=
  ⟨fun h => by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with rfl | h'
    · exact lt_irrefl _ h
    · exact (openRank_lt_openRank hj h').asymm h, openRank_lt_openRank hi⟩

/-- The rank of an open slot is less than the number of open slots. -/
theorem openRank_lt_card {i : Fin m} (hi : isOpen i) :
    openRank isOpen i < (univ.filter fun j => isOpen j).card := by
  refine card_lt_card ⟨fun l hl => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact hl.1
  · have := hs (by simpa using hi : i ∈ univ.filter fun l => isOpen l)
    simp at this

/-- The sum of the first `i` jumps and the jump at `i`. -/
def height (v : Fin m → ℤ) (i : Fin m) : ℤ := ∑ j ∈ univ.filter (· ≤ i), v j

/-- The lowest height at an open slot. -/
def lowest (isOpen : Fin m → Bool) (v : Fin m → ℤ) : ℤ :=
  if h : (univ.filter fun j => isOpen j).Nonempty then
    (univ.filter fun j => isOpen j).inf' h (height v) else 0

/-- `σ` shifts the open slots cyclically by `k` and fixes the closed ones. -/
structure IsShift (isOpen : Fin m → Bool) (σ : Equiv.Perm (Fin m)) (k : ℕ) : Prop where
  closed : ∀ i, isOpen i = false → σ i = i
  lt : k < (univ.filter fun j => isOpen j).card
  rank : ∀ i, isOpen i → openRank isOpen (σ i) =
    (openRank isOpen i + k) % (univ.filter fun j => isOpen j).card

variable {σ : Equiv.Perm (Fin m)} {k : ℕ} {v : Fin m → ℤ}

/-- A shift carries open slots to open slots and closed slots to closed slots. -/
theorem IsShift.isOpen_apply (h : IsShift isOpen σ k) (i : Fin m) : isOpen (σ i) = isOpen i := by
  cases hi : isOpen i
  · rw [h.closed i hi, hi]
  · by_contra hn
    have h1 : isOpen (σ i) = false := by simpa using hn
    have h2 := σ.injective (h.closed (σ i) h1)
    rw [h2, hi] at h1
    exact Bool.noConfusion h1

/-- For an open slot `l` the inverse shift has the rank diminished by `k`. -/
theorem IsShift.rank_symm (h : IsShift isOpen σ k) {l : Fin m} (hl : isOpen l) :
    openRank isOpen (σ.symm l) = if k ≤ openRank isOpen l then openRank isOpen l - k
      else openRank isOpen l + (univ.filter fun j => isOpen j).card - k := by
  have h1 : isOpen (σ.symm l) := by
    have := h.isOpen_apply (σ.symm l)
    rw [σ.apply_symm_apply] at this
    rw [← this, hl]
  have h2 := h.rank _ h1
  rw [σ.apply_symm_apply] at h2
  have h3 := openRank_lt_card h1
  have h4 := openRank_lt_card hl
  have h5 := h.lt
  set N := (univ.filter fun j => isOpen j).card
  rcases lt_or_ge (openRank isOpen (σ.symm l) + k) N with h6 | h6
  · rw [Nat.mod_eq_of_lt h6] at h2
    rw [if_pos (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod h6, Nat.mod_eq_of_lt (by omega)] at h2
    rw [if_neg (by omega)]
    omega

/-- The heights after a shift. -/
theorem IsShift.height_comp (h : IsShift isOpen σ k) (hv : ∀ i, isOpen i = false → v i = 0)
    (h0 : ∑ i, v i = 0) {i : Fin m} (hi : isOpen i) :
    height (fun j => v (σ j)) i = height v (σ i) -
      ∑ l ∈ univ.filter (fun l => isOpen l ∧ openRank isOpen l < k), v l := by
  have hσi : isOpen (σ i) := by rw [h.isOpen_apply, hi]
  have hop : ∀ p : Fin m → Prop, ∀ [DecidablePred p], ∑ l ∈ univ.filter p, v l =
      ∑ l ∈ univ.filter (fun l => isOpen l ∧ p l), v l := by
    intro p _
    symm
    refine sum_subset (fun l hl => ?_) fun l hl hn => ?_
    · simp only [mem_filter, mem_univ, true_and] at hl ⊢
      exact hl.2
    · simp only [mem_filter, mem_univ, true_and, not_and] at hl hn
      exact hv l (by simpa using fun h' => hn h' hl)
  have e1 : height (fun j => v (σ j)) i =
      ∑ l ∈ univ.filter (fun l => isOpen l ∧ σ.symm l ≤ i), v l := by
    rw [← hop]
    refine sum_bij (fun j _ => σ j) (fun j hj => ?_) (fun _ _ _ _ e => σ.injective e)
      (fun l hl => ⟨σ.symm l, ?_, σ.apply_symm_apply l⟩) fun _ _ => rfl
    · simpa using hj
    · simpa using hl
  have e2 : height v (σ i) = ∑ l ∈ univ.filter (fun l => isOpen l ∧ l ≤ σ i), v l := hop _
  have hle : ∀ {l j : Fin m}, isOpen l → isOpen j →
      (l ≤ j ↔ openRank isOpen l ≤ openRank isOpen j) := fun hl hj => by
    rw [← not_lt, ← not_lt, openRank_lt_iff hj hl]
  have hs : ∀ {l : Fin m}, isOpen l → isOpen (σ.symm l) := fun {l} hl => by
    have := h.isOpen_apply (σ.symm l)
    rw [σ.apply_symm_apply] at this
    rw [← this, hl]
  have hr := h.rank i hi
  have h3 := openRank_lt_card hi
  have h5 := h.lt
  set N := (univ.filter fun j => isOpen j).card with hN
  rw [e1, e2]
  rcases lt_or_ge (openRank isOpen i + k) N with h6 | h6
  · rw [Nat.mod_eq_of_lt h6] at hr
    rw [eq_sub_iff_add_eq, ← sum_union (disjoint_left.2 fun l hl hl' => ?_)]
    · refine sum_congr (ext fun l => ?_) fun _ _ => rfl
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨hl, h7⟩ | ⟨hl, h7⟩)
        · refine ⟨hl, (hle hl hσi).2 ?_⟩
          rw [hle (hs hl) hi, h.rank_symm hl] at h7
          have := openRank_lt_card hl
          split_ifs at h7 <;> omega
        · exact ⟨hl, (hle hl hσi).2 (by omega)⟩
      · rintro ⟨hl, h7⟩
        rw [hle hl hσi] at h7
        by_cases h8 : openRank isOpen l < k
        · exact Or.inr ⟨hl, h8⟩
        · refine Or.inl ⟨hl, ?_⟩
          rw [hle (hs hl) hi, h.rank_symm hl, if_pos (by omega)]
          omega
    · simp only [mem_filter, mem_univ, true_and] at hl hl'
      have h7 := hl.2
      rw [hle (hs hl.1) hi, h.rank_symm hl.1, if_neg (by omega)] at h7
      omega
  · rw [Nat.mod_eq_sub_mod h6, Nat.mod_eq_of_lt (by omega)] at hr
    have e3 : ∑ l ∈ univ.filter (fun l => isOpen l ∧ σ.symm l ≤ i), v l +
        ∑ l ∈ univ.filter (fun l => isOpen l ∧ openRank isOpen l < k), v l =
        ∑ l ∈ univ.filter (fun l => isOpen l ∧ l ≤ σ i), v l + ∑ l, v l := by
      have e4 : ∑ l, v l = ∑ l ∈ univ.filter (fun l => isOpen l ∧ openRank isOpen l < k), v l +
          ∑ l ∈ univ.filter (fun l => isOpen l ∧ ¬ openRank isOpen l < k), v l := by
        have := hop (fun _ => True)
        rw [filter_true] at this
        rw [this, ← sum_filter_add_sum_filter_not _ (fun l => openRank isOpen l < k)]
        congr 1 <;> refine sum_congr (ext fun l => ?_) fun _ _ => rfl <;> simp
      have e5 : ∑ l ∈ univ.filter (fun l => isOpen l ∧ σ.symm l ≤ i), v l =
          ∑ l ∈ univ.filter (fun l => isOpen l ∧ l ≤ σ i), v l +
          ∑ l ∈ univ.filter (fun l => isOpen l ∧ ¬ openRank isOpen l < k), v l := by
        rw [← sum_union (disjoint_left.2 fun l hl hl' => ?_)]
        · refine sum_congr (ext fun l => ?_) fun _ _ => rfl
          simp only [mem_union, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hl, h7⟩
            rw [hle (hs hl) hi, h.rank_symm hl] at h7
            by_cases h8 : openRank isOpen l < k
            · refine Or.inl ⟨hl, (hle hl hσi).2 ?_⟩
              rw [if_neg (by omega)] at h7
              omega
            · exact Or.inr ⟨hl, h8⟩
          · rintro (⟨hl, h7⟩ | ⟨hl, h7⟩)
            · refine ⟨hl, ?_⟩
              rw [hle hl hσi] at h7
              rw [hle (hs hl) hi, h.rank_symm hl, if_neg (by omega)]
              omega
            · refine ⟨hl, ?_⟩
              have := openRank_lt_card hl
              rw [hle (hs hl) hi, h.rank_symm hl, if_pos (by omega)]
              omega
        · simp only [mem_filter, mem_univ, true_and] at hl hl'
          have h7 := hl.2
          rw [hle hl.1 hσi] at h7
          omega
      rw [e4, e5]
      ring
    rw [h0, add_zero] at e3
    exact eq_sub_iff_add_eq.2 e3

/-- Where there is a shift there is an open slot. -/
theorem IsShift.nonempty (h : IsShift isOpen σ k) :
    (univ.filter fun j => isOpen j).Nonempty :=
  card_pos.1 (k.zero_le.trans_lt h.lt)

/-- The lowest height after a shift. -/
theorem IsShift.lowest_comp (h : IsShift isOpen σ k) (hv : ∀ i, isOpen i = false → v i = 0)
    (h0 : ∑ i, v i = 0) :
    lowest isOpen (fun j => v (σ j)) = lowest isOpen v -
      ∑ l ∈ univ.filter (fun l => isOpen l ∧ openRank isOpen l < k), v l := by
  have hne := h.nonempty
  unfold lowest
  rw [dif_pos hne, dif_pos hne, eq_sub_iff_add_eq]
  refine le_antisymm ((le_inf'_iff _ _).2 fun l hl => ?_) ?_
  · have hl' : isOpen (σ.symm l) := by
      have := h.isOpen_apply (σ.symm l)
      rw [σ.apply_symm_apply] at this
      rw [← this]
      simpa using hl
    have h1 := h.height_comp hv h0 hl'
    rw [σ.apply_symm_apply] at h1
    rw [← le_sub_iff_add_le, ← h1]
    exact inf'_le _ (by simpa using hl')
  · rw [← sub_le_iff_le_add, le_inf'_iff]
    intro i hi
    have hi' : isOpen i := by simpa using hi
    rw [h.height_comp hv h0 hi']
    refine sub_le_sub_right (inf'_le _ ?_) _
    simpa [h.isOpen_apply] using hi'

/-- The sign of a sum of degrees is the product of the signs. -/
theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- A product of signs of degrees is the sign of the sum. -/
theorem prod_neg_one_pow_val {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, (-1 : ℂ) ^ (f i).val = (-1) ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, neg_one_pow_val_add]

/-- An integral power of `-1` depends on the exponent modulo `2`. -/
theorem neg_one_zpow_eq (n : ℤ) : (-1 : ℂ) ^ n = (-1) ^ (n : ZMod 2).val := by
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (by exact_mod_cast h.two_dvd)]
    simp
  · obtain ⟨j, rfl⟩ := h
    have : ((2 * j + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      ring
    rw [this, Odd.neg_one_zpow ⟨j, rfl⟩, ZMod.val_one, pow_one]

/-- The Koszul sign of a cyclic shift of jumps that add up to zero. -/
theorem IsShift.koszulSign_eq (h : IsShift isOpen σ k) (hv : ∀ i, isOpen i = false → v i = 0)
    (h0 : ∑ i, v i = 0) :
    koszulSign σ (fun i => (v i : ZMod 2)) =
      (-1) ^ ∑ l ∈ univ.filter (fun l => isOpen l ∧ openRank isOpen l < k), v l := by
  set P := univ.filter (fun l => isOpen l ∧ openRank isOpen l < k) with hP
  set Q := univ.filter (fun l => isOpen l ∧ ¬ openRank isOpen l < k) with hQ
  have hs : ∀ {l : Fin m}, isOpen l → isOpen (σ.symm l) := fun {l} hl => by
    have := h.isOpen_apply (σ.symm l)
    rw [σ.apply_symm_apply] at this
    rw [← this, hl]
  have h5 := h.lt
  unfold koszulSign
  have e1 : ∏ p ∈ univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ σ.symm p.2 < σ.symm p.1),
      (-1 : ℂ) ^ ((v p.1 : ZMod 2) * (v p.2 : ZMod 2)).val =
      ∏ p ∈ P ×ˢ Q, (-1 : ℂ) ^ ((v p.1 : ZMod 2) * (v p.2 : ZMod 2)).val := by
    symm
    refine prod_subset (fun p hp => ?_) fun p hp hn => ?_
    · simp only [hP, hQ, mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      refine ⟨(openRank_lt_iff h1 h3).1 (by omega), (openRank_lt_iff (hs h3) (hs h1)).1 ?_⟩
      rw [h.rank_symm h1, h.rank_symm h3, if_pos (by omega), if_neg (by omega)]
      have := openRank_lt_card h3
      omega
    · simp only [hP, hQ, mem_product, mem_filter, mem_univ, true_and] at hp hn
      by_cases h1 : isOpen p.1
      · by_cases h2 : isOpen p.2
        · refine absurd ⟨⟨h1, ?_⟩, h2, ?_⟩ hn <;>
          · have h6 := (openRank_lt_iff h1 h2).2 hp.1
            have h7 := (openRank_lt_iff (hs h2) (hs h1)).2 hp.2
            rw [h.rank_symm h1, h.rank_symm h2] at h7
            have := openRank_lt_card h2
            split_ifs at h7 <;> omega
        · rw [hv p.2 (by simpa using h2)]
          simp
      · rw [hv p.1 (by simpa using h1)]
        simp
  rw [e1, prod_neg_one_pow_val, neg_one_zpow_eq]
  congr 2
  rw [sum_product]
  dsimp only
  rw [← sum_mul_sum]
  have e2 : (∑ l ∈ P, v l) + ∑ l ∈ Q, v l = 0 := by
    rw [← h0]
    have e3 : ∑ l, v l = ∑ l ∈ univ.filter (fun l => isOpen l), v l :=
      (sum_subset (subset_univ _) fun l _ hl => hv l (by simpa using hl)).symm
    have e5 := sum_filter_add_sum_filter_not (univ.filter fun l => isOpen l)
      (fun l => openRank isOpen l < k) v
    rw [filter_filter, filter_filter] at e5
    rw [e3, ← e5]
  have e4 : (∑ l ∈ Q, (v l : ZMod 2)) = ∑ l ∈ P, (v l : ZMod 2) := by
    have := congrArg (Int.cast : ℤ → ZMod 2) e2
    push_cast at this
    rw [eq_neg_of_add_eq_zero_right this]
    exact ZMod.neg_eq_self_mod_two _
  rw [e4]
  push_cast
  generalize ∑ l ∈ P, (v l : ZMod 2) = b
  revert b
  decide

/-- The sign `(-1) ^ n`, with `n` the lowest height at an open slot. -/
def orderSign (isOpen : Fin m → Bool) (v : Fin m → ℤ) : ℂ :=
  (-1) ^ lowest isOpen v

/-- The square of the sign is `1`. -/
theorem orderSign_mul_self (isOpen : Fin m → Bool) (v : Fin m → ℤ) :
    orderSign isOpen v * orderSign isOpen v = 1 := by
  unfold orderSign
  rw [← mul_zpow]
  simp

/-- A cyclic shift changes the sign by the Koszul sign. -/
theorem IsShift.orderSign_comp_mul (h : IsShift isOpen σ k)
    (hv : ∀ i, isOpen i = false → v i = 0) (h0 : ∑ i, v i = 0) :
    orderSign isOpen (fun j => v (σ j)) * koszulSign σ (fun i => (v i : ZMod 2)) =
      orderSign isOpen v := by
  unfold orderSign
  rw [h.lowest_comp hv h0, h.koszulSign_eq hv h0, ← zpow_add₀ (by simp), sub_add_cancel]

end OpenClosedTFT
