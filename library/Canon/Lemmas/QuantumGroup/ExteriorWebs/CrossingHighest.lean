/-
The crossings of two strands on the quantum exterior algebra at a wedge of the first letters.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.LadderEntries

/-!
# The crossings at a highest wedge

A crossing of two strands is an alternating sum of ladders.  Let one of the sets `A` and `B` of
letters contain with every letter all smaller ones, the set `A` for a positive crossing and `B` for
a negative one.  The crossing exchanges `x_A ⊗ x_B` up to a power of the parameter: all other
coefficients cancel in pairs.

* `QuantumGroup.ExteriorWebs.crossing_initial`: the positive crossing.
* `QuantumGroup.ExteriorWebs.crossing_neg_initial`: the negative crossing.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R] (v : Rˣ) {A B C E K : Finset I}

/-- A letter of the second strand that goes to neither of `A` and `C` may be on the lower rung or
not. -/
theorem insert_mem_lowerRungs {k : I} (hkB : k ∈ B) (hkA : k ∉ A) (hkC : k ∉ C) :
    insert k K ∈ lowerRungs A B C E ↔ K ∈ lowerRungs A B C E := by
  by_cases hkK : k ∈ K
  · rw [insert_eq_of_mem hkK]
  have hU : (A ∪ insert k K) \ C = insert k ((A ∪ K) \ C) := by
    rw [union_insert, insert_sdiff_of_notMem _ hkC]
  have hR : B \ K = insert k (B \ insert k K) := by
    rw [sdiff_insert, insert_erase (mem_sdiff.2 ⟨hkB, hkK⟩)]
  have hkR : k ∉ B \ insert k K := fun h => (mem_sdiff.1 h).2 (mem_insert_self k K)
  have hkU : k ∉ (A ∪ K) \ C := fun h => by
    rcases mem_union.1 (mem_sdiff.1 h).1 with h | h
    exacts [hkA h, hkK h]
  have h1 : C ⊆ A ∪ insert k K ↔ C ⊆ A ∪ K := by
    rw [union_insert]
    exact subset_insert_iff_of_notMem hkC
  simp only [lowerRungs, mem_filter, mem_powerset, insert_subset_iff, mem_sdiff, h1, hU]
  rw [hR, disjoint_insert_left, disjoint_insert_right, insert_union, union_insert]
  tauto

/-- One more letter on the lower rung changes the exponent of a ladder by a number that does not
depend on the other letters there. -/
theorem ladderExponent_insert {k : I} (hK : K ∈ lowerRungs A B C E) (hkB : k ∈ B) (hkA : k ∉ A)
    (hkC : k ∉ C) (hkK : k ∉ K) : ladderExponent A B C (insert k K) =
      ladderExponent A B C K + (cross C {k} - cross B {k} + (cross {k} B - cross {k} C)) := by
  obtain ⟨hKB, hCK, -⟩ := mem_filter.1 hK
  obtain ⟨hKB, hKA⟩ := subset_sdiff.1 (mem_powerset.1 hKB)
  have hkR : k ∈ B \ K := mem_sdiff.2 ⟨hkB, hkK⟩
  have hkU : k ∉ (A ∪ K) \ C := fun h => by
    rcases mem_union.1 (mem_sdiff.1 h).1 with h | h
    exacts [hkA h, hkK h]
  have hR : B \ insert k K = (B \ K).erase k := by rw [sdiff_insert]
  have hU : (A ∪ insert k K) \ C = insert k ((A ∪ K) \ C) := by
    rw [union_insert, insert_sdiff_of_notMem _ hkC]
  have e1 : (cross A {k} : ℤ) + cross K {k} = cross C {k} + cross ((A ∪ K) \ C) {k} := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← cross_union_left hKA.symm,
      ← cross_union_left disjoint_sdiff, union_sdiff_of_subset hCK]
  have e2 : (cross K {k} : ℤ) + cross (B \ K) {k} = cross B {k} := by
    rw [← Nat.cast_add, ← cross_union_left disjoint_sdiff, union_sdiff_of_subset hKB]
  have e3 : (cross {k} K : ℤ) + cross {k} (B \ K) = cross {k} B := by
    rw [← Nat.cast_add, ← cross_union_right {k} disjoint_sdiff, union_sdiff_of_subset hKB]
  rw [ladderExponent, ladderExponent, hR, hU, cross_insert_right_cast _ hkK,
    cross_insert_right_cast _ hkK, cross_erase_left hkR, cross_erase_left hkR,
    cross_insert_left_cast hkU, cross_insert_left_cast hkU, cross_erase_right hkR,
    cross_erase_right hkR, cross_self_singleton]
  push_cast
  linarith

/-- A coefficient of a crossing is zero when a letter may be on the lower rung or not, at the cost
of one power of the parameter. -/
theorem sum_lowerRungs_eq_zero {k : I} (hkB : k ∈ B) (hkA : k ∉ A) (hkC : k ∉ C) {ε : ℤ}
    (hε : Odd ε) (h : (cross C {k} - cross B {k} + (cross {k} B - cross {k} C) : ℤ) = ε) :
    ∑ K ∈ lowerRungs A B C E, signPow v (ε * (B \ K).card) *
      ((v ^ ladderExponent A B C K : Rˣ) : R) = 0 := by
  have key : ∀ K ∈ lowerRungs A B C E, k ∉ K →
      signPow v (ε * (B \ K).card) * ((v ^ ladderExponent A B C K : Rˣ) : R) +
        signPow v (ε * (B \ insert k K).card) *
          ((v ^ ladderExponent A B C (insert k K) : Rˣ) : R) = 0 := by
    intro K hK hkK
    have hkR : k ∈ B \ K := mem_sdiff.2 ⟨hkB, hkK⟩
    have hs : signPow v ε = -((v ^ ε : Rˣ) : R) := by
      rw [signPow, hε.neg_zpow, Units.val_neg]
    rw [ladderExponent_insert hK hkB hkA hkC hkK, h, sdiff_insert, ← card_erase_add_one hkR,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one, signPow_add, hs, zpow_add, Units.val_mul]
    ring
  refine sum_involution (fun K _ => if k ∈ K then K.erase k else insert k K) ?_ ?_ ?_ ?_
  · intro K hK
    split_ifs with hk
    · have hK' := hK
      rw [← insert_erase hk, insert_mem_lowerRungs hkB hkA hkC] at hK'
      have := key _ hK' (notMem_erase k K)
      rwa [insert_erase hk, add_comm] at this
    · exact key K hK hk
  · intro K hK _
    split_ifs with hk
    · exact fun h => notMem_erase k K (h.symm ▸ hk)
    · exact fun h => hk (h ▸ mem_insert_self k K)
  · intro K hK
    split_ifs with hk
    · rwa [← insert_erase hk, insert_mem_lowerRungs hkB hkA hkC] at hK
    · exact (insert_mem_lowerRungs hkB hkA hkC).2 hK
  · intro K hK
    by_cases hk : k ∈ K
    · simp [hk, insert_erase hk]
    · simp [hk, erase_insert hk]

/-- Only one ladder exchanges the letters of the two strands. -/
theorem lowerRungs_self (A B E : Finset I) :
    lowerRungs A B B E = if E = A then {B \ A} else ∅ := by
  have h : ∀ K ⊆ B \ A, B ⊆ A ∪ K → K = B \ A := fun K hK h =>
    hK.antisymm fun x hx => (mem_union.1 (h (mem_sdiff.1 hx).1)).resolve_left (mem_sdiff.1 hx).2
  have hU : (A ∪ B \ A) \ B = A \ B := by rw [union_sdiff_self_eq_union, union_sdiff_right]
  have hR : B \ (B \ A) = A ∩ B := by rw [sdiff_sdiff_right_self, inf_eq_inter, inter_comm]
  have hd : Disjoint (A \ B) (A ∩ B) := disjoint_sdiff_inter A B
  have hE : A \ B ∪ A ∩ B = A := sdiff_union_inter A B
  ext K
  simp only [lowerRungs, mem_filter, mem_powerset]
  constructor
  · rintro ⟨hK, hB, -, rfl⟩
    obtain rfl := h K hK hB
    rw [hU, hR, hE, if_pos rfl, mem_singleton]
  · intro hK
    split_ifs at hK with hEA
    · obtain rfl := mem_singleton.1 hK
      rw [hU, hR, hE]
      exact ⟨subset_rfl, by rw [union_sdiff_self_eq_union]; exact subset_union_right, hd,
        hEA.symm⟩
    · exact absurd hK (notMem_empty _)

/-- Every pair of letters of two sets crosses in one of the two directions or consists of equal
letters. -/
theorem cross_add_cross_add_card_inter (A B : Finset I) :
    cross A B + cross B A + (A ∩ B).card = A.card * B.card := by
  have h (A B : Finset I) : cross A B = ∑ x ∈ A, ∑ y ∈ B, if x < y then 1 else 0 := by
    rw [cross, card_filter, sum_product]
  have hi : (A ∩ B).card = ∑ x ∈ A, ∑ y ∈ B, if x = y then 1 else 0 := by
    simp only [sum_ite_eq]
    rw [← card_filter, filter_mem_eq_inter]
  rw [h, h B A, sum_comm (s := B), hi, ← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones A,
    sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, one_mul, card_eq_sum_ones]
  refine sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy x y with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

/-- A crossing exchanges two wedges, up to a power of the parameter, if for every other set of
letters at the upper left some letter may be on the lower rung or not. -/
theorem crossing_bas {ε : ℤ} (hε : Odd ε) (h : ∀ C, C.card = B.card → A ∩ B ⊆ C → C ⊆ A ∪ B →
      (B \ C).Nonempty → ∃ k ∈ B \ C,
        (cross C {k} - cross B {k} + (cross {k} B - cross {k} C) : ℤ) = ε) :
    crossing v ε A.card B.card (bas A ⊗ₜ bas B) =
      ((-1 : R) ^ (A.card * B.card) * ((v ^ (ε * (A ∩ B).card) : Rˣ) : R)) •
        bas B ⊗ₜ[R] bas A := by
  refine coord_ext fun C E => ?_
  rw [map_smul, coord_tmul, bas_apply, bas_apply]
  by_cases hC : C.card = B.card
  swap
  · rw [coord_crossing_of_ne v ε hC, if_neg (fun h : B = C => hC (h ▸ rfl)), zero_mul, smul_zero]
  rw [coord_crossing v ε hC]
  by_cases hCB : B = C
  · subst hCB
    rw [lowerRungs_self, if_pos rfl, one_mul]
    by_cases hE : A = E
    · subst hE
      have h0 : ladderExponent A B B (B \ A) = 0 := by
        have h1 : cross (A \ B) (B \ A) + cross (A ∩ B) (B \ A) = cross A (B \ A) := by
          rw [← cross_union_left (disjoint_sdiff_inter A B), sdiff_union_inter]
        have h2 : cross (A \ B) (B \ A) + cross (A \ B) (A ∩ B) = cross (A \ B) B := by
          rw [← cross_union_right _ (inter_comm A B ▸ disjoint_sdiff_inter B A), inter_comm A B,
            sdiff_union_inter]
        rw [ladderExponent, sdiff_sdiff_right_self, inf_eq_inter, inter_comm B A,
          union_sdiff_self_eq_union, union_sdiff_right, ← h1, ← h2]
        push_cast
        ring
      have hs : signPow v (ε * (A ∩ B).card) =
          (-1) ^ (A ∩ B).card * ((v ^ (ε * (A ∩ B).card) : Rˣ) : R) := by
        rw [signPow, zpow_mul, hε.neg_zpow, zpow_natCast, zpow_mul, zpow_natCast,
          Units.val_pow_eq_pow_val, Units.val_neg, neg_pow, Units.val_pow_eq_pow_val]
      rw [if_pos rfl, if_pos rfl, sum_singleton, h0, zpow_zero, Units.val_one, mul_one,
        sdiff_sdiff_right_self, inf_eq_inter, inter_comm B A, hs, smul_eq_mul, mul_one,
        ← mul_assoc, ← pow_add, cross_add_cross_add_card_inter]
    · rw [if_neg hE, if_neg (Ne.symm hE), sum_empty, mul_zero, smul_zero]
  · rw [if_neg hCB, zero_mul, smul_zero]
    convert mul_zero _
    rcases (lowerRungs A B C E).eq_empty_or_nonempty with h0 | ⟨K, hK⟩
    · rw [h0, sum_empty]
    obtain ⟨hKB, hCK, hd, -⟩ := mem_filter.1 hK
    obtain ⟨hKB, hKA⟩ := subset_sdiff.1 (mem_powerset.1 hKB)
    have hAB : A ∩ B ⊆ C := fun x hx => by
      obtain ⟨hxA, hxB⟩ := mem_inter.1 hx
      by_contra hxC
      exact disjoint_left.1 hd (mem_sdiff.2 ⟨mem_union_left _ hxA, hxC⟩)
        (mem_sdiff.2 ⟨hxB, fun hxK => disjoint_left.1 hKA hxK hxA⟩)
    obtain ⟨k, hk, he⟩ := h C hC hAB (hCK.trans (union_subset_union_right hKB))
      (sdiff_nonempty.2 fun hBC => hCB (eq_of_subset_of_card_le hBC hC.le))
    obtain ⟨hkB, hkC⟩ := mem_sdiff.1 hk
    exact sum_lowerRungs_eq_zero v hkB (fun hkA => hkC (hAB (mem_inter.2 ⟨hkA, hkB⟩))) hkC hε he

/-- **A positive crossing at a wedge of the first letters.**  If `A` contains with every letter all
smaller ones, the crossing sends `x_A ⊗ x_B` to a multiple of `x_B ⊗ x_A`. -/
theorem crossing_initial (hA : ∀ x ∈ A, ∀ y, y < x → y ∈ A) (B : Finset I) :
    crossing v 1 A.card B.card (bas A ⊗ₜ bas B) =
      ((-1 : R) ^ (A.card * B.card) * ((v ^ ((A ∩ B).card : ℤ) : Rˣ) : R)) •
        bas B ⊗ₜ[R] bas A := by
  rw [crossing_bas v odd_one fun C hC hAB hCAB hW => ?_, one_mul]
  refine ⟨_, max'_mem _ hW, ?_⟩
  have hmax : ∀ x ∈ B, x ∉ C → x ≤ max' _ hW := fun x h h' => le_max' _ _ (mem_sdiff.2 ⟨h, h'⟩)
  obtain ⟨hkB, hkC⟩ := mem_sdiff.1 (max'_mem _ hW)
  generalize max' _ hW = k at hkB hkC hmax
  have h : cross {k} B = cross {k} C := by
    rw [cross_singleton_left, cross_singleton_left]
    congr 1
    ext x
    simp only [mem_filter]
    refine ⟨fun h => ⟨by_contra fun h' => (hmax x h.1 h').not_gt h.2, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    exact (mem_union.1 (hCAB h.1)).resolve_left fun hx =>
      hkC (hAB (mem_inter.2 ⟨hA x hx k h.2, hkB⟩))
  have h1 := cross_add_cross_singleton hkB
  have h2 := cross_add_cross_singleton' hkC
  omega

/-- **A negative crossing at a wedge of the first letters.**  If `B` contains with every letter all
smaller ones, the crossing sends `x_A ⊗ x_B` to a multiple of `x_B ⊗ x_A`. -/
theorem crossing_neg_initial (A : Finset I) (hB : ∀ x ∈ B, ∀ y, y < x → y ∈ B) :
    crossing v (-1) A.card B.card (bas A ⊗ₜ bas B) =
      ((-1 : R) ^ (A.card * B.card) * ((v ^ (-(A ∩ B).card : ℤ) : Rˣ) : R)) •
        bas B ⊗ₜ[R] bas A := by
  rw [crossing_bas v (odd_neg.2 odd_one) fun C hC hAB hCAB hW => ?_, neg_one_mul]
  refine ⟨_, min'_mem _ hW, ?_⟩
  have hmin : ∀ x ∈ B, x ∉ C → min' _ hW ≤ x := fun x h h' => min'_le _ _ (mem_sdiff.2 ⟨h, h'⟩)
  obtain ⟨hkB, hkC⟩ := mem_sdiff.1 (min'_mem _ hW)
  generalize min' _ hW = k at hkB hkC hmin
  have h : cross B {k} = cross C {k} := by
    rw [cross_singleton_right, cross_singleton_right]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨by_contra fun h' => (hmin x h.1 h').not_gt h.2, h.2⟩,
      fun h => ⟨hB k hkB x h.2, h.2⟩⟩
  have h1 := cross_add_cross_singleton hkB
  have h2 := cross_add_cross_singleton' hkC
  omega

end QuantumGroup.ExteriorWebs
