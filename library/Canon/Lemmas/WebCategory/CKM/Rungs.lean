/-
The relations of strands labelled one that follow from the square switches.
-/
import Canon.Lemmas.WebCategory.CKM.Powers

/-!
# Strands labelled one and the square switch

With `u` the split after the merge of two strands `1⁺` and `A k` the split after the merge of
`k` of them:

* `Skein.CKM.mergeSplit_recursion`: `A k u A k = [k - 1]! (A (k + 1) + [k - 1] A k)`, where
  `A (k + 1) = 0` for `k = n`.
* `Skein.CKM.mergeSplit_braid`: `u₁ u₂ u₁ - u₁ = u₂ u₁ u₂ - u₂`.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K]

variable (n K) in
/-- The split after the merge of two strands labelled one. -/
def mergeSplit : (signature n).Diagram K := mergeWeb K 1 1 * splitWeb K 1 1

variable (n K) in
/-- The split after the merge of `k` strands labelled one. -/
def mergeSplitOnes (k : ℕ) : (signature n).Diagram K := mergeOnes n K k * splitOnes n K k

/-- A merge out of range is zero. -/
theorem mergeWeb_of_lt {a b : ℕ} (h : n < a + b) : mergeWeb (n := n) K a b = 0 := if_pos h

/-- A merge with nothing on the right. -/
theorem mergeWeb_zero_right {a : ℕ} (h : a ≤ n) : mergeWeb (n := n) K a 0 = 1 := by
  simp [mergeWeb, show ¬ n < a by omega]

/-- A merge with nothing on the left. -/
theorem mergeWeb_zero_left {b : ℕ} (h : b ≤ n) : mergeWeb (n := n) K 0 b = 1 := by
  simp [mergeWeb, show ¬ n < b by omega]

/-- A split with nothing on the right. -/
theorem splitWeb_zero_right {a : ℕ} (h : a ≤ n) : splitWeb (n := n) K a 0 = 1 := by
  simp [splitWeb, show ¬ n < a by omega]

/-- A split with nothing on the left. -/
theorem splitWeb_zero_left {b : ℕ} (h : b ≤ n) : splitWeb (n := n) K 0 b = 1 := by
  simp [splitWeb, show ¬ n < b by omega]

/-- The boundary words of the split after the merge of two strands. -/
theorem mergeSplit_mem (hn : 1 < n) : mergeSplit n K ∈ webSpan K (ones hn 2) (ones hn 2) := by
  have hx : ones hn 2 = strand n 1 ++ strand n 1 := by rw [ones_add hn 1 1, ones_one]
  rw [hx]
  exact mul_mem_cells (mergeWeb_mem 1 1) (splitWeb_mem 1 1)

/-- The boundary words of the split after the merge of `k` strands. -/
theorem mergeSplitOnes_mem (hn : 1 < n) (k : ℕ) :
    mergeSplitOnes n K k ∈ webSpan K (ones hn k) (ones hn k) :=
  mul_mem_cells (mergeOnes_mem hn k) (splitOnes_mem hn k)

/-- Merging two strands. -/
theorem mergeSplitOnes_two (hn : 1 < n) : mergeSplitOnes n K 2 = mergeSplit n K := by
  simp [mergeSplitOnes, mergeSplit, mergeOnes, splitOnes, mergeWeb_zero_left hn.le,
    splitWeb_zero_left hn.le]

variable (v : Kˣ)

/-- The coefficient of the unchanged term. -/
theorem qBinomialInt_zero (m : ℤ) : qBinomialInt v m 0 = 1 := by
  rw [qBinomialInt]; split_ifs <;> simp [qBinomial_zero_right]

/-- The coefficient of the identity in a thin square switch. -/
theorem qBinomialInt_one (k : ℕ) : qBinomialInt v (k : ℤ) 1 = qInt v (k : ℤ) := by
  rw [qBinomialInt, if_pos (by omega), qBinomial_one_right, Int.toNat_natCast]

/-- The coefficient of the identity in the mirrored thin square switch. -/
theorem qBinomialInt_neg_one_one : qBinomialInt v (-1) 1 = -1 := by
  simp [qBinomialInt]

/-- The thin square switch with one strand labelled one on the right. -/
theorem thinSwitch {j : ℕ} (hn : 1 < n) (hk : j + 1 ≤ n) :
    DiagEq (relations n v) (strand n (j + 1) ++ strand n 1) (strand n (j + 1) ++ strand n 1)
      (whisk K [] (strand n 1) (splitWeb K j 1) * whisk K (strand n j) [] (mergeSplit n K) *
        whisk K [] (strand n 1) (mergeWeb K j 1))
      (mergeWeb K (j + 1) 1 * splitWeb K (j + 1) 1 + qInt v (j : ℤ) • 1) := by
  have hbase := baseRelation.squareSwitch (v := v) (j + 1) 1 1 1 (j + 1) 1 hk hn.le hk hn.le
    rfl rfl
  have eF : rungF (n := n) K 1 (j + 1) 1 =
      whisk K [] (strand n 1) (splitWeb K j 1) * whisk K (strand n j) [] (mergeWeb K 1 1) := by
    rw [rungF, if_neg (by omega)]
    simp
  have eE : rungE (n := n) K 1 (j + 1 - 1) (1 + 1) =
      whisk K (strand n j) [] (splitWeb K 1 1) * whisk K [] (strand n 1) (mergeWeb K j 1) := by
    rw [rungE, if_neg (by omega)]
    simp
  have e0 : rungE (n := n) K (1 - 0) (j + 1) 1 * rungF K (1 - 0) (j + 1 + (1 - 0)) (1 - (1 - 0)) =
      mergeWeb K (j + 1) 1 * splitWeb K (j + 1) 1 := by
    rcases Nat.lt_or_ge n (j + 1 + 1) with h | h
    · rw [rungE, if_pos (by omega), zero_mul, mergeWeb_of_lt h, zero_mul]
    · rw [rungE, if_neg (by omega), rungF, if_neg (by omega)]
      simp [splitWeb_zero_right hn.le, mergeWeb_zero_right hn.le, strand_zero]
  have e1 : rungE (n := n) K (1 - 1) (j + 1) 1 * rungF K (1 - 1) (j + 1 + (1 - 1)) (1 - (1 - 1)) =
      1 := by
    rw [rungE, if_neg (by omega), rungF, if_neg (by omega)]
    simp [splitWeb_zero_left hn.le, mergeWeb_zero_right hk, splitWeb_zero_right hk,
      mergeWeb_zero_left hn.le]
  have hc : ((j + 1 : ℕ) : ℤ) - (1 : ℕ) + (1 : ℕ) - (1 : ℕ) = (j : ℤ) := by push_cast; ring
  rw [hc, show min 1 1 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, e0, e1, eF,
    eE, qBinomialInt_zero, qBinomialInt_one, one_smul] at hbase
  have hlhs : whisk K [] (strand n 1) (splitWeb K j 1) *
      whisk K (strand n j) [] (mergeWeb K 1 1) * (whisk K (strand n j) [] (splitWeb K 1 1) *
        whisk K [] (strand n 1) (mergeWeb K j 1)) ∈
      webSpan K (strand n (j + 1) ++ strand n 1) (strand n (j + 1) ++ strand n 1) := by
    refine mul_mem_cells (y := strand n j ++ strand n (1 + 1))
      (mul_mem_cells (y := strand n j ++ strand n 1 ++ strand n 1) ?_ ?_)
      (mul_mem_cells (y := strand n j ++ strand n 1 ++ strand n 1) ?_ ?_)
    · exact whisk_mem _ _ (splitWeb_mem j 1) rfl rfl
    · exact whisk_mem _ _ (mergeWeb_mem 1 1) (by simp) (by simp)
    · exact whisk_mem _ _ (splitWeb_mem 1 1) (by simp) (by simp)
    · exact whisk_mem _ _ (mergeWeb_mem j 1) rfl rfl
  have hrhs : mergeWeb (n := n) K (j + 1) 1 * splitWeb K (j + 1) 1 + qInt v (j : ℤ) • 1 ∈
      webSpan K (strand n (j + 1) ++ strand n 1) (strand n (j + 1) ++ strand n 1) :=
    add_mem (mul_mem_cells (mergeWeb_mem _ 1) (splitWeb_mem _ 1))
      (Submodule.smul_mem _ _ (one_mem_webSpan rfl))
  have e := baseRelation_diagEq v hbase hlhs hrhs
  refine (DiagEq.of_eq ?_ ?_).trans e
  · refine mul_mem_cells (y := strand n j ++ strand n 1 ++ strand n 1)
      (mul_mem_cells (y := strand n j ++ strand n 1 ++ strand n 1) ?_ ?_) ?_
    · exact whisk_mem _ _ (splitWeb_mem j 1) rfl rfl
    · refine whisk_mem _ _ (mergeSplit_mem hn) ?_ ?_ <;>
        (rw [ones_add hn 1 1, ones_one]; simp)
    · exact whisk_mem _ _ (mergeWeb_mem j 1) rfl rfl
  · simp [mergeSplit, map_mul, mul_assoc]

/-- The recursion for the split after the merge of strands labelled one. -/
theorem mergeSplit_recursion {j : ℕ} (hn : 1 < n) (hk : j + 1 ≤ n) :
    DiagEq (relations n v) (ones hn (j + 1 + 1)) (ones hn (j + 1 + 1))
      (whisk K [] (strand n 1) (mergeSplitOnes n K (j + 1)) *
        whisk K (ones hn j) [] (mergeSplit n K) *
        whisk K [] (strand n 1) (mergeSplitOnes n K (j + 1)))
      (qFactorial v j • (mergeSplitOnes n K (j + 1 + 1) +
        qInt v (j : ℤ) • whisk K [] (strand n 1) (mergeSplitOnes n K (j + 1)))) := by
  have h1 : ones hn 1 = strand n 1 := ones_one hn
  have h2 : ones hn 2 = strand n 1 ++ strand n 1 := by rw [ones_add hn 1 1, h1]
  have hx : [] ++ ones hn (j + 1) ++ strand n 1 = ones hn (j + 1 + 1) := by
    rw [ones_add hn (j + 1) 1, h1]; rfl
  have hy : ones hn j ++ ones hn 2 = ones hn (j + 1 + 1) := by rw [← ones_add]
  have hW (m : (signature n).Diagram K) (hm : m ∈ webSpan K (strand n (j + 1)) (ones hn (j + 1))) :
      whisk K [] (strand n 1) m ∈
        webSpan K (strand n (j + 1) ++ strand n 1) (ones hn (j + 1 + 1)) :=
    whisk_mem _ _ hm rfl hx
  have hM : whisk K [] (strand n 1) (mergeOnes n K (j + 1)) ∈
      webSpan K (ones hn (j + 1 + 1)) (strand n (j + 1) ++ strand n 1) :=
    whisk_mem _ _ (mergeOnes_mem hn _) hx rfl
  -- two strands pass the split
  have ex := (diagEq_exchange (rel := relations n v) (mergeSplit_mem (K := K) hn)
    (splitOnes_mem (K := K) hn j)).cast (by rw [h2]) hy
  have hS : splitWeb (n := n) K j 1 ∈ webSpan K (strand n (j + 1)) (strand n j ++ strand n 1) :=
    splitWeb_mem j 1
  have hS' : whisk K [] (strand n 1) (splitWeb (n := n) K j 1) ∈
      webSpan K (strand n (j + 1) ++ strand n 1) (strand n j ++ (strand n 1 ++ strand n 1)) :=
    whisk_mem _ _ hS rfl (by simp)
  have a1 := ((DiagEq.refl (rel := relations n v) hS').mul ex).mul
    (DiagEq.refl (rel := relations n v) hM)
  have hfac := ((splitOnes_mergeOnes v hn j (by omega)).whisk [] (strand n 1 ++ strand n 1)).cast
    rfl rfl
  have hMw : whisk K [] (strand n 1) (mergeWeb (n := n) K j 1) ∈
      webSpan K (strand n j ++ (strand n 1 ++ strand n 1)) (strand n (j + 1) ++ strand n 1) :=
    whisk_mem _ _ (mergeWeb_mem j 1) (by simp) rfl
  have hu : whisk K (strand n j) [] (mergeSplit n K) ∈
      webSpan K (strand n j ++ (strand n 1 ++ strand n 1))
        (strand n j ++ (strand n 1 ++ strand n 1)) :=
    whisk_mem _ _ (mergeSplit_mem hn) (by rw [h2]; simp) (by rw [h2]; simp)
  have a2 := (DiagEq.refl (rel := relations n v) (mul_mem_cells hS' hu)).mul
    (hfac.mul (DiagEq.refl (rel := relations n v) hMw))
  -- the inner part is the square switch
  have inner : DiagEq (relations n v) (strand n (j + 1) ++ strand n 1)
      (strand n (j + 1) ++ strand n 1)
      (whisk K [] (strand n 1) (splitOnes n K (j + 1)) *
        whisk K (ones hn j) [] (mergeSplit n K) *
        whisk K [] (strand n 1) (mergeOnes n K (j + 1)))
      (qFactorial v j • (mergeWeb K (j + 1) 1 * splitWeb K (j + 1) 1 + qInt v (j : ℤ) • 1)) := by
    have a3 := (thinSwitch v hn hk (K := K)).smul (qFactorial v j)
    refine (DiagEq.of_eq ?_ ?_).trans (a1.trans ((DiagEq.of_eq a1.mem_right ?_).trans
      (a2.trans ((DiagEq.of_eq a2.mem_right ?_).trans a3))))
    · refine mul_mem_cells (mul_mem_cells (hW _ (splitOnes_mem hn _)) ?_) hM
      exact whisk_mem _ _ (mergeSplit_mem hn) (by rw [List.append_nil]; exact hy)
        (by rw [List.append_nil]; exact hy)
    · simp [splitOnes, map_mul, whisk_whisk, h2, mul_assoc]
    · simp [mergeOnes, map_mul, whisk_whisk, h2, mul_assoc]
    · simp [map_smul, mul_assoc]
  have hS2 := hW _ (splitOnes_mem (K := K) hn (j + 1))
  have b1 := ((DiagEq.refl (rel := relations n v) hM).mul inner).mul
    (DiagEq.refl (rel := relations n v) hS2)
  refine (DiagEq.of_eq ?_ ?_).trans (b1.trans (DiagEq.of_eq b1.mem_right ?_))
  · have hA : whisk K [] (strand n 1) (mergeSplitOnes n K (j + 1)) ∈
        webSpan K (ones hn (j + 1 + 1)) (ones hn (j + 1 + 1)) :=
      whisk_mem _ _ (mergeSplitOnes_mem hn _) hx hx
    refine mul_mem_cells (mul_mem_cells hA ?_) hA
    exact whisk_mem _ _ (mergeSplit_mem hn) (by rw [List.append_nil]; exact hy)
      (by rw [List.append_nil]; exact hy)
  · simp [mergeSplitOnes, map_mul, mul_assoc]
  · simp [mergeSplitOnes, mergeOnes, splitOnes, mul_add, add_mul, mul_assoc]

/-- The thin square switch with a strand labelled one on the left of one labelled two. -/
theorem thinSwitch' (hn : 1 < n) :
    DiagEq (relations n v) (strand n 1 ++ strand n 2) (strand n 1 ++ strand n 2)
      (whisk K (strand n 1) [] (splitWeb K 1 1) * whisk K [] (strand n 1) (mergeSplit n K) *
        whisk K (strand n 1) [] (mergeWeb K 1 1))
      (mergeWeb K 1 2 * splitWeb K 1 2 + 1) := by
  have hbase := baseRelation.squareSwitch (v := v) 1 2 1 1 1 2 hn.le hn hn.le hn rfl rfl
  have eE : rungE (n := n) K (1 - 0) 1 2 * rungF K (1 - 0) (1 + (1 - 0)) (2 - (1 - 0)) =
      whisk K (strand n 1) [] (splitWeb K 1 1) * whisk K [] (strand n 1) (mergeWeb K 1 1) *
        (whisk K [] (strand n 1) (splitWeb K 1 1) * whisk K (strand n 1) [] (mergeWeb K 1 1)) := by
    rw [rungE, if_neg (by omega), rungF, if_neg (by omega)]
  have eF : rungF (n := n) K 1 1 2 * rungE K 1 (1 - 1) (2 + 1) =
      mergeWeb K 1 2 * splitWeb K 1 2 := by
    rcases Nat.lt_or_ge n 3 with h | h
    · rw [rungF, if_pos (by omega), zero_mul, mergeWeb_of_lt (by omega), zero_mul]
    · rw [rungF, if_neg (by omega), rungE, if_neg (by omega)]
      simp [splitWeb_zero_left hn.le, mergeWeb_zero_left hn.le, strand_zero]
  have e1 : rungE (n := n) K (1 - 1) 1 2 * rungF K (1 - 1) (1 + (1 - 1)) (2 - (1 - 1)) = 1 := by
    rw [rungE, if_neg (by omega), rungF, if_neg (by omega)]
    simp [splitWeb_zero_left (show 2 ≤ n from hn), mergeWeb_zero_right hn.le,
      splitWeb_zero_right hn.le, mergeWeb_zero_left (show 2 ≤ n from hn)]
  have hc : ((1 : ℕ) : ℤ) - (2 : ℕ) + (1 : ℕ) - (1 : ℕ) = -1 := by norm_num
  rw [hc, show min 1 1 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, eE, eF, e1,
    qBinomialInt_zero, qBinomialInt_neg_one_one, one_smul, neg_one_smul] at hbase
  have ha : mergeWeb (n := n) K 1 2 * splitWeb K 1 2 ∈
      webSpan K (strand n 1 ++ strand n 2) (strand n 1 ++ strand n 2) :=
    mul_mem_cells (mergeWeb_mem 1 2) (splitWeb_mem 1 2)
  have hone : (1 : (signature n).Diagram K) ∈
      webSpan K (strand n 1 ++ strand n 2) (strand n 1 ++ strand n 2) := one_mem_webSpan rfl
  have hl : whisk K (strand n 1) [] (splitWeb K 1 1) * whisk K [] (strand n 1) (mergeWeb K 1 1) *
      (whisk K [] (strand n 1) (splitWeb K 1 1) * whisk K (strand n 1) [] (mergeWeb K 1 1)) ∈
      webSpan K (strand n 1 ++ strand n 2) (strand n 1 ++ strand n 2) := by
    refine mul_mem_cells (y := strand n (1 + 1) ++ strand n 1)
      (mul_mem_cells (y := strand n 1 ++ strand n 1 ++ strand n 1) ?_ ?_)
      (mul_mem_cells (y := strand n 1 ++ strand n 1 ++ strand n 1) ?_ ?_)
    · exact whisk_mem _ _ (splitWeb_mem 1 1) (by simp) (by simp)
    · exact whisk_mem _ _ (mergeWeb_mem 1 1) rfl rfl
    · exact whisk_mem _ _ (splitWeb_mem 1 1) rfl rfl
    · exact whisk_mem _ _ (mergeWeb_mem 1 1) (by simp) (by simp)
  have e := (baseRelation_diagEq v hbase ha (add_mem hl (neg_mem hone))).symm.add
    (DiagEq.refl (rel := relations n v) hone)
  refine (DiagEq.of_eq ?_ ?_).trans e
  · refine mul_mem_cells (y := strand n 1 ++ strand n 1 ++ strand n 1)
      (mul_mem_cells (y := strand n 1 ++ strand n 1 ++ strand n 1) ?_ ?_) ?_
    · exact whisk_mem _ _ (splitWeb_mem 1 1) (by simp) (by simp)
    · refine whisk_mem _ _ (mergeSplit_mem hn) ?_ ?_ <;>
        (rw [ones_add hn 1 1, ones_one]; simp)
    · exact whisk_mem _ _ (mergeWeb_mem 1 1) (by simp) (by simp)
  · simp [mergeSplit, map_mul, mul_assoc]

/-- The relation of Hecke type on three strands labelled one. -/
theorem mergeSplit_braid (hn : 1 < n) :
    DiagEq (relations n v) (ones hn 3) (ones hn 3)
      (whisk K [] (strand n 1) (mergeSplit n K) * whisk K (strand n 1) [] (mergeSplit n K) *
          whisk K [] (strand n 1) (mergeSplit n K) - whisk K [] (strand n 1) (mergeSplit n K))
      (whisk K (strand n 1) [] (mergeSplit n K) * whisk K [] (strand n 1) (mergeSplit n K) *
          whisk K (strand n 1) [] (mergeSplit n K) - whisk K (strand n 1) [] (mergeSplit n K)) := by
  have h1 : ones hn 1 = strand n 1 := ones_one hn
  have h3 : ones hn 3 = strand n 1 ++ strand n 1 ++ strand n 1 := by
    rw [ones_add hn 2 1, ones_add hn 1 1, h1]
  have hu1 : whisk K [] (strand n 1) (mergeSplit n K) ∈ webSpan K (ones hn 3) (ones hn 3) :=
    whisk_mem _ _ (mergeSplit_mem hn) (by rw [h3, ones_add hn 1 1, h1]; simp)
      (by rw [h3, ones_add hn 1 1, h1]; simp)
  have hu2 : whisk K (strand n 1) [] (mergeSplit n K) ∈ webSpan K (ones hn 3) (ones hn 3) :=
    whisk_mem _ _ (mergeSplit_mem hn) (by rw [h3, ones_add hn 1 1, h1]; simp)
      (by rw [h3, ones_add hn 1 1, h1]; simp)
  -- the left side
  have l := mergeSplit_recursion (j := 1) v hn hn (K := K)
  rw [mergeSplitOnes_two hn, h1, show qFactorial v 1 = 1 by simp [qFactorial_succ, qFactorial_zero],
    Nat.cast_one, qInt_one, one_smul, one_smul] at l
  have l' := l.sub (DiagEq.refl (rel := relations n v) hu1)
  rw [add_sub_cancel_right] at l'
  -- the right side
  have hM : whisk K (strand n 1) [] (mergeWeb (n := n) K 1 1) ∈
      webSpan K (ones hn 3) (strand n 1 ++ strand n 2) :=
    whisk_mem _ _ (mergeWeb_mem 1 1) (by rw [h3]; simp) (by simp)
  have hS : whisk K (strand n 1) [] (splitWeb (n := n) K 1 1) ∈
      webSpan K (strand n 1 ++ strand n 2) (ones hn 3) :=
    whisk_mem _ _ (splitWeb_mem 1 1) (by simp) (by rw [h3]; simp)
  have r := ((DiagEq.refl (rel := relations n v) hM).mul (thinSwitch' v hn)).mul
    (DiagEq.refl (rel := relations n v) hS)
  have r' := ((DiagEq.of_eq (mul_mem_cells (mul_mem_cells hu2 hu1) hu2)
    (by simp [mergeSplit, map_mul, mul_assoc])).trans r).sub
    (DiagEq.refl (rel := relations n v) hu2)
  refine l'.trans (DiagEq.trans ?_ r'.symm)
  rcases Nat.lt_or_ge n 3 with h | h
  · refine DiagEq.of_eq (mergeSplitOnes_mem hn 3) ?_
    simp [mergeSplitOnes, mergeOnes, mergeSplit, mergeWeb_of_lt (show n < 1 + 2 by omega),
      mergeWeb_of_lt (show n < 2 + 1 by omega)]
  · have ea := (mergeAssoc_diagEq v (K := K) (a := 1) (b := 1) (c := 1) h).cast h3.symm rfl
    have es := (splitAssoc_diagEq v (K := K) (a := 1) (b := 1) (c := 1) h).cast rfl h3.symm
    have e := ea.mul es
    refine (DiagEq.of_eq (mergeSplitOnes_mem hn 3) ?_).trans (e.trans (DiagEq.of_eq e.mem_right ?_))
    · simp [mergeSplitOnes, mergeOnes, splitOnes, mergeWeb_zero_left hn.le,
        splitWeb_zero_left hn.le]
    · simp [mergeSplit, map_mul, mul_add, add_mul, mul_assoc]

end Skein.CKM
