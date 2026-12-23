import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.Lemmas.Subfactor.Chirality.JonesDimensionUpper

/-!
# The closed walks at the end of the long arm of a fork

In a tree with arms of `p`, `q`, `r` edges at one vertex, pointed at the end of the first, the
closed walks of length `2 j` are counted by the Catalan numbers for `j ≤ p`; there is one more for
`j = p + 1`, and `2 (p + 1)` more, and one for each of the other arms with two edges, for
`j = p + 2`. These are the dimensions in `LambdaLattice.HasCriticalDims`.

## Main results

* `Subfactor.walkCount_threeArm_eq_catalan`, `Subfactor.walkCount_threeArm_fork`,
  `Subfactor.walkCount_threeArm_fork_succ`.
-/

open PointedGraph Finset

namespace Subfactor

variable {p q r : ℕ}

/-- The walks on the half-line are the ballot numbers. -/
theorem stemWalk_eq_ballot : ∀ j i, stemWalk j i = LambdaLattice.ballot j i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | j + 1, 0 => by rw [stemWalk, LambdaLattice.ballot, stemWalk_eq_ballot]
  | j + 1, i + 1 => by
    rw [stemWalk, LambdaLattice.ballot, stemWalk_eq_ballot, stemWalk_eq_ballot]

/-- The closed walks on the half-line are counted by the Catalan numbers. -/
theorem stemClosed_eq_catalan (j : ℕ) : stemClosed j = catalan j := by
  rw [stemClosed, ← LambdaLattice.sum_sq_ballot]
  exact sum_congr rfl fun i _ => by rw [stemWalk_eq_ballot]

/-- Up to the branch the counts are Catalan numbers. -/
theorem walkCount_threeArm_eq_catalan {j : ℕ} (hj : j ≤ p) :
    (threeArmTree p q r).walkCount (2 * j) (threeArmTree p q r).base = catalan j := by
  rw [walkCount_threeArm_two_mul hj, stemClosed_eq_catalan]

/-- One more at the fork. -/
theorem walkCount_threeArm_fork (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (threeArmTree p q r).walkCount (2 * (p + 1)) (threeArmTree p q r).base =
      catalan (p + 1) + 1 := by
  rw [walkCount_threeArm_branch hq hr, stemClosed_eq_catalan]

/-- The walks that reach two steps beyond the branch. -/
theorem walkCount_threeArm_succ_succ (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (v : Fin (p + q + r + 1)) :
    (threeArmTree p q r).walkCount (p + 2) v =
      if v.val ≤ p then stemWalk (p + 2) v + (if v.val = p then 1 else 0)
      else if (v.val = p + 2 ∧ 2 ≤ q) ∨ (v.val = p + q + 2 ∧ 2 ≤ r) then 1 else 0 := by
  have h0 : stemWalk (p + 1) p = 0 := by
    rw [stemWalk_eq_ballot]
    exact LambdaLattice.ballot_eq_zero fun h => by
      have := Nat.even_iff.1 h.2; omega
  rw [walkCount_succ, finsum_eq_sum_of_fintype]
  simp only [walkCount_threeArm_step (le_refl p) (walkCount_threeArm_of_le le_rfl),
    threeArmTree_adj, stemWalk_self]
  rw [Fin.sum_univ_eq_sum_range (fun b => (if b ≤ p then stemWalk (p + 1) b
    else if ArmRel p q b p then 1 else 0) * if ArmRel p q v b then 1 else 0)]
  have hv := v.isLt
  generalize hi : v.val = i at hv ⊢
  have hmem : ∀ b, b < p + q + r + 1 → b ∈ range (p + q + r + 1) := fun b => mem_range.2
  rcases Nat.lt_trichotomy i p with hlt | rfl | hgt
  · rw [if_pos hlt.le, if_neg hlt.ne, add_zero]
    rcases i with _ | l
    · rw [sum_eq_single 1 (fun b _ hb => by
        rw [if_neg (show ¬ArmRel p q 0 b by unfold ArmRel; omega), mul_zero])
        (fun h => absurd (hmem 1 (by omega)) h)]
      rw [if_pos hp, if_pos (show ArmRel p q 0 1 by unfold ArmRel; omega), mul_one, stemWalk]
    · rw [sum_eq_add l (l + 2) (by omega) (fun b _ hb => by
        rw [if_neg (show ¬ArmRel p q (l + 1) b by unfold ArmRel; omega), mul_zero])
        (fun h => absurd (hmem l (by omega)) h) (fun h => absurd (hmem _ (by omega)) h)]
      rw [if_pos (show l ≤ p by omega), if_pos (show l + 2 ≤ p by omega),
        if_pos (show ArmRel p q (l + 1) l by unfold ArmRel; omega),
        if_pos (show ArmRel p q (l + 1) (l + 2) by unfold ArmRel; omega), mul_one, mul_one]
      rfl
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    rw [if_pos le_rfl, if_pos rfl, ← sum_subset
      (s₁ := ({l, l + 2, l + 1 + q + 1} : Finset ℕ)) (fun b hb => by
        simp only [Finset.mem_insert, mem_singleton] at hb; exact hmem b (by omega))
      (fun b _ hb => by
        simp only [Finset.mem_insert, mem_singleton] at hb
        rw [if_neg (show ¬ArmRel (l + 1) q (l + 1) b by unfold ArmRel; omega), mul_zero]),
      sum_insert (by simp; omega), sum_pair (by omega)]
    rw [if_pos (show l ≤ l + 1 by omega), if_neg (show ¬(l + 2 ≤ l + 1) by omega),
      if_neg (show ¬(l + 1 + q + 1 ≤ l + 1) by omega),
      if_pos (show ArmRel (l + 1) q (l + 1) l by unfold ArmRel; omega),
      if_pos (show ArmRel (l + 1) q (l + 2) (l + 1) by unfold ArmRel; omega),
      if_pos (show ArmRel (l + 1) q (l + 1) (l + 2) by unfold ArmRel; omega),
      if_pos (show ArmRel (l + 1) q (l + 1 + q + 1) (l + 1) by unfold ArmRel; omega),
      if_pos (show ArmRel (l + 1) q (l + 1) (l + 1 + q + 1) by unfold ArmRel; omega), mul_one,
      show stemWalk (l + 1 + 2) (l + 1) =
        stemWalk (l + 1 + 1) l + stemWalk (l + 1 + 1) (l + 1 + 1) from rfl, stemWalk_self]
    ring
  · rw [if_neg (by omega)]
    by_cases hc : (i = p + 2 ∧ 2 ≤ q) ∨ (i = p + q + 2 ∧ 2 ≤ r)
    · rw [if_pos hc]
      rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · rw [sum_eq_single (p + 1) (fun b _ hb => by
          split_ifs with a1 a2 a3
          all_goals first
            | exact mul_zero _
            | exact zero_mul _
            | (exfalso; unfold ArmRel at *; omega))
          (fun h => absurd (hmem _ (by omega)) h)]
        rw [if_neg (by omega), if_pos (show ArmRel p q (p + 1) p by unfold ArmRel; omega),
          if_pos (show ArmRel p q (p + 2) (p + 1) by unfold ArmRel; omega), mul_one]
      · rw [sum_eq_single (p + q + 1) (fun b _ hb => by
          split_ifs with a1 a2 a3
          all_goals first
            | exact mul_zero _
            | exact zero_mul _
            | (exfalso; unfold ArmRel at *; omega))
          (fun h => absurd (hmem _ (by omega)) h)]
        rw [if_neg (by omega), if_pos (show ArmRel p q (p + q + 1) p by unfold ArmRel; omega),
          if_pos (show ArmRel p q (p + q + 2) (p + q + 1) by unfold ArmRel; omega), mul_one]
    · rw [if_neg hc, sum_eq_zero fun b hb => ?_]
      rcases eq_or_ne b p with rfl | hbp
      · rw [if_pos le_rfl, h0, zero_mul]
      · split_ifs with a1 a2 a3
        all_goals first
          | exact mul_zero _
          | exact zero_mul _
          | (exfalso; unfold ArmRel at *; omega)

/-- **The level after the fork.** -/
theorem walkCount_threeArm_fork_succ (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (threeArmTree p q r).walkCount (2 * (p + 2)) (threeArmTree p q r).base =
      catalan (p + 2) + 2 * (p + 1) + ((if 2 ≤ q then 1 else 0) + (if 2 ≤ r then 1 else 0)) := by
  rw [walkCount_two_mul]
  simp only [walkCount_threeArm_succ_succ hp hq hr]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i ≤ p then stemWalk (p + 2) i +
      (if i = p then 1 else 0) else if (i = p + 2 ∧ 2 ≤ q) ∨ (i = p + q + 2 ∧ 2 ≤ r) then 1
      else 0) ^ 2), ← sum_range_add_sum_Ico _ (show p + 1 ≤ p + q + r + 1 by omega)]
  have hsucc : stemWalk (p + 2) p = p + 1 := by
    rw [stemWalk_eq_ballot, LambdaLattice.ballot_succ_pred]
  have hodd : stemWalk (p + 2) (p + 1) = 0 := by
    rw [stemWalk_eq_ballot]
    exact LambdaLattice.ballot_eq_zero fun h => by
      have := Nat.even_iff.1 h.2; omega
  have hcat : catalan (p + 2) = (∑ i ∈ range p, stemWalk (p + 2) i ^ 2) + (p + 1) ^ 2 + 1 := by
    rw [← stemClosed_eq_catalan, stemClosed, sum_range_succ, sum_range_succ, sum_range_succ,
      hsucc, hodd, stemWalk_self]
    ring
  have e1 : ∑ i ∈ range (p + 1), (if i ≤ p then stemWalk (p + 2) i +
      (if i = p then 1 else 0) else if (i = p + 2 ∧ 2 ≤ q) ∨ (i = p + q + 2 ∧ 2 ≤ r) then 1
      else 0) ^ 2 = (∑ i ∈ range p, stemWalk (p + 2) i ^ 2) + (p + 1 + 1) ^ 2 := by
    rw [sum_range_succ, if_pos le_rfl, if_pos rfl, hsucc]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [if_pos hi.le, if_neg hi.ne, add_zero]
  have e2 : ∑ i ∈ Ico (p + 1) (p + q + r + 1), (if i ≤ p then stemWalk (p + 2) i +
      (if i = p then 1 else 0) else if (i = p + 2 ∧ 2 ≤ q) ∨ (i = p + q + 2 ∧ 2 ≤ r) then 1
      else 0) ^ 2 = (if 2 ≤ q then 1 else 0) + (if 2 ≤ r then 1 else 0) := by
    have hs : ∀ i ∈ Ico (p + 1) (p + q + r + 1), (if i ≤ p then stemWalk (p + 2) i +
        (if i = p then 1 else 0) else if (i = p + 2 ∧ 2 ≤ q) ∨ (i = p + q + 2 ∧ 2 ≤ r) then 1
        else 0) ^ 2 = (if i = p + 2 then (if 2 ≤ q then 1 else 0) else 0) +
          (if i = p + q + 2 then (if 2 ≤ r then 1 else 0) else 0) := fun i hi => by
      rw [mem_Ico] at hi
      rw [if_neg (by omega)]
      split_ifs <;> omega
    rw [sum_congr rfl hs, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_Ico]
    split_ifs <;> omega
  rw [e1, e2, hcat]
  ring

end Subfactor
