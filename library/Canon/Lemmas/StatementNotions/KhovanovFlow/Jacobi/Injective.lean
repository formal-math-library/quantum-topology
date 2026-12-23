/-
The Jacobi matrix determines the point of the permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Variation
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Monotone

/-!
# The Jacobi matrix determines the point of the permutohedron
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {lam p q : ι → ℝ} {B S T : Finset ι} {c : ι}
  {i : ℕ}

theorem jacobi_succ_nonneg (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hi : i + 1 < S.card) : 0 ≤ jacobi lam (unitCoord lam S p) S i (i + 1) := by
  have hN {i : ℕ} (hi : i ≤ S.card) := degreeNorm_flagCoord_pos hlam hp hi
  rw [jacobi_unitCoord_succ hlam hp hi]
  exact mul_nonneg (prod_nonneg fun T hT => ramp_nonneg (hp.slack_nonneg T
    (mem_powersetCard.mp hT).1)) (div_pos (mul_pos (hN (by omega)) (hN (by omega)))
      (pow_pos (hN (by omega)) 2)).le

theorem jacobi_succ_eq_zero_iff (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hi : i + 1 < S.card) : jacobi lam (unitCoord lam S p) S i (i + 1) = 0 ↔
      ∃ T ⊆ S, T.card = i + 1 ∧ slack p T = 0 := by
  have hN {i : ℕ} (hi : i ≤ S.card) := degreeNorm_flagCoord_pos hlam hp hi
  rw [jacobi_unitCoord_succ hlam hp hi, mul_eq_zero, or_iff_left (div_pos (mul_pos (hN (by omega))
    (hN (by omega))) (pow_pos (hN (by omega)) 2)).ne', prod_eq_zero_iff]
  simp only [mem_powersetCard, and_assoc]
  refine exists_congr fun T => and_congr_right fun hT => and_congr_right fun _ =>
    ⟨fun h => ?_, fun h => h ▸ ramp_zero⟩
  exact ((hp.slack_nonneg T hT).eq_or_lt.resolve_right fun h' => (ramp_pos h').ne' h).symm

/-- The Jacobi matrix determines the squares of the entries of the rows. -/
theorem row_sq_eq_of_jacobi_eq (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hq : IsPermutohedral q S)
    (h₀ : ∀ i < S.card, jacobi lam (unitCoord lam S p) S i i = jacobi lam (unitCoord lam S q) S i i)
    (h₁ : ∀ i, i + 1 < S.card →
      jacobi lam (unitCoord lam S p) S i (i + 1) = jacobi lam (unitCoord lam S q) S i (i + 1))
    (hi : i < S.card) (hc : c ∈ S) :
    row (unitCoord lam S p) S i c ^ 2 = row (unitCoord lam S q) S i c ^ 2 := by
  refine sq_eq_sq_of_matrix_eq (fun i hi j hj => sum_row_unitCoord hlam hp hi hj) hlam.injOn
    (fun i hi j hj => sum_row_unitCoord hlam hq hi hj) (fun i hi j hj => ?_) hi hc
  change jacobi lam (unitCoord lam S p) S i j = jacobi lam (unitCoord lam S q) S i j
  wlog hij : i ≤ j generalizing i j
  · rw [jacobi_comm (i := i), jacobi_comm (i := i)]
    exact this j hj i hi (le_of_not_ge hij)
  · obtain rfl | rfl | hij : i = j ∨ i + 1 = j ∨ i + 2 ≤ j := by omega
    · exact h₀ i hi
    · exact h₁ i hj
    · rw [jacobi_unitCoord_eq_zero hlam hp hij hj, jacobi_unitCoord_eq_zero hlam hq hij hj]

/-- **The Jacobi matrix determines the point of the permutohedron.** -/
theorem eq_of_jacobi_eq (hlam : ∀ c ∈ S, ∀ t ∈ S, t < c → lam t + 1 ≤ lam c)
    (hp : IsPermutohedral p S) (hq : IsPermutohedral q S)
    (h₀ : ∀ i < S.card, jacobi lam (unitCoord lam S p) S i i = jacobi lam (unitCoord lam S q) S i i)
    (h₁ : ∀ i, i + 1 < S.card →
      jacobi lam (unitCoord lam S p) S i (i + 1) = jacobi lam (unitCoord lam S q) S i (i + 1))
    (hc : c ∈ S) : p c = q c := by
  induction hp using IsPermutohedral.induction generalizing c q with
  | interior p S hp h =>
    have hmono := strictMonoOn_of_add_one_le hlam
    refine eq_of_row_zero_sq_eq hlam ⟨hp, h⟩ ⟨hq, fun T hT hne => ?_⟩
      (fun c hc => row_sq_eq_of_jacobi_eq hmono hp hq h₀ h₁ (card_pos.mpr ⟨c, hc⟩) hc) hc
    refine (hq.slack_nonneg T hT.subset).lt_of_ne fun h0 => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hne.card_ne_zero
    have hk' : k + 1 < S.card := hk ▸ card_lt_card hT
    have h₂ := (jacobi_succ_eq_zero_iff hmono hq hk').mpr ⟨T, hT.subset, hk, h0.symm⟩
    rw [← h₁ k hk', jacobi_succ_eq_zero_iff hmono hp hk'] at h₂
    obtain ⟨T', hT', hTk, h0'⟩ := h₂
    refine (h T' (ssubset_of_subset_of_ne hT' fun e => ?_) (card_pos.mp (by omega))).ne' h0'
    rw [e] at hTk
    omega
  | face p S B hp hBS h0 hne ih₁ ih₂ =>
    have hmono := strictMonoOn_of_add_one_le hlam
    have hB := hBS.subset
    have hcard := card_lt_card hBS
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hne.card_ne_zero
    have h₂ := (jacobi_succ_eq_zero_iff hmono hp (by omega)).mpr ⟨B, hB, hk, h0⟩
    rw [h₁ k (by omega), jacobi_succ_eq_zero_iff hmono hq (by omega)] at h₂
    obtain ⟨B', hB', hBk, h0'⟩ := h₂
    have hBB : B' ⊆ B := by
      intro t ht
      by_contra htB
      have h₃ := sum_col_mul_col (fun i hi j hj =>
        sum_row_unitCoord (hmono.mono hB') (hq.lower hB' h0') hi hj) ht ht
      rw [if_pos rfl, sum_eq_zero fun i hi => ?_] at h₃
      · exact zero_ne_one h₃
      · rw [mem_range] at hi
        have h₄ := row_sq_eq_of_jacobi_eq hmono hp hq h₀ h₁ (i := i) (by omega) (hB' ht)
        rw [row_lower_of_notMem hB h0 (by omega) htB,
          row_lower (hq.isNearFace hB' h0') hB' h0' hi ht] at h₄
        rw [← sq, ← h₄, zero_pow two_ne_zero]
    obtain rfl := eq_of_subset_of_card_le hBB (by omega)
    have hpB := hp.isNearFace hB h0
    have hqB := hq.isNearFace hB h0'
    by_cases hcB : c ∈ B'
    · refine ih₁ (fun c hc t ht => hlam c (hB hc) t (hB ht)) (hq.lower hB h0') (fun i hi => ?_)
        (fun i hi => ?_) hcB
      · rw [← jacobi_lower hpB hB h0 hi hi, ← jacobi_lower hqB hB h0' hi hi]
        exact h₀ i (by omega)
      · rw [← jacobi_lower hpB hB h0 (by omega) hi, ← jacobi_lower hqB hB h0' (by omega) hi]
        exact h₁ i (by omega)
    · have hcard' := card_sdiff_of_subset hB
      have h := ih₂ (q := fun i => q i - B'.card) (fun c hc t ht => hlam c (sdiff_subset hc) t
        (sdiff_subset ht)) (hq.upper hB h0') (fun i hi => ?_) (fun i hi => ?_)
          (mem_sdiff.mpr ⟨hc, hcB⟩)
      · exact sub_left_injective h
      · rw [← jacobi_upper hpB hB h0 hmono, ← jacobi_upper hqB hB h0' hmono]
        exact h₀ _ (by omega)
      · rw [← jacobi_upper hpB hB h0 hmono, ← jacobi_upper hqB hB h0' hmono, ← add_assoc]
        exact h₁ _ (by omega)

end StatementNotions.KhovanovFlow
