/-
The Jacobi matrices of the points of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Derivative
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Monotone
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Jacobi matrices of the points of a permutohedron

The matrix of `lam` in the orthonormal basis of a point of the permutohedron is a tridiagonal matrix
that depends smoothly on the point. This file shows that it immerses the permutohedron, boundary
included.

## Main results

* `StatementNotions.KhovanovFlow.exists_fderiv_jacobi_succ_eq`: on a face, the entry next to the
  diagonal that is zero there has a zero of first order.
* `StatementNotions.KhovanovFlow.eq_zero_of_fderiv_jacobi`: the derivative is injective.
-/

open Finset Filter
open scoped ContDiff Topology

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {lam p q δ : ι → ℝ} {B S T U : Finset ι}
  {c d : ι} {i j : ℕ}

section Face

variable (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S) (hB : B ⊆ S) (h0 : slack p B = 0)
  (hδ : ∑ i ∈ B, δ i = 0)
include hlam hp hB h0 hδ

/-- The derivative, along a face, of a block of the matrix on the face. -/
theorem fderiv_jacobi_lower (hi : i < B.card) (hj : j < B.card) :
    fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i j) p δ =
      fderiv ℝ (fun p => jacobi lam (unitCoord lam B p) B i j) p δ := by
  rw [← ((contDiffAt_jacobi hlam hp i j).differentiableAt (by simp)).lineDeriv_eq_fderiv,
    ← ((contDiffAt_jacobi (hlam.mono hB) (hp.lower hB h0) i j).differentiableAt
      (by simp)).lineDeriv_eq_fderiv]
  have hl : Tendsto (fun t : ℝ => p + t • δ) (𝓝 0) (𝓝 p) :=
    (by fun_prop : Continuous fun t : ℝ => p + t • δ).tendsto' 0 p (by simp)
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hl.eventually (hp.eventually_isNearFace hB h0)] with t ht
  exact jacobi_lower ht hB (by rw [slack_add_smul, h0, hδ, mul_zero, add_zero]) hi hj

theorem fderiv_jacobi_upper :
    fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S (B.card + i) (B.card + j)) p δ =
      fderiv ℝ (fun p => jacobi lam (unitCoord lam (S \ B) p) (S \ B) i j) (fun i => p i - B.card) δ
          := by
  rw [← ((contDiffAt_jacobi hlam hp _ _).differentiableAt (by simp)).lineDeriv_eq_fderiv,
    ← ((contDiffAt_jacobi (hlam.mono (coe_subset.mpr sdiff_subset)) (hp.upper hB h0) i
      j).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  have hl : Tendsto (fun t : ℝ => p + t • δ) (𝓝 0) (𝓝 p) :=
    (by fun_prop : Continuous fun t : ℝ => p + t • δ).tendsto' 0 p (by simp)
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hl.eventually (hp.eventually_isNearFace hB h0)] with t ht
  rw [jacobi_upper ht hB (by rw [slack_add_smul, h0, hδ, mul_zero, add_zero]) hlam]
  congr 2
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  ring

end Face

omit [LinearOrder ι] in
theorem hasFDerivAt_slack (p : ι → ℝ) (T : Finset ι) :
    HasFDerivAt (fun p => slack p T) (∑ i ∈ T, ContinuousLinearMap.proj (R := ℝ) i) p := by
  unfold slack
  exact (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i p).sub_const _

/-- On a face, the entry next to the diagonal that is zero there has a zero of first order. -/
theorem exists_fderiv_jacobi_succ_eq (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hB : B ⊆ S) (h0 : slack p B = 0) (hi : B.card = i + 1) (hi' : i + 1 < S.card) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ι → ℝ, ∑ i ∈ S, δ i = 0 →
      fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i (i + 1)) p δ = K * ∑ i ∈ B, δ i := by
  have hBi : B ∈ S.powersetCard (i + 1) := mem_powersetCard.mpr ⟨hB, hi⟩
  let g (q : ι → ℝ) : ℝ := (∏ T ∈ (S.powersetCard (i + 1)).erase B, ramp (slack q T)) *
    (degreeNorm (flagCoord lam S q) S i * degreeNorm (flagCoord lam S q) S (i + 2) /
      degreeNorm (flagCoord lam S q) S (i + 1) ^ 2)
  have hN {i : ℕ} (hi : i ≤ S.card) := degreeNorm_flagCoord_pos hlam hp hi
  have hg : DifferentiableAt ℝ g p := by
    have h {i : ℕ} (hi : i ≤ S.card) := contDiffAt_degreeNorm hlam hp hi
    have h' (T : Finset ι) : ContDiff ℝ ∞ fun p : ι → ℝ => ramp (slack p T) :=
      contDiff_ramp.comp (contDiff_slack T)
    exact ((contDiffAt_prod fun T _ => (h' T).contDiffAt).mul (((h (by omega)).mul
      (h (by omega))).div ((h (by omega)).pow 2)
        (pow_ne_zero 2 (hN (by omega)).ne'))).differentiableAt (by simp)
  have hgp : 0 < g p := by
    refine mul_pos (prod_pos fun T hT => ?_) (div_pos (mul_pos (hN (by omega)) (hN (by omega)))
      (pow_pos (hN (by omega)) 2))
    rw [mem_erase, mem_powersetCard] at hT
    refine ramp_pos (one_pos.trans_le (hp.one_le_slack hB h0 hT.2.1 (fun h => hT.1 ?_)
      fun h => hT.1 ?_))
    · exact eq_of_subset_of_card_le h (by omega)
    · exact (eq_of_subset_of_card_le h (by omega)).symm
  refine ⟨g p, hgp, fun δ hδ => ?_⟩
  have hr₀ : HasDerivAt ramp 1 (slack p B) := h0.symm ▸ hasDerivAt_ramp_zero
  have hr : HasFDerivAt (fun q => ramp (slack q B))
      ((1 : ℝ) • ∑ i ∈ B, ContinuousLinearMap.proj (R := ℝ) i) p := by
    have h := hr₀.comp_hasFDerivAt p (hasFDerivAt_slack p B)
    exact h
  have hJ := ((contDiffAt_jacobi hlam hp i (i + 1)).differentiableAt (by simp)).hasFDerivAt
  have h := hJ.fun_sub (hr.fun_mul hg.hasFDerivAt)
  have h₁ := hp.fderiv_eq_zero h.differentiableAt (fun q hq => ?_) hδ
  · rw [h.fderiv] at h₁
    simp only [h0, ramp_zero, zero_smul, zero_add, _root_.sub_apply, _root_.smul_apply, one_smul,
      _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at h₁
    exact sub_eq_zero.mp h₁
  · rw [jacobi_unitCoord_succ hlam hq hi', ← mul_prod_erase _ _ hBi, mul_assoc, sub_self]

variable (hlam : ∀ c ∈ S, ∀ t ∈ S, t < c → lam t + 1 ≤ lam c)
include hlam

/-- In the interior, a point that moves changes the first row to first order. -/
theorem eq_zero_of_fderiv_row_zero (hp : IsInterior p S) (hδ : ∑ i ∈ S, δ i = 0)
    (h : ∀ c ∈ S, fderiv ℝ (fun p => row (unitCoord lam S p) S 0 c) p δ = 0) (hc : c ∈ S) :
    δ c = 0 := by
  have hmono := strictMonoOn_of_add_one_le hlam
  have hl : HasDerivAt (fun t : ℝ => p + t • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add p
  have h₁ : HasDerivAt (fun t : ℝ => ∑ c ∈ S, δ c * Real.log (row (unitCoord lam S (p + t • δ)) S 0
      c))
      0 0 := by
    have h₁ := HasDerivAt.fun_sum fun c (hc : c ∈ S) =>
      ((HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by
        simpa using hasFDerivAt_row hmono hp.toIsPermutohedral hc 0) hl).log (by
          simpa using (row_zero_pos hmono hp hc).ne')).const_mul (δ c)
    refine h₁.congr_deriv (sum_eq_zero fun c hc => ?_)
    rw [h c hc, zero_div, mul_zero]
  have h₂ := (hasDerivAt_iff_tendsto_slope.mp h₁).mono_left
    (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi 0) => (Set.mem_Ioi.mp ht).ne')
  have h₃ : (0 : ℝ) ≤ - ∑ c ∈ S, δ c ^ 2 := by
    refine le_of_tendsto h₂ ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hp.eventually_add_smul hδ)] with t ht
        hq
    have h₄ := sum_sq_le_sum_mul_log_row hlam hp hq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow, mul_assoc,
      ← mul_sum, mul_sub, sum_sub_distrib] at h₄
    rw [← mul_sub, sq, mul_assoc, mul_le_mul_iff_right₀ (Set.mem_Ioi.mp ht)] at h₄
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ (Set.mem_Ioi.mp ht)]
    linarith
  have h₄ := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (δ c)).mp
    ((neg_nonneg.mp h₃).antisymm (sum_nonneg fun c _ => sq_nonneg _)) c hc
  exact sq_eq_zero_iff.mp h₄

/-- **The Jacobi matrices immerse the permutohedron**: a point that moves changes an entry on the
diagonal or next to it to first order, at all points of the boundary too. -/
theorem eq_zero_of_fderiv_jacobi (hp : IsPermutohedral p S) (hδ : ∑ i ∈ S, δ i = 0)
    (h₀ : ∀ i < S.card, fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i i) p δ = 0)
    (h₁ : ∀ i, i + 1 < S.card → fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i (i + 1)) p δ =
        0)
    (hc : c ∈ S) : δ c = 0 := by
  induction hp using IsPermutohedral.induction generalizing c with
  | interior p S hp h =>
    have hmono := strictMonoOn_of_add_one_le hlam
    refine eq_zero_of_fderiv_row_zero hlam ⟨hp, h⟩ hδ (fun c hc => ?_) hc
    refine eq_zero_of_variation_eq_zero (D := fun i c => fderiv ℝ (fun p =>
      row (unitCoord lam S p) S i c) p δ) (fun i hi j hj => sum_row_unitCoord hmono hp hi hj)
        (fun c hc d hd => sum_fderiv_row hmono hp hδ hc hd) hmono.injOn (fun i hi j hj => ?_)
          (card_pos.mpr ⟨c, hc⟩) hc
    rw [← fderiv_jacobi hmono hp]
    wlog hij : i ≤ j generalizing i j
    · simp_rw [jacobi_comm (i := i)]
      exact this j hj i hi (le_of_not_ge hij)
    · obtain rfl | rfl | hij : i = j ∨ i + 1 = j ∨ i + 2 ≤ j := by omega
      · exact h₀ i hi
      · exact h₁ i hj
      · exact hp.fderiv_eq_zero ((contDiffAt_jacobi hmono hp i j).differentiableAt (by simp))
          (fun q hq => jacobi_unitCoord_eq_zero hmono hq hij hj) hδ
  | face p S B hp hBS h0 hne ih₁ ih₂ =>
    have hmono := strictMonoOn_of_add_one_le hlam
    have hB := hBS.subset
    have hcard := card_lt_card hBS
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hne.card_ne_zero
    have hδB : ∑ i ∈ B, δ i = 0 := by
      obtain ⟨K, hK, h⟩ := exists_fderiv_jacobi_succ_eq hmono hp hB h0 hk (by omega)
      have h' := h δ hδ
      rw [h₁ k (by omega)] at h'
      exact (mul_eq_zero.mp h'.symm).resolve_left hK.ne'
    have hδS : ∑ i ∈ S \ B, δ i = 0 := by rw [sum_sdiff_eq_sub hB, hδ, hδB, sub_zero]
    by_cases hcB : c ∈ B
    · refine ih₁ (fun c hc t ht => hlam c (hB hc) t (hB ht)) hδB (fun i hi => ?_) (fun i hi => ?_)
          hcB
      · rw [← fderiv_jacobi_lower hmono hp hB h0 hδB hi hi]
        exact h₀ i (by omega)
      · rw [← fderiv_jacobi_lower hmono hp hB h0 hδB (by omega) hi]
        exact h₁ i (by omega)
    · have hcard' := card_sdiff_of_subset hB
      refine ih₂ (fun c hc t ht => hlam c (sdiff_subset hc) t (sdiff_subset ht)) hδS (fun i hi =>
          ?_)
        (fun i hi => ?_) (mem_sdiff.mpr ⟨hc, hcB⟩)
      · rw [← fderiv_jacobi_upper hmono hp hB h0 hδB]
        exact h₀ _ (by omega)
      · rw [← fderiv_jacobi_upper hmono hp hB h0 hδB, ← add_assoc]
        exact h₁ _ (by omega)

end StatementNotions.KhovanovFlow
