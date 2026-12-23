/-
The weights determine the point of the permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.FlagRow

/-!
# The weights determine the point of the permutohedron

In the interior of the permutohedron the logarithms of the weights are, up to the sign, a strongly
monotone function of the point. So the first row of the orthonormal basis determines the point.

## Main results

* `StatementNotions.KhovanovFlow.sum_sq_le_sum_mul_log_row`: strong monotonicity.
* `StatementNotions.KhovanovFlow.eq_of_row_zero_sq_eq`: the squares of the entries of the first row
  determine the point.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] {lam p q δ : ι → ℝ} {S : Finset ι} {c : ι}

theorem log_interiorWeight (hp : IsInterior p S) (hc : c ∈ S) :
    Real.log (interiorWeight lam S p c) =
      ∑ T ∈ S.powerset with T.Nonempty, (if c ∈ T then 0 else Real.log (ramp (slack p T))) -
        (p c + ∑ t ∈ S, step (p c - p t) * Real.log (lam c - lam t)) := by
  have h : ∀ T ∈ S.powerset.filter Finset.Nonempty, (if c ∈ T then 1 else ramp (slack p T)) ≠ 0 :=
      by
    intro T hT
    split_ifs with h
    · exact one_ne_zero
    · exact (ramp_pos (hp.slack_pos T (ssubset_of_subset_of_ne (mem_powerset.mp (mem_filter.mp
          hT).1)
        fun h' => h (h' ▸ hc)) (mem_filter.mp hT).2)).ne'
  rw [interiorWeight, Real.log_mul (prod_ne_zero_iff.mpr h) weight_pos.ne', Real.log_prod h, weight,
    Real.log_exp, ← sub_eq_add_neg]
  exact congrArg (· - _) (sum_congr rfl fun T _ => by split_ifs <;> simp)

/-- The logarithms of the weights are strongly monotone. -/
theorem sum_sq_le_sum_mul_log (hlam : ∀ c ∈ S, ∀ t ∈ S, t < c → lam t + 1 ≤ lam c)
    (hp : IsInterior p S) (hq : IsInterior q S) :
    ∑ c ∈ S, (q c - p c) ^ 2 ≤ ∑ c ∈ S, (q c - p c) *
      (Real.log (interiorWeight lam S p c) - Real.log (interiorWeight lam S q c)) := by
  have h₁ : 0 ≤ ∑ c ∈ S, ∑ t ∈ S, (q c - p c) *
      ((step (q c - q t) - step (p c - p t)) * Real.log (lam c - lam t)) := by
    have hs (x y : ℝ) : step (y - x) = 1 - step (x - y) := by
      rw [← step_add_step_neg (x - y), neg_sub, add_sub_cancel_left]
    have h := sum_comm (s := S) (t := S) (f := fun c t => (q c - p c) *
      ((step (q c - q t) - step (p c - p t)) * Real.log (lam c - lam t)))
    have h' : 0 ≤ ∑ c ∈ S, ∑ t ∈ S, ((q c - p c) *
        ((step (q c - q t) - step (p c - p t)) * Real.log (lam c - lam t)) +
          (q t - p t) * ((step (q t - q c) - step (p t - p c)) * Real.log (lam t - lam c))) := by
      refine sum_nonneg fun c hc => sum_nonneg fun t ht => ?_
      have h₁ : 0 ≤ Real.log (lam c - lam t) := by
        rcases lt_trichotomy t c with h | rfl | h
        · exact Real.log_nonneg (by linarith [hlam c hc t ht h])
        · simp
        · rw [← neg_sub, Real.log_neg_eq_log]
          exact Real.log_nonneg (by linarith [hlam t ht c hc h])
      have h₂ : 0 ≤ ((q c - q t) - (p c - p t)) * (step (q c - q t) - step (p c - p t)) := by
        rcases le_total (q c - q t) (p c - p t) with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
            (sub_nonpos.mpr (monotone_step h))
        · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (monotone_step h))
      rw [hs (q c), hs (p c), ← neg_sub (lam c), Real.log_neg_eq_log]
      nlinarith [mul_nonneg h₂ h₁]
    simp_rw [sum_add_distrib] at h'
    rw [← h] at h'
    linarith
  have h₂ : 0 ≤ ∑ c ∈ S, ∑ T ∈ S.powerset with T.Nonempty, (q c - p c) *
      if c ∈ T then 0 else Real.log (ramp (slack p T)) - Real.log (ramp (slack q T)) := by
    rw [sum_comm]
    refine sum_nonneg fun T hT => ?_
    rw [mem_filter, mem_powerset] at hT
    have h : ∑ c ∈ S, (q c - p c) *
        (if c ∈ T then 0 else Real.log (ramp (slack p T)) - Real.log (ramp (slack q T))) =
        (slack p T - slack q T) *
          (Real.log (ramp (slack p T)) - Real.log (ramp (slack q T))) := by
      have h₁ (T : Finset ι) : ∑ c ∈ T, (q c - p c) = slack q T - slack p T := by
        rw [sum_sub_distrib, slack, slack, sub_sub_sub_cancel_right]
      rw [← sum_sdiff hT.1, sum_eq_zero (s := T) fun c hc => by rw [if_pos hc, mul_zero],
        sum_congr rfl fun c hc => by rw [if_neg (mem_sdiff.mp hc).2], ← sum_mul,
        sum_sdiff_eq_sub hT.1, h₁, h₁, hp.slack_self, hq.slack_self]
      ring
    rw [h]
    rcases eq_or_ne T S with rfl | hne
    · rw [hp.slack_self, hq.slack_self, sub_self, zero_mul]
    · have hT' := ssubset_of_subset_of_ne hT.1 hne
      have h₁ := hp.slack_pos T hT' hT.2
      have h₂ := hq.slack_pos T hT' hT.2
      rcases le_total (slack p T) (slack q T) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (Real.log_le_log (ramp_pos h₁) (monotone_ramp h)))
      · exact mul_nonneg (sub_nonneg.mpr h)
          (sub_nonneg.mpr (Real.log_le_log (ramp_pos h₂) (monotone_ramp h)))
  have h₃ : ∑ c ∈ S, (q c - p c) *
      (Real.log (interiorWeight lam S p c) - Real.log (interiorWeight lam S q c)) =
        ∑ c ∈ S, (q c - p c) ^ 2 + ∑ c ∈ S, ∑ t ∈ S, (q c - p c) *
      ((step (q c - q t) - step (p c - p t)) * Real.log (lam c - lam t)) +
      ∑ c ∈ S, ∑ T ∈ S.powerset with T.Nonempty, (q c - p c) *
      if c ∈ T then 0 else Real.log (ramp (slack p T)) - Real.log (ramp (slack q T)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    rw [log_interiorWeight hp hc, log_interiorWeight hq hc, ← mul_sum, ← mul_sum]
    have h : ∑ T ∈ S.powerset with T.Nonempty,
        (if c ∈ T then 0 else Real.log (ramp (slack p T)) - Real.log (ramp (slack q T))) =
        ∑ T ∈ S.powerset with T.Nonempty, (if c ∈ T then 0 else Real.log (ramp (slack p T))) -
        ∑ T ∈ S.powerset with T.Nonempty, (if c ∈ T then 0 else Real.log (ramp (slack q T))) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by split_ifs <;> simp
    simp_rw [sub_mul (step _), sum_sub_distrib]
    rw [h]
    ring
  linarith

/-- The first row consists of the normalised weights. -/
theorem row_zero_eq (hp : IsInterior p S) (hc : c ∈ S) :
    row (unitCoord lam S p) S 0 c =
      interiorWeight lam S p c / degreeNorm (plucker lam (interiorWeight lam S p)) S 1 := by
  rw [row_unitCoord_eq hp hc, row_eq_heine, eval_heine]
  simp [degreeNorm, plucker]

theorem row_zero_pos (hlam : StrictMonoOn lam S) (hp : IsInterior p S) (hc : c ∈ S) :
    0 < row (unitCoord lam S p) S 0 c := by
  rw [row_zero_eq hp hc]
  exact div_pos (interiorWeight_pos hp.slack_pos hc) (degreeNorm_pos hlam
    (fun t ht => interiorWeight_pos hp.slack_pos ht) (card_pos.mpr ⟨c, hc⟩))

variable (hlam : ∀ c ∈ S, ∀ t ∈ S, t < c → lam t + 1 ≤ lam c)
include hlam

theorem strictMonoOn_of_add_one_le : StrictMonoOn lam S :=
  fun t ht c hc h => (lt_add_one _).trans_le (hlam c hc t ht h)

/-- The logarithms of the entries of the first row are strongly monotone. -/
theorem sum_sq_le_sum_mul_log_row (hp : IsInterior p S) (hq : IsInterior q S) :
    ∑ c ∈ S, (q c - p c) ^ 2 ≤ ∑ c ∈ S, (q c - p c) *
      (Real.log (row (unitCoord lam S p) S 0 c) - Real.log (row (unitCoord lam S q) S 0 c)) := by
  refine (sum_sq_le_sum_mul_log hlam hp hq).trans_eq ?_
  have hmono := strictMonoOn_of_add_one_le hlam
  have h₀ : ∑ c ∈ S, (q c - p c) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    have h₁ := hp.slack_self
    have h₂ := hq.slack_self
    unfold slack at h₁ h₂
    linarith
  have h {p : ι → ℝ} (hp : IsInterior p S) {c : ι} (hc : c ∈ S) :
      Real.log (row (unitCoord lam S p) S 0 c) = Real.log (interiorWeight lam S p c) -
        Real.log (degreeNorm (plucker lam (interiorWeight lam S p)) S 1) := by
    rw [row_zero_eq hp hc, Real.log_div (interiorWeight_pos hp.slack_pos hc).ne'
      (degreeNorm_pos hmono (fun t ht => interiorWeight_pos hp.slack_pos ht)
        (card_pos.mpr ⟨c, hc⟩)).ne']
  have h₁ : ∑ c ∈ S, (q c - p c) *
      (Real.log (degreeNorm (plucker lam (interiorWeight lam S p)) S 1) -
        Real.log (degreeNorm (plucker lam (interiorWeight lam S q)) S 1)) = 0 := by
    rw [← sum_mul, h₀, zero_mul]
  rw [← sub_eq_zero, ← sum_sub_distrib, ← h₁]
  refine sum_congr rfl fun c hc => ?_
  rw [h hp hc, h hq hc]
  ring

/-- The squares of the entries of the first row determine a point in the interior. -/
theorem eq_of_row_zero_sq_eq (hp : IsInterior p S) (hq : IsInterior q S)
    (h : ∀ c ∈ S, row (unitCoord lam S p) S 0 c ^ 2 = row (unitCoord lam S q) S 0 c ^ 2)
    (hc : c ∈ S) : p c = q c := by
  have hmono := strictMonoOn_of_add_one_le hlam
  have h₁ := sum_sq_le_sum_mul_log_row hlam hp hq
  rw [sum_eq_zero (f := fun c => (q c - p c) * _) fun c hc => by
    rw [(sq_eq_sq₀ (row_zero_pos hmono hp hc).le (row_zero_pos hmono hq hc).le).mp (h c hc),
      sub_self, mul_zero]] at h₁
  have h₂ := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp
    (h₁.antisymm (sum_nonneg fun c _ => sq_nonneg _)) c hc
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)).symm

end StatementNotions.KhovanovFlow
