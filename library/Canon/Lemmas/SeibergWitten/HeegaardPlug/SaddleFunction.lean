/-
Increasing functions near a saddle, changed near the centre.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Increasing functions near a saddle

On the unit ball of `ℂ × ℝ` the linear field with the value `(z, -2 y)` at `(z, y)` has a saddle at
the centre. A smooth function that increases along this field may be replaced near the centre by any
other one with small values.

## Main results

* `SeibergWitten.HeegaardPlug.exists_eq_add_near_saddle`: the new function.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {τ : ℂ × ℝ → ℝ}

private theorem isOpen_ball : IsOpen {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- A function that increases along a linear field is monotone on the axes of the field. -/
private theorem mul_lt_mul_of_smul_eq
    (hτ : ContDiffOn ℝ ∞ τ {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1})
    (h : ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → p ≠ 0 → 0 < fderiv ℝ τ p (p.1, -2 * p.2))
    {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1) (hp0 : p ≠ 0) {c : ℝ}
    (hc : (p.1, -2 * p.2) = c • p) : c * τ 0 < c * τ p := by
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖(s • p).1‖ ^ 2 + (s • p).2 ^ 2 < 1 := by
    have h2 : ‖(s • p).1‖ ^ 2 + (s • p).2 ^ 2 = s ^ 2 * (‖p.1‖ ^ 2 + p.2 ^ 2) := by
      rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs.1, smul_eq_mul]
      ring
    rw [h2]
    have h3 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2]
  have h2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => c * τ (s • p)) (c * fderiv ℝ τ (s • p) p) s := by
    have h3 := (hτ.contDiffAt (isOpen_ball.mem_nhds (h1 s hs))).differentiableAt (by simp)
    have h4 : HasDerivAt (fun s : ℝ => s • p) p s := by
      simpa using (hasDerivAt_id s).smul_const p
    exact (h3.hasFDerivAt.comp_hasDerivAt s h4).const_mul c
  have h3 : StrictMonoOn (fun s : ℝ => c * τ (s • p)) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs => (h2 s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(h2 s (Ioo_subset_Icc_self hs)).deriv]
    have h4 := h (s • p) (h1 s (Ioo_subset_Icc_self hs)) (smul_ne_zero hs.1.ne' hp0)
    have h5 : ((s • p).1, -2 * (s • p).2) = s • c • p := by
      rw [← hc]
      refine Prod.ext rfl ?_
      change -2 * (s * p.2) = s * (-2 * p.2)
      ring
    rw [h5, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h4
    exact pos_of_mul_pos_right h4 hs.1.le
  simpa using h3 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos

/-- **Increasing functions near a saddle.** Let `τ` increase along the linear field on the unit
ball. Every function `u` with small values that increases along the field gives a third one, equal
to `τ` far from the centre and to `u` plus a constant near it. -/
theorem exists_eq_add_near_saddle (hτ : ContDiffOn ℝ ∞ τ {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1})
    (h : ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → p ≠ 0 → 0 < fderiv ℝ τ p (p.1, -2 * p.2)) :
    ∃ K > 0, ∃ r > 0, ∀ u : ℂ × ℝ → ℝ, ContDiffOn ℝ ∞ u {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} →
      (∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → |u p| ≤ K) →
      (∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → p ≠ 0 → 0 < fderiv ℝ u p (p.1, -2 * p.2)) →
      ∃ τ' : ℂ × ℝ → ℝ, ContDiffOn ℝ ∞ τ' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} ∧
        (∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → p ≠ 0 → 0 < fderiv ℝ τ' p (p.1, -2 * p.2)) ∧
        (∀ p : ℂ × ℝ, 1 / 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 → τ' p = τ p) ∧
        ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r → τ' p = τ 0 + u p := by
  set C : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 / 2} ∩
    {p | (1 / 16 : ℝ) ^ 2 ≤ (‖p.1‖ ^ 2 - p.2 ^ 2) ^ 2} with hC
  have hC1 (p : ℂ × ℝ) (hp : p ∈ C) : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 :=
    (mem_ofPred.1 hp.1).trans_lt (by norm_num)
  have hCc : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le (by fun_prop)
      continuous_const).inter (isClosed_le continuous_const (by fun_prop))) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 1)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    have h1 := hC1 p hp
    exact ⟨(le_abs_self _).trans (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2])),
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg ‖p.1‖])⟩
  have hCp (p : ℂ × ℝ) (hp : p ∈ C) :
      0 < max |‖p.1‖ ^ 2 * p.2| ((‖p.1‖ ^ 2 - p.2 ^ 2) * (τ p - τ 0)) := by
    have h0 : p ≠ 0 := by
      rintro rfl
      have := hp.2
      norm_num at this
    rw [lt_max_iff]
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => h0 (Prod.ext h1 h2)
      have h3 := mul_lt_mul_of_smul_eq hτ h (hC1 p hp) h0 (c := -2)
        (Prod.ext (by simp [h1]) rfl)
      right
      rw [h1, norm_zero]
      nlinarith [pow_pos (sq_pos_of_ne_zero h2) 1, sq_pos_of_ne_zero h2]
    · by_cases h2 : p.2 = 0
      · have h3 := mul_lt_mul_of_smul_eq hτ h (hC1 p hp) h0 (c := 1)
          (Prod.ext (by simp) (by simp [h2]))
        right
        rw [h2]
        have h4 : 0 < ‖p.1‖ ^ 2 := pow_pos (norm_pos_iff.2 h1) 2
        nlinarith
      · left
        exact abs_pos.2 (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 h1)) h2)
  obtain ⟨m, hm, hm'⟩ := hCc.exists_forall_le' (a := 0)
    (f := fun p : ℂ × ℝ => max |‖p.1‖ ^ 2 * p.2| ((‖p.1‖ ^ 2 - p.2 ^ 2) * (τ p - τ 0))) (by
      have h1 : ContinuousOn τ C := hτ.continuousOn.mono hC1
      fun_prop) hCp
  set ε : ℝ := min (1 / 20) (m / 2) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hm)
  have hε1 : ε ≤ 1 / 20 := min_le_left _ _
  have hε2 : 2 * ε ≤ m := by linarith [min_le_right (1 / 20 : ℝ) (m / 2)]
  refine ⟨m, hm, ε, hε0, fun u hu hum hup => ?_⟩
  set Q : ℂ × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 - p.2 ^ 2 with hQ
  set y : ℂ × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 * p.2 with hy
  have hQs : ContDiff ℝ ∞ Q := (contDiff_fst.norm_sq ℝ).sub (contDiff_snd.pow 2)
  have hys : ContDiff ℝ ∞ y := (contDiff_fst.norm_sq ℝ).mul contDiff_snd
  set S : ℝ → ℝ := Real.smoothTransition with hS
  have hSs : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  set A : ℂ × ℝ → ℝ := fun p => S (2 - (16 * Q p) ^ 2) with hA
  set B : ℂ × ℝ → ℝ := fun p => S (2 - (y p / ε) ^ 2) with hB
  have hAs : ContDiff ℝ ∞ A := hSs.comp (contDiff_const.sub ((contDiff_const.mul hQs).pow 2))
  have hBs : ContDiff ℝ ∞ B := hSs.comp (contDiff_const.sub ((hys.div_const ε).pow 2))
  have hAB (p : ℂ × ℝ) (hp : 1 / 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2) : A p * B p = 0 := by
    by_contra h1
    have h2 : (16 * Q p) ^ 2 < 2 := by
      by_contra h2
      exact left_ne_zero_of_mul h1 (Real.smoothTransition.zero_of_nonpos (by linarith))
    have h3 : y p ^ 2 < 2 * ε ^ 2 := by
      rw [← div_lt_iff₀ (pow_pos hε0 2), ← div_pow]
      by_contra h3
      exact right_ne_zero_of_mul h1 (Real.smoothTransition.zero_of_nonpos (by linarith))
    have h4 : |‖p.1‖ ^ 2 - p.2 ^ 2| < 1 / 11 :=
      abs_lt_of_sq_lt_sq (by linarith [mul_pow 16 (Q p) 2]) (by norm_num)
    rw [abs_lt] at h4
    have h5 : (1 : ℝ) / 5 ≤ ‖p.1‖ ^ 2 := by linarith
    have h6 : (1 : ℝ) / 5 ≤ p.2 ^ 2 := by linarith
    have h7 : ((1 : ℝ) / 5) ^ 2 * (1 / 5) ≤ (‖p.1‖ ^ 2) ^ 2 * p.2 ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h5 2) h6 (by norm_num) (by positivity)
    have h8 : ε ^ 2 ≤ (1 / 20) ^ 2 := pow_le_pow_left₀ hε0.le hε1 2
    have h9 : y p ^ 2 = (‖p.1‖ ^ 2) ^ 2 * p.2 ^ 2 := mul_pow _ _ 2
    linarith
  have hs : ContDiffOn ℝ ∞ (fun p => τ p + A p * B p * (τ 0 + u p - τ p))
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} :=
    hτ.add ((hAs.mul hBs).contDiffOn.mul ((contDiffOn_const.add hu).sub hτ))
  refine ⟨fun p => τ p + A p * B p * (τ 0 + u p - τ p), hs, fun p hp hp0 => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · set v : ℂ × ℝ := (p.1, -2 * p.2) with hv
    have hn : {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} ∈ 𝓝 p := isOpen_ball.mem_nhds hp
    have h1 := ((hs.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
    have h2 := ((hτ.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
    have h3 := ((hu.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
    have h4 (t : ℝ) : ‖(p + t • v).1‖ ^ 2 = (1 + t) ^ 2 * ‖p.1‖ ^ 2 := by
      have h5 : (p + t • v).1 = (1 + t) • p.1 := by
        rw [add_smul, one_smul]
        rfl
      rw [h5, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h5 (t : ℝ) : (p + t • v).2 = (1 - 2 * t) * p.2 := by
      change p.2 + t * (-2 * p.2) = _
      ring
    have h6 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
    have h7 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 1
    have h8 : HasDerivAt (fun t : ℝ => Q (p + t • v)) (2 * ‖p.1‖ ^ 2 + 4 * p.2 ^ 2) 0 := by
      simp only [hQ, h4, h5]
      refine ((h6.mul_const _).sub ((h7.mul_const p.2).pow 2)).congr_deriv ?_
      simp
      ring
    have h9 : HasDerivAt (fun t : ℝ => y (p + t • v)) 0 0 := by
      simp only [hy, h4, h5]
      refine ((h6.mul_const _).mul (h7.mul_const p.2)).congr_deriv ?_
      simp
      ring
    have h10 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
    have hSd (x : ℝ) : HasDerivAt S (deriv S x) x :=
      (hSs.differentiable (by simp)).differentiableAt.hasDerivAt
    have h11 : HasDerivAt (fun t : ℝ => A (p + t • v)) (deriv S (2 - (16 * Q p) ^ 2) *
        -(2 * (16 * Q p) * (16 * (2 * ‖p.1‖ ^ 2 + 4 * p.2 ^ 2)))) 0 :=
      ((hSd _).comp 0 (((h8.const_mul 16).fun_pow 2).const_sub 2)).congr_deriv (by simp)
    have h12 : HasDerivAt (fun t : ℝ => B (p + t • v)) 0 0 :=
      ((hSd _).comp 0 (((h9.div_const ε).fun_pow 2).const_sub 2)).congr_deriv (by simp)
    have h13 := h1.unique (h2.add ((h11.mul h12).mul ((h3.const_add (τ 0)).sub h2)))
    simp only [Pi.mul_apply, h10, mul_zero, add_zero] at h13
    rw [h13]
    have h14 := h p hp hp0
    have h15 := hup p hp hp0
    have h16 : 0 ≤ A p := Real.smoothTransition.nonneg _
    have h17 : 0 ≤ B p := Real.smoothTransition.nonneg _
    have h18 : A p * B p ≤ 1 :=
      mul_le_one₀ (Real.smoothTransition.le_one _) h17 (Real.smoothTransition.le_one _)
    have h19 : 0 < fderiv ℝ τ p v + A p * B p * (fderiv ℝ u p v - fderiv ℝ τ p v) := by
      rcases le_total (fderiv ℝ τ p v) (fderiv ℝ u p v) with h19 | h19
      · linarith [mul_nonneg (mul_nonneg h16 h17) (sub_nonneg.2 h19)]
      · linarith [mul_nonneg (sub_nonneg.2 h18) (sub_nonneg.2 h19)]
    have h20 : 0 ≤ deriv S (2 - (16 * Q p) ^ 2) * B p * -(Q p * (τ 0 + u p - τ p)) := by
      rcases h17.eq_or_lt with h20 | h20
      · rw [← h20, mul_zero, zero_mul]
      rcases le_or_gt (2 - (16 * Q p) ^ 2) 0 with h21 | h21
      · have h22 : IsLocalMin S (2 - (16 * Q p) ^ 2) := Eventually.of_forall fun x =>
          (Real.smoothTransition.zero_of_nonpos h21).trans_le (Real.smoothTransition.nonneg x)
        rw [h22.deriv_eq_zero, zero_mul, zero_mul]
      rcases le_or_gt 1 (2 - (16 * Q p) ^ 2) with h22 | h22
      · have h23 : IsLocalMax S (2 - (16 * Q p) ^ 2) := Eventually.of_forall fun x =>
          (Real.smoothTransition.le_one x).trans_eq (Real.smoothTransition.one_of_one_le h22).symm
        rw [h23.deriv_eq_zero, zero_mul, zero_mul]
      refine mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg h17) ?_
      have h23 : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 / 2 := by
        by_contra h23
        exact (mul_pos (Real.smoothTransition.pos_of_pos h21) h20).ne' (hAB p (not_lt.1 h23))
      have h24 : |y p| < m := by
        refine abs_lt_of_sq_lt_sq ?_ hm.le
        have h25 : (y p / ε) ^ 2 < 2 := by
          by_contra h25
          exact h20.ne' (Real.smoothTransition.zero_of_nonpos (by linarith))
        rw [div_pow, div_lt_iff₀ (pow_pos hε0 2)] at h25
        nlinarith
      have h25 := (le_max_iff.1 (hm' p ⟨h23.le, by
        change (1 / 16 : ℝ) ^ 2 ≤ Q p ^ 2
        linarith [mul_pow 16 (Q p) 2]⟩)).resolve_left h24.not_ge
      have h26 : |Q p * u p| ≤ m := by
        rw [abs_mul]
        refine (mul_le_mul (show |Q p| ≤ 1 from abs_le.2 ⟨?_, ?_⟩) (hum p hp) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul m)
        · linarith [sq_nonneg ‖p.1‖]
        · linarith [sq_nonneg p.2]
      linarith [le_abs_self (Q p * u p)]
    have h21 : 0 ≤ 2 * ‖p.1‖ ^ 2 + 4 * p.2 ^ 2 := by positivity
    nlinarith [mul_nonneg h20 h21]
  · change τ p + A p * B p * (τ 0 + u p - τ p) = τ p
    rw [hAB p hp, zero_mul, add_zero]
  · have h1 : A p = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h2 : |Q p| ≤ 1 / 20 := abs_le.2 ⟨by linarith [sq_nonneg ‖p.1‖], by
        linarith [sq_nonneg p.2]⟩
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      linarith [mul_pow 16 (Q p) 2]
    have h2 : B p = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h3 : y p ^ 2 ≤ ε ^ 2 := by
        have h4 : (‖p.1‖ ^ 2) ^ 2 ≤ ε ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg p.2]) 2
        have h5 := mul_le_mul h4 (show p.2 ^ 2 ≤ 1 by linarith [sq_nonneg ‖p.1‖]) (sq_nonneg _)
          (sq_nonneg ε)
        rwa [mul_one, ← mul_pow] at h5
      rw [div_pow]
      linarith [(div_le_one (pow_pos hε0 2)).2 h3]
    change τ p + A p * B p * (τ 0 + u p - τ p) = τ 0 + u p
    rw [h1, h2]
    ring

end SeibergWitten.HeegaardPlug
