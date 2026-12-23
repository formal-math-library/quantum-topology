import Canon.Lemmas.Supplements.CobordismAction.CutCore

/-!
# The radial vector round a strand

Away from the beads the radial coordinate of a strand grows along the vector that leads away from
the strand.

## Main results

* `Supplements.fderiv_cutPosition_radial`: the radial coordinate grows.
-/

open CobordismSingularities
open scoped ContDiff Topology

noncomputable section

namespace Supplements

/-- Away from the height of a bead the radial coordinate of the strand grows with the distance from
the strand. -/
theorem fderiv_beadChart_radial {q : Fin 3 → ℝ} (h₀ : -1 ≤ beadChart q 0) (h₁ : -1 ≤ beadChart q 1)
    (h₂ : q 2 ≠ 0) : 0 < fderiv ℝ beadChart q ![q 0, q 1, 0] 1 := by
  set v := beadChart q with hv
  set u := fderiv ℝ beadChart q ![q 0, q 1, 0] with hu
  have hm : ∀ q, beadSystem (beadChart q) = ![1, 1, q 0, q 1, q 2] := fun q =>
    mem_beadSpace_iff.2 ⟨beadChart_mem q, beadMap_beadChart q⟩
  have hd : fderiv ℝ beadSystem v u = ![0, 0, q 0, q 1, 0] := by
    let L : (Fin 3 → ℝ) →L[ℝ] Fin 5 → ℝ := ContinuousLinearMap.pi
      ![0, 0, ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2]
    have h : HasFDerivAt (fun q : Fin 3 → ℝ => (![1, 1, q 0, q 1, q 2] : Fin 5 → ℝ)) L q := by
      refine hasFDerivAt_pi.2 fun i => ?_
      fin_cases i
      exacts [hasFDerivAt_const 1 q, hasFDerivAt_const 1 q, hasFDerivAt_apply 0 q,
        hasFDerivAt_apply 1 q, hasFDerivAt_apply 2 q]
    have h' := (contDiff_beadSystem.differentiable (by simp) (beadChart q)).hasFDerivAt.comp q
      (contDiff_beadChart.differentiable (by simp) q).hasFDerivAt
    rw [show beadSystem ∘ beadChart = _ from funext hm] at h'
    refine (DFunLike.congr_fun (h'.unique h) ![q 0, q 1, 0]).trans (funext fun i => ?_)
    fin_cases i <;> rfl
  rw [fderiv_beadSystem] at hd
  have hq := hm q
  rw [beadSystem] at hq
  have e (i : Fin 5) := congrFun hq i
  have d (i : Fin 5) := congrFun hd i
  have e₁ : lowerRise (v 1) ^ 2 + (v 2 ^ 2 + v 3 ^ 2) = 1 := e 0
  have e₂ : beadScale v * v 2 = q 0 := e 2
  have e₃ : beadScale v * v 3 = q 1 := e 3
  have e₄ : Real.exp (v 0) * v 4 = q 2 := e 4
  have d₀ : 2 * lowerRise (v 1) * (deriv lowerRise (v 1) * u 1) +
    (2 * v 2 * u 2 + 2 * v 3 * u 3) = 0 := d 0
  have d₁ : 2 * lowerRise (v 0) * (deriv lowerRise (v 0) * u 0) +
    2 * upperRise (v 1) * (deriv upperRise (v 1) * u 1) + 2 * v 4 * u 4 = 0 := d 1
  have d₂ : _ * v 2 + beadScale v * u 2 = q 0 := d 2
  have d₃ : _ * v 3 + beadScale v * u 3 = q 1 := d 3
  have d₄ : Real.exp (v 0) * u 0 * v 4 + Real.exp (v 0) * u 4 = 0 := d 4
  rw [lowerRise_eq_zero h₁] at e₁ d₀
  rw [lowerRise_eq_zero h₀] at d₁
  have hU := upperRise_nonneg (v 1)
  have hU' : 0 ≤ deriv upperRise (v 1) := monotone_upperRise.deriv_nonneg
  have hE₀ := Real.exp_pos (v 0)
  have hE₁ := Real.exp_pos (v 1)
  have h₄ : v 4 ≠ 0 := fun h => h₂ (by rw [← e₄, h, mul_zero])
  have hS : Real.exp (v 1) * u 1 * (1 + upperRise (v 1) * Real.exp (v 0)) + Real.exp (v 1) *
      (deriv upperRise (v 1) * u 1 * Real.exp (v 0) +
        upperRise (v 1) * (Real.exp (v 0) * u 0)) = beadScale v := by
    linear_combination v 2 * (d₂ - e₂) + v 3 * (d₃ - e₃) - beadScale v / 2 * d₀ +
      (beadScale v - (Real.exp (v 1) * u 1 * (1 + upperRise (v 1) * Real.exp (v 0)) +
        Real.exp (v 1) * (deriv upperRise (v 1) * u 1 * Real.exp (v 0) +
          upperRise (v 1) * (Real.exp (v 0) * u 0)))) * e₁
  have hu₄ : u 4 = -(u 0 * v 4) := mul_left_cancel₀ hE₀.ne' (by linear_combination d₄)
  by_contra! hneg
  have hu₀ : u 0 ≤ 0 := by
    have h : v 4 ^ 2 * u 0 = upperRise (v 1) * deriv upperRise (v 1) * u 1 := by
      rw [hu₄] at d₁
      linear_combination -d₁ / 2
    by_contra! h₀
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hU hU') hneg
    linarith [mul_pos (sq_pos_of_ne_zero h₄) h₀]
  refine (beadScale_pos v).not_ge (hS ▸ add_nonpos ?_ ?_)
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hE₁.le hneg)
      (add_nonneg zero_le_one (mul_nonneg hU hE₀.le))
  · exact mul_nonpos_of_nonneg_of_nonpos hE₁.le (add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hU' hneg) hE₀.le)
      (mul_nonpos_of_nonneg_of_nonpos hU (mul_nonpos_of_nonneg_of_nonpos hE₀.le hu₀)))

/-- **Away from the beads the radial coordinate of a strand grows** with the distance from it. -/
theorem fderiv_cutPosition_radial {q : Fin 3 → ℝ} (h₀ : 0 ≤ cutPosition q 1)
    (h₁ : gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 < 5 / 8) (h₂ : 9 / 16 < gapOffset (q 2) ^ 2) :
    0 < fderiv ℝ cutPosition q ![gapOffset (q 0), gapOffset (q 1), 0] 1 := by
  set H := coreHeight (gapOffset (q 2)) with hH
  set Q : Fin 3 → ℝ := ![100 * gapOffset (q 0), 100 * gapOffset (q 1), H] with hQ
  have h₃ : (fun t : ℝ => cutPosition (q + t • ![gapOffset (q 0), gapOffset (q 1), 0]) 1) =ᶠ[𝓝 0]
      fun t => beadChart (Q + t • ![Q 0, Q 1, 0]) 1 := by
    have hc : Continuous fun t : ℝ =>
        ((1 + t) * gapOffset (q 0)) ^ 2 + ((1 + t) * gapOffset (q 1)) ^ 2 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show ((1 + 0) * gapOffset (q 0)) ^ 2 + ((1 + 0) * gapOffset (q 1)) ^ 2 < 5 / 8 by
        rwa [add_zero, one_mul, one_mul]))] with t ht
    have hg {x : ℝ} (h : ((1 + t) * gapOffset x) ^ 2 < 5 / 8) :
        gapOffset (x + t * gapOffset x) = (1 + t) * gapOffset x := by
      have h' := gapOffset_sub (x := x) (d := -(t * gapOffset x)) (by
        rw [sub_neg_eq_add, ← one_add_mul]
        exact abs_lt_of_sq_lt_sq (by linarith) zero_le_two)
      rwa [sub_neg_eq_add, sub_neg_eq_add, ← one_add_mul] at h'
    have hz : gapVector (q + t • ![gapOffset (q 0), gapOffset (q 1), 0]) =
        ![(1 + t) * gapOffset (q 0), (1 + t) * gapOffset (q 1), gapOffset (q 2)] := by
      funext i
      fin_cases i
      · exact hg (x := q 0) (by linarith [sq_nonneg ((1 + t) * gapOffset (q 1))])
      · exact hg (x := q 1) (by linarith [sq_nonneg ((1 + t) * gapOffset (q 0))])
      · exact congrArg gapOffset (by simp)
    rw [cutPosition, hz, offsetPosition_of_le ht.le]
    refine congrFun (congrArg beadChart (funext fun i => ?_)) 1
    fin_cases i
    · change 100 * ((1 + t) * gapOffset (q 0)) =
        100 * gapOffset (q 0) + t * (100 * gapOffset (q 0))
      ring
    · change 100 * ((1 + t) * gapOffset (q 1)) =
        100 * gapOffset (q 1) + t * (100 * gapOffset (q 1))
      ring
    · simp [hQ, hH]
  have h₄ := hasDerivAt_pi.1 ((contDiff_cutPosition.differentiable (by simp) q).hasFDerivAt
    |>.hasLineDerivAt ![gapOffset (q 0), gapOffset (q 1), 0]) 1
  have h₅ := hasDerivAt_pi.1 ((contDiff_beadChart.differentiable (by simp) Q).hasFDerivAt
    |>.hasLineDerivAt ![Q 0, Q 1, 0]) 1
  rw [h₄.unique (h₅.congr_of_eventuallyEq h₃)]
  have h₆ : |H| = 75 := by
    rcases coreHeight_of_le h₂.le with h | h <;> rw [hH, h] <;> norm_num
  refine fderiv_beadChart_radial ?_ ?_ fun h => ?_
  · by_contra! h
    have h₇ : Real.exp (beadChart Q 0) * beadChart Q 4 = H := congrFun (beadMap_beadChart Q) 2
    have h₈ : |beadChart Q 4| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by
      linarith [(beadChart_mem Q).2, sq_nonneg (lowerRise (beadChart Q 0)),
        sq_nonneg (upperRise (beadChart Q 1))])
    rw [← h₇, abs_mul, Real.abs_exp] at h₆
    have h₉ := Real.exp_le_one_iff.2 (by linarith : beadChart Q 0 ≤ 0)
    nlinarith [abs_nonneg (beadChart Q 4)]
  · have h₇ := h₃.self_of_nhds
    simp only [zero_smul, add_zero] at h₇
    linarith
  · rw [show H = 0 from h, abs_zero] at h₆
    norm_num at h₆

end Supplements

end
