import Canon.Lemmas.Supplements.CobordismAction.CutCore

/-!
# The collapse along the radii of the core

Away from the centres of the gaps of the last direction the collapse of the strand region keeps the
radii round the lines of the core.  A radial vector is multiplied by a number that is at least the
factor by which the radius itself shrinks.

## Main results

* `Supplements.exists_fderiv_regionCollapse_radial`: the derivative at a radial vector.
-/

open scoped ContDiff Topology

noncomputable section

namespace Supplements

/-- The weights of the collapse decrease with the distance from the core. -/
theorem antitone_coreWeight : Antitone coreWeight :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

/-- The weights of the collapse are differentiable. -/
theorem differentiable_coreWeight : Differentiable ℝ coreWeight :=
  (Real.smoothTransition.contDiff (n := 1).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).differentiable (by simp)

/-- Away from the beads the derivative of the collapse multiplies the radial vector. -/
theorem fderiv_regionCollapse_radial {q : Fin 3 → ℝ} (h : 9 / 16 < gapOffset (q 2) ^ 2) :
    fderiv ℝ (regionCollapse 1) q ![gapOffset (q 0), gapOffset (q 1), 0] =
      (1 - coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) -
        2 * (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) *
          deriv coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)) •
        ![gapOffset (q 0), gapOffset (q 1), 0] := by
  set r := gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 with hr
  set v : Fin 3 → ℝ := ![gapOffset (q 0), gapOffset (q 1), 0] with hv
  have hd : DifferentiableAt ℝ (regionCollapse 1) q := ((contDiff_regionCollapse.comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) q
  refine HigherBord.fderiv_apply_eq_of_hasDerivAt_line hd ?_
  have hline : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  rcases lt_or_ge r 1 with hr₁ | hr₁
  · -- near the core the collapse multiplies the offsets
    have h₀ : |gapOffset (q 0)| < 1 :=
      (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (gapOffset (q 1))])
    have h₁ : |gapOffset (q 1)| < 1 :=
      (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (gapOffset (q 0))])
    have hs : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hw : HasDerivAt (fun t : ℝ => coreWeight ((1 + t) ^ 2 * r)) (2 * r * deriv coreWeight r)
        0 := by
      have h₂ : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * r) (2 * r) 0 := by
        simpa using (hs.pow 2).mul_const r
      have h₃ : HasDerivAt coreWeight (deriv coreWeight r) ((1 + 0) ^ 2 * r) := by
        rw [add_zero, one_pow, one_mul]
        exact (differentiable_coreWeight r).hasDerivAt
      exact (h₃.comp 0 h₂).congr_deriv (mul_comm _ _)
    have hg : HasDerivAt (fun t : ℝ => q + t • v - (coreWeight ((1 + t) ^ 2 * r) * (1 + t)) • v)
        ((1 - coreWeight r - 2 * r * deriv coreWeight r) • v) 0 := by
      refine (hline.sub ((hw.mul hs).smul_const v)).congr_deriv ?_
      simp only [add_zero, one_pow, one_mul, mul_one]
      module
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht' : |1 + t| < 2 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      exact (abs_add_le _ _).trans_lt (by rw [abs_one]; linarith)
    have hz : ∀ x : ℝ, |gapOffset x| < 1 →
        gapOffset (x + t * gapOffset x) = (1 + t) * gapOffset x := fun x hx => by
      have h₂ : gapOffset x - -(t * gapOffset x) = (1 + t) * gapOffset x := by ring
      rw [← sub_neg_eq_add, gapOffset_sub, h₂]
      rw [h₂, abs_mul]
      nlinarith [abs_nonneg (gapOffset x), abs_nonneg (1 + t)]
    have e₀ : gapOffset ((q + t • v) 0) = (1 + t) * gapOffset (q 0) := hz _ h₀
    have e₁ : gapOffset ((q + t • v) 1) = (1 + t) * gapOffset (q 1) := hz _ h₁
    have e₂ : (q + t • v) 2 = q 2 := by simp [hv]
    have e₃ : ((1 + t) * gapOffset (q 0)) ^ 2 + ((1 + t) * gapOffset (q 1)) ^ 2 =
        (1 + t) ^ 2 * r := by rw [hr]; ring
    have e₄ : coreWeight (gapOffset (q 2) ^ 2) = 0 := coreWeight_of_le (by linarith)
    rw [regionCollapse, coreDisplacement, e₀, e₁, e₂, e₃, e₄, one_smul, mul_smul]
    congr 2
    ext i
    fin_cases i <;> simp [hv]
  · -- far from the core the collapse is the identity
    have hw : coreWeight r = 0 := coreWeight_of_le (by linarith)
    have hw' : deriv coreWeight r = 0 :=
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => hw ▸ (coreWeight_mem x).1)
    rw [hw, hw', mul_zero, sub_zero, sub_zero, one_smul]
    refine hline.congr_of_eventuallyEq ?_
    have hc : Continuous fun t : ℝ =>
        gapOffset ((q + t • v) 0) ^ 2 + gapOffset ((q + t • v) 1) ^ 2 :=
      (continuous_gapOffset_sq.comp (by fun_prop)).add (continuous_gapOffset_sq.comp (by fun_prop))
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 1 / 2 < _ by
      simpa only [zero_smul, add_zero] using one_half_lt_one.trans_le hr₁))] with t ht
    exact regionCollapse_of_le ht.le 1

/-- Away from the beads the derivative of the collapse multiplies the radial vector by a number
which is at least the factor of the radius. -/
theorem exists_fderiv_regionCollapse_radial {q : Fin 3 → ℝ} (h : 9 / 16 < gapOffset (q 2) ^ 2) :
    ∃ β : ℝ, 1 - coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) ≤ β ∧
      fderiv ℝ (regionCollapse 1) q ![gapOffset (q 0), gapOffset (q 1), 0] =
        ![β * gapOffset (q 0), β * gapOffset (q 1), 0] := by
  have h₁ : deriv coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) ≤ 0 :=
    antitone_coreWeight.deriv_nonpos
  have h₂ : 0 ≤ gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := by positivity
  refine ⟨1 - coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) -
    2 * (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) *
      deriv coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2),
    by nlinarith [mul_nonneg h₂ (neg_nonneg.2 h₁)], (fderiv_regionCollapse_radial h).trans ?_⟩
  simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, mul_zero]

end Supplements
