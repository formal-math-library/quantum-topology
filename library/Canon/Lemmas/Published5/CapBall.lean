/-
Balls about the tip of a cap.
-/
import Canon.Lemmas.Published5.RotationalCap
import Canon.Lemmas.Riemannian.ChartBall
import Canon.Published5.RicciSurgery.Neck
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Balls about the tip of a cap

* `Published5.ball_subset_source_of_eq_cap`, `Published5.source_subset_ball_of_eq_cap`: the union of
  a rotationally symmetric cap and a neck of length `2 / ε` lies between the balls of radii `2 / ε`
  and `2 / ε + 5` about the tip.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Metric Riemannian Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Published5

open RicciSurgery

/-- The factor of the cap is `2 / q` from `1` on. -/
theorem capFactor_closing_eq {q : ℝ} (hq : 1 ≤ q) : capFactor (closing 1 2) q = 2 / q :=
  capFactor_eq (one_pos.trans_le hq) fun s hs => by
    rw [uIcc_of_le hq] at hs
    exact closing_eq_inv one_pos le_rfl hs.1

/-- The factor of the cap is decreasing. -/
theorem antitone_capFactor_closing : Antitone (capFactor (closing 1 2)) := by
  have hd := hasDerivAt_capFactor (contDiff_closing one_pos zero_le_two).continuous
  refine antitone_of_deriv_nonpos (fun q => (hd q).differentiableAt) fun q => ?_
  rw [(hd q).deriv, neg_mul]
  exact neg_nonpos.2 (mul_pos (closing_pos one_pos zero_le_two q) (capFactor_pos _ q)).le

/-- A lower bound of the factor of the cap. -/
theorem div_le_capFactor_closing {q : ℝ} (hq : 0 ≤ q) :
    2 / (1 + q) ≤ capFactor (closing 1 2) q := by
  rcases le_total 1 q with h | h
  · rw [capFactor_closing_eq h]
    gcongr
    linarith
  · refine le_trans ?_ (antitone_capFactor_closing h)
    rw [capFactor_closing_eq le_rfl]
    gcongr
    linarith

/-- An upper bound of the factor of the cap. -/
theorem capFactor_closing_le {q : ℝ} (hq : 0 ≤ q) : capFactor (closing 1 2) q ≤ 5 ^ 2 := by
  refine (antitone_capFactor_closing hq).trans ?_
  have h1 : ‖∫ s in (1 : ℝ)..0, closing 1 2 s‖ ≤ 5 / 2 * |0 - 1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    rw [Real.norm_of_nonneg (closing_pos one_pos zero_le_two s).le]
    exact (closing_le one_pos zero_le_two s).trans_eq (by norm_num)
  have h2 := (neg_le_abs _).trans h1
  have h3 : Real.exp (5 / 2) ^ 2 ≤ (25 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2) = (5 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5).trans (by norm_num)
  have h4 := (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 h3
  have h5 : Real.exp (-∫ s in (1 : ℝ)..0, closing 1 2 s) ≤ Real.exp (5 / 2) :=
    Real.exp_le_exp.2 (h2.trans_eq (by norm_num))
  rw [capFactor]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ε : ℝ} {g : RiemannianMetric 3 M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- The ball of radius `2 / ε` about the tip lies in the union of the cap and the neck. -/
theorem ball_subset_source_of_eq_cap [T2Space M] (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : e.target = ball 0 (neckRadius ε ^ 2))
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = radialMetric (capFactor (closing 1 2)) y) :
    Riemannian.ball g (e.symm 0) (2 * ε⁻¹) ⊆ e.source := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e.target :=
    ht ▸ mem_ball_self (pow_pos (Real.exp_pos _) 2)
  have hq (y : EuclideanSpace ℝ (Fin 3)) : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hd (y : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun y => (√2)⁻¹ * Real.log (1 + ‖y‖ ^ 2))
      ((√2 / (1 + ‖y‖ ^ 2)) • innerSL ℝ y) y := by
    refine ((((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1).log (hq y).ne').const_mul
      (√2)⁻¹).congr_fderiv ?_
    ext v
    have := Real.sq_sqrt (zero_le_two (α := ℝ))
    simp
    field_simp
    rw [this]
  refine ball_subset_source g he (h := fun y => (√2)⁻¹ * Real.log (1 + ‖y‖ ^ 2)) (fun y _ => ?_)
    (fun y hy v => ?_) (fun b hb => ?_) (e.map_target h0) (by simp [e.right_inv h0])
  · exact (contDiffAt_const.mul ((contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).log
      (hq y).ne')).contDiffWithinAt
  · rw [(hd y).fderiv, h y hy, radialMetric_apply, real_inner_self_eq_norm_sq, smul_apply,
      innerSL_apply_apply, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt zero_le_two]
    have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
    rw [sq_abs, mul_pow] at hi
    calc _ ≤ 2 / (1 + ‖y‖ ^ 2) ^ 2 * (‖y‖ ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ ≤ 2 / (1 + ‖y‖ ^ 2) ^ 2 * ((1 + ‖y‖ ^ 2) * ‖v‖ ^ 2) := by gcongr; linarith
      _ = 2 / (1 + ‖y‖ ^ 2) * ‖v‖ ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact div_le_capFactor_closing (by positivity)
  · have hc : e.target ∩ {y | |(√2)⁻¹ * Real.log (1 + ‖y‖ ^ 2)| ≤ b} =
        {y | 1 + ‖y‖ ^ 2 ≤ Real.exp (√2 * b)} := by
      ext y
      have hy : |(√2)⁻¹ * Real.log (1 + ‖y‖ ^ 2)| ≤ b ↔ 1 + ‖y‖ ^ 2 ≤ Real.exp (√2 * b) := by
        rw [abs_of_nonneg (mul_nonneg (inv_pos.2 h2).le (Real.log_nonneg (by
          linarith [sq_nonneg ‖y‖]))), inv_mul_le_iff₀ h2, Real.log_le_iff_le_exp (hq y)]
      refine ⟨fun h => hy.1 h.2, fun h => ⟨?_, hy.2 h⟩⟩
      have h3 : Real.exp (√2 * b) ≤ (neckRadius ε ^ 2) ^ 2 := by
        rw [neckRadius, ← pow_mul, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have h4 : √2 * b ≤ √2 * (2 * ε⁻¹) := mul_le_mul_of_nonneg_left hb.le h2.le
        refine h4.trans_eq ?_
        have := Real.sq_sqrt (zero_le_two (α := ℝ))
        push_cast
        field_simp
        rw [this]
        ring
      rw [ht, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
      exact (lt_one_add _).trans_le (le_trans h h3)
    rw [hc]
    refine isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      ((isBounded_iff_forall_norm_le).2 ⟨Real.exp (√2 * b), fun y hy => ?_⟩)
    have : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    exact this.trans hy

/-- The union of the cap and the neck lies in the ball of radius `2 / ε + 5` about the tip. -/
theorem source_subset_ball_of_eq_cap (hε : 0 < ε) (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : e.target = ball 0 (neckRadius ε ^ 2))
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = radialMetric (capFactor (closing 1 2)) y) :
    e.source ⊆ Riemannian.ball g (e.symm 0) (2 * ε⁻¹ + 5) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hρ : 1 < neckRadius ε ^ 2 :=
    one_lt_pow₀ (Real.one_lt_exp_iff.2 (by positivity)) two_ne_zero
  have hv {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ e.target) (v : EuclideanSpace ℝ (Fin 3)) :
      chartMetric g.inner e y v v = capFactor (closing 1 2) (‖y‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [h y hy, radialMetric_apply, real_inner_self_eq_norm_sq]
  -- a segment in the unit ball
  have hs {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ ≤ 1) :
      Manifold.riemannianEDist (𝓡 3) (e.symm 0) (e.symm a) ≤ ENNReal.ofReal 5 := by
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, t • a ∈ e.target := fun t ht' => by
      rw [ht, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht'.1]
      exact (mul_le_one₀ ht'.2 (norm_nonneg a) ha).trans_lt hρ
    have := riemannianEDist_symm_le_of_speed g he (η := fun t => t • a) (η' := fun _ => a) (b := 5)
      (by norm_num) (by fun_prop) (fun t => by simpa using (hasDerivAt_id t).smul_const a) hm
      fun t ht' => ?_
    · simpa using this
    · rw [hv (hm t ht')]
      exact (mul_le_mul (capFactor_closing_le (by positivity)) (pow_le_one₀ (norm_nonneg a) ha)
        (by positivity) (by positivity)).trans_eq (mul_one _)
  -- a segment outside the unit ball
  have hl {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : b ∈ e.target) (hb1 : 1 ≤ ‖b‖) :
      Manifold.riemannianEDist (𝓡 3) (e.symm a) (e.symm (‖b‖ • a)) ≤
        ENNReal.ofReal (√2 * Real.log ‖b‖) := by
    have hl0 : 0 ≤ Real.log ‖b‖ := Real.log_nonneg hb1
    let η (t : ℝ) := Real.exp (t * Real.log ‖b‖) • a
    have hη (t : ℝ) : ‖η t‖ = Real.exp (t * Real.log ‖b‖) := by
      rw [norm_smul, ha, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hd (t : ℝ) : HasDerivAt η ((Real.exp (t * Real.log ‖b‖) * Real.log ‖b‖) • a) t := by
      simpa using (((hasDerivAt_id t).mul_const (Real.log ‖b‖)).exp).smul_const a
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ e.target := fun t ht' => by
      rw [ht, mem_ball_zero_iff] at hb ⊢
      rw [hη]
      refine lt_of_le_of_lt (Real.exp_le_exp.2 (mul_le_of_le_one_left hl0 ht'.2)) ?_
      rwa [Real.exp_log (one_pos.trans_le hb1)]
    have := riemannianEDist_symm_le_of_speed g he (η := η) (by positivity) (by fun_prop) hd hm
      (b := √2 * Real.log ‖b‖) fun t ht' => ?_
    · simpa [η, Real.exp_log (one_pos.trans_le hb1)] using this
    · have h1 : 1 ≤ ‖η t‖ := (hη t).ge.trans' (Real.one_le_exp (mul_nonneg ht'.1 hl0))
      rw [hv (hm t ht'), capFactor_closing_eq (one_le_pow₀ h1), hη, norm_smul, ha, mul_one,
        Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, ← mul_assoc,
        div_mul_cancel₀ _ (pow_pos (Real.exp_pos _) 2).ne']
  intro z hz
  have hb := e.map_source hz
  rcases le_total ‖e z‖ 1 with h1 | h1
  · have := hs h1
    rw [e.left_inv hz] at this
    exact lt_of_le_of_lt this ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (lt_add_of_pos_left _ (by positivity)))
  · have h0 : ‖e z‖ ≠ 0 := (one_pos.trans_le h1).ne'
    have ha : ‖‖e z‖⁻¹ • e z‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.1 h0)
    have hd := Manifold.riemannianEDist_triangle.trans (add_le_add (hs ha.le) (hl ha hb h1))
    rw [smul_inv_smul₀ h0, e.left_inv hz, ← ENNReal.ofReal_add (by norm_num)
      (mul_nonneg h2.le (Real.log_nonneg h1))] at hd
    refine lt_of_le_of_lt hd ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [ht, mem_ball_zero_iff, neckRadius, ← Real.exp_nat_mul, ← Real.log_lt_iff_lt_exp
      (one_pos.trans_le h1)] at hb
    have h3 := mul_lt_mul_of_pos_left hb h2
    have h4 : √2 * ((2 : ℕ) * (ε⁻¹ / √2)) = 2 * ε⁻¹ := by
      push_cast
      field_simp
    linarith

end Published5
