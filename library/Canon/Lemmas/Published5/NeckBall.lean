/-
Balls about the centre of a neck.
-/
import Canon.Lemmas.Riemannian.ChartBall
import Canon.Published5.RicciSurgery.Neck
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Balls about the centre of an exact neck

On a neck with the metric of the round cylinder the height above the middle sphere does not increase
distances, and the great circles of the cylinder have length `2 √2 π`. So the neck lies between the
balls of radii `1 / ε` and `1 / ε + 5` about a centre.

* `Published5.ball_subset_source_of_eq_cylinder`
* `Published5.source_subset_ball_of_eq_cylinder`
-/

open scoped Manifold ContDiff Real RealInnerProductSpace
open Bundle Metric Riemannian Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Published5

open RicciSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ε : ℝ} {g : RiemannianMetric 3 M} {x : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- **The ball of radius `1 / ε` about a centre lies in the neck**, where the metric is that of the
round cylinder. -/
theorem ball_subset_source_of_eq_cylinder [T2Space M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : e.target = ball 0 (neckRadius ε) \ closedBall 0 (neckRadius ε)⁻¹)
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = cylinder y) (hx : x ∈ e.source)
    (h1 : ‖e x‖ = 1) : Riemannian.ball g x ε⁻¹ ⊆ e.source := by
  have h0 : ∀ y ∈ e.target, y ≠ 0 := by
    rintro y hy rfl
    rw [ht] at hy
    exact hy.2 (mem_closedBall_self (inv_pos.2 (Real.exp_pos _)).le)
  have hd : ∀ y ∈ e.target, HasFDerivAt (fun y => √2 * Real.log ‖y‖)
      ((√2 / ‖y‖ ^ 2) • innerSL ℝ y) y := fun y hy => by
    have hf := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.log
      (pow_pos (norm_pos_iff.2 (h0 y hy)) 2).ne').const_mul (√2 / 2))
    refine (hf.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_fderiv ?_
    · change _ = √2 / 2 * Real.log (‖z‖ ^ 2)
      rw [Real.log_pow]
      push_cast
      ring
    · ext v
      simp
      ring
  refine ball_subset_source g he (h := fun y => √2 * Real.log ‖y‖) (fun y hy => ?_)
    (fun y hy v => ?_) (fun b hb => ?_) hx (by simp [h1])
  · exact (contDiffAt_const.mul ((contDiffAt_norm ℝ (h0 y hy)).log
      (norm_ne_zero_iff.2 (h0 y hy)))).contDiffWithinAt
  · have hy0 := norm_pos_iff.2 (h0 y hy)
    rw [(hd y hy).fderiv, h y hy]
    have hv : cylinder y v v = 2 / ‖y‖ ^ 2 * ‖v‖ ^ 2 :=
      congrArg (2 / ‖y‖ ^ 2 * ·) (real_inner_self_eq_norm_sq v)
    rw [hv, smul_apply, innerSL_apply_apply, smul_eq_mul, mul_pow, div_pow,
      Real.sq_sqrt zero_le_two]
    have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
    rw [sq_abs, mul_pow] at hi
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    field_simp
  · have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
    have hc : e.target ∩ {y | |√2 * Real.log ‖y‖| ≤ b} =
        closedBall 0 (Real.exp (b / √2)) \ ball 0 (Real.exp (-(b / √2))) := by
      ext y
      have hy (hy : 0 < ‖y‖) : |√2 * Real.log ‖y‖| ≤ b ↔
          Real.exp (-(b / √2)) ≤ ‖y‖ ∧ ‖y‖ ≤ Real.exp (b / √2) := by
        rw [abs_mul, abs_of_pos h2, mul_comm, ← le_div_iff₀ h2, abs_le, Real.le_log_iff_exp_le hy,
          Real.log_le_iff_le_exp hy]
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
      refine ⟨fun h => ((hy (norm_pos_iff.2 (h0 y h.1))).1 h.2).symm, fun h => ?_⟩
      have hb' : b / √2 < ε⁻¹ / √2 := div_lt_div_of_pos_right hb h2
      refine ⟨?_, (hy ((Real.exp_pos _).trans_le h.2)).2 h.symm⟩
      rw [ht, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, neckRadius,
        ← Real.exp_neg]
      exact ⟨h.1.trans_lt (Real.exp_lt_exp.2 hb'),
        (Real.exp_lt_exp.2 (neg_lt_neg hb')).trans_le h.2⟩
    rw [hc]
    exact (isCompact_closedBall _ _).diff isOpen_ball

/-- **The neck lies in the ball of radius `1 / ε + 5` about a centre**, where the metric is that of
the round cylinder. -/
theorem source_subset_ball_of_eq_cylinder (hε : 0 < ε)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : e.target = ball 0 (neckRadius ε) \ closedBall 0 (neckRadius ε)⁻¹)
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = cylinder y) (hx : x ∈ e.source)
    (h1 : ‖e x‖ = 1) : e.source ⊆ Riemannian.ball g x (ε⁻¹ + 5) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hA : 0 < ε⁻¹ / √2 := by positivity
  have hE {y : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hy : ‖y‖ = Real.exp s) :
      y ∈ e.target ↔ |s| < ε⁻¹ / √2 := by
    rw [ht, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, neckRadius,
      ← Real.exp_neg, hy, Real.exp_lt_exp, Real.exp_lt_exp, abs_lt, and_comm]
  have h0 {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ e.target) : 0 < ‖y‖ := by
    rw [ht, Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hy
    exact (inv_pos.2 (Real.exp_pos _)).trans hy.2
  have hr {a b : EuclideanSpace ℝ (Fin 3)} (hab : ‖b‖ = ‖a‖) (ha : a ∈ e.target) :
      b ∈ e.target := by
    rwa [hE (hab.trans (Real.exp_log (h0 ha)).symm), ← hE (Real.exp_log (h0 ha)).symm]
  have hv (y v : EuclideanSpace ℝ (Fin 3)) : cylinder y v v = 2 / ‖y‖ ^ 2 * ‖v‖ ^ 2 :=
    congrArg (2 / ‖y‖ ^ 2 * ·) (real_inner_self_eq_norm_sq v)
  -- a quarter of a great circle
  have hq {a c : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ e.target) (hac : ‖c‖ = ‖a‖)
      (h0' : ⟪a, c⟫ = 0) :
      Manifold.riemannianEDist (𝓡 3) (e.symm a) (e.symm c) ≤ ENNReal.ofReal (5 / 2) := by
    let η (t : ℝ) := Real.cos (t * (π / 2)) • a + Real.sin (t * (π / 2)) • c
    let η' (t : ℝ) :=
      (-Real.sin (t * (π / 2)) * (π / 2)) • a + (Real.cos (t * (π / 2)) * (π / 2)) • c
    have hn (s t : ℝ) : ‖s • a + t • c‖ ^ 2 = (s ^ 2 + t ^ 2) * ‖a‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h0',
        hac, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hη (t : ℝ) : ‖η t‖ = ‖a‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      rw [hn, Real.cos_sq_add_sin_sq, one_mul])
    have hd (t : ℝ) : HasDerivAt η (η' t) t := by
      have h1 := (hasDerivAt_id t).mul_const (π / 2)
      simpa [η, η'] using (h1.cos.smul_const a).fun_add (h1.sin.smul_const c)
    have := riemannianEDist_symm_le_of_speed g he (η := η) (η' := η') (b := 5 / 2) (by norm_num)
      (by fun_prop) hd (fun t _ => hr (hη t) ha) fun t _ => ?_
    · simpa [η] using this
    · have hs := Real.sin_sq_add_cos_sq (t * (π / 2))
      rw [h _ (hr (hη t) ha), hv, hη, hn, ← mul_assoc, mul_right_comm,
        div_mul_cancel₀ _ (pow_pos (h0 ha) 2).ne', mul_pow, mul_pow, neg_sq, ← add_mul, hs]
      nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  -- a segment of a line
  have hl {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : b ∈ e.target) :
      Manifold.riemannianEDist (𝓡 3) (e.symm a) (e.symm (‖b‖ • a)) ≤
        ENNReal.ofReal (√2 * |Real.log ‖b‖|) := by
    let η (t : ℝ) := Real.exp (t * Real.log ‖b‖) • a
    have hη (t : ℝ) : ‖η t‖ = Real.exp (t * Real.log ‖b‖) := by
      rw [norm_smul, ha, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hd (t : ℝ) : HasDerivAt η ((Real.exp (t * Real.log ‖b‖) * Real.log ‖b‖) • a) t := by
      simpa using (((hasDerivAt_id t).mul_const (Real.log ‖b‖)).exp).smul_const a
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ e.target := fun t ht => by
      rw [hE (hη t), abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt
        ((hE (Real.exp_log (h0 hb)).symm).1 hb)
    have := riemannianEDist_symm_le_of_speed g he (η := η) (by positivity) (by fun_prop) hd hm
      (b := √2 * |Real.log ‖b‖|) fun t ht => ?_
    · simpa [η, Real.exp_log (h0 hb)] using this
    · rw [h _ (hm t ht), hv, hη, norm_smul, ha, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), mul_pow, mul_pow, Real.sq_sqrt zero_le_two, ← mul_assoc,
        div_mul_cancel₀ _ (pow_pos (Real.exp_pos _) 2).ne']
  intro z hz
  have hb := e.map_source hz
  obtain ⟨c, hc, hac, hbc⟩ : ∃ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = ‖e z‖ ∧ ⟪‖e z‖ • e x, c⟫ = 0 ∧
      ⟪c, e z⟫ = 0 := by
    have hne : (Submodule.span ℝ (Set.range ![e x, e z]))ᗮ ≠ ⊥ := fun h => by
      have := finrank_range_le_card (R := ℝ) ![e x, e z]
      rw [Set.finrank, Submodule.orthogonal_eq_bot_iff.1 h, finrank_top,
        finrank_euclideanSpace_fin, Fintype.card_fin] at this
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxv : ⟪e x, v⟫ = 0 := hv _ (Submodule.subset_span ⟨0, rfl⟩)
    have hzv : ⟪e z, v⟫ = 0 := hv _ (Submodule.subset_span ⟨1, rfl⟩)
    refine ⟨(‖e z‖ / ‖v‖) • v, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv0)]
    · rw [inner_smul_left, inner_smul_right, hxv, mul_zero, mul_zero]
    · rw [real_inner_comm, inner_smul_right, hzv, mul_zero]
  have hxz := hl h1 hb
  rw [e.left_inv hx] at hxz
  have hn : ‖‖e z‖ • e x‖ = ‖e z‖ := by rw [norm_smul, h1, mul_one, norm_norm]
  have hd := Manifold.riemannianEDist_triangle.trans (add_le_add hxz
    (Manifold.riemannianEDist_triangle.trans (add_le_add (hq (hr hn hb) (hc.trans hn.symm) hac)
      (hq (hr hc hb) hc.symm hbc))))
  rw [e.left_inv hz, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)] at hd
  refine lt_of_le_of_lt hd ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  have := (lt_div_iff₀ h2).1 ((hE (Real.exp_log (h0 hb)).symm).1 hb)
  linarith

end Published5
