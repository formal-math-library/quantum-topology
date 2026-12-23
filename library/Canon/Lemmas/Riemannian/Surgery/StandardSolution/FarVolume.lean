/-
The volume of a standard solution far out.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarBound
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The volume density far out along a standard solution

Far out `R` is within one of `1 / (1 - t)`, so `∂√(det g) = -R √(det g)` gives
`√(det g) ≤ 9 (1 - t) / |y|³` there. The ball of coordinates of radius `D e^k` then has volume at
most `W + k b (1 - t)`, with `b` universal.

* `Riemannian.IsStandardSolution.exists_volDensity_le`: the bound of the density.
* `Riemannian.IsStandardSolution.exists_lintegral_volDensity_le`: the bound of the volume.
-/

open scoped ContDiff Topology ENNReal
open Set MeasureTheory

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace StandardCap

/-- The density of the cap on the cylindrical end. -/
theorem volDensity_capCoord_le {y : Coord.Space 3} (hy : 1 ≤ ‖y‖) :
    Coord.volDensity capCoord y ≤ 3 / ‖y‖ ^ 3 := by
  have h : Coord.gram capCoord y = (2 / ‖y‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [Coord.gram, capCoord_of_one_le hy, Coord.vec, EuclideanSpace.inner_single_left,
      Matrix.one_apply]
  have hy0 : 0 < ‖y‖ := one_pos.trans_le hy
  rw [Coord.volDensity, h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    Real.sqrt_le_left (by positivity), div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hy0 6]

end StandardCap

namespace IsStandardSolution

open Coord

variable {τ : ℝ}

/-- **The density far out.** -/
theorem exists_volDensity_le (hτ : τ < 1) (K : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ, ∀ y : Space 3, D ≤ ‖y‖ →
        volDensity (G t) y ≤ 9 * (1 - t) / ‖y‖ ^ 3 := by
  obtain ⟨A, hA⟩ := exists_abs_scal_sub_le_exp hτ K
  obtain ⟨D, hD1, hD⟩ := StandardCap.exists_mul_exp_neg_radius_le (n := 3) A (inv_pos.2 two_pos)
    one_pos
  refine ⟨D, hD1, fun G T h hτT hK t ht y hy => ?_⟩
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  have hne : ∀ s ∈ Icc 0 τ, 0 < 1 - s := fun s hs => by linarith [hs.2]
  set f : ℝ → ℝ := fun s => volDensity (G s) y / (1 - s) * Real.exp (-s)
  have hf : ∀ s ∈ Icc 0 τ, HasDerivWithinAt f (volDensity (G s) y / (1 - s) * Real.exp (-s) *
      (1 / (1 - s) - scal (G s) y - 1)) (Icc 0 τ) s := fun s hs => by
    refine (((h.isFlowOn.hasDerivWithinAt_volDensity ordConnected_Ico h.nontrivial_Ico (hsub hs)
      (mem_univ y)).mono hsub).div ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
        (hne s hs).ne').mul (hasDerivAt_id s).neg.exp.hasDerivWithinAt |>.congr_deriv ?_
    have := (hne s hs).ne'
    simp only [id, Pi.div_apply, Pi.neg_apply]
    field_simp
    ring
  have hanti : AntitoneOn f (Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun s hs => (hf s hs).continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).mono interior_subset) fun s hs => by
        have hs' := interior_subset hs
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
          (hne s hs').le) (Real.exp_pos _).le) ?_
        linarith [(abs_le.1 ((hA G T h hτT hK s hs' y).trans (hD y hy))).1]
  have h1 := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [f, sub_zero, div_one, neg_zero, Real.exp_zero, mul_one, h.initial] at h1
  have h2 := h1.trans (StandardCap.volDensity_capCoord_le (hD1.trans hy))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    div_le_iff₀ (hne t ht)] at h2
  refine h2.trans ?_
  have h3 : Real.exp t ≤ 3 := (Real.exp_le_exp.2 (ht.2.trans hτ.le)).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [show 9 * (1 - t) / ‖y‖ ^ 3 = 3 / ‖y‖ ^ 3 * 3 * (1 - t) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (hne t ht).le

/-- **The volume far out grows linearly in the logarithm of the radius.** -/
theorem exists_lintegral_volDensity_le :
    ∃ b : ℝ, 0 < b ∧ ∀ (τ : ℝ), τ < 1 → ∀ K : ℝ, ∃ D : ℝ, 1 ≤ D ∧
      ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ, ∃ W : ℝ, 0 ≤ W ∧ ∀ k : ℕ,
        ∫⁻ y in Metric.closedBall (0 : Space 3) (D * Real.exp k),
          ENNReal.ofReal (volDensity (G t) y) ≤ ENNReal.ofReal (W + k * (b * (1 - t))) := by
  set v₁ := (volume (Metric.ball (0 : Space 3) 1)).toReal with hv
  have hv' : volume (Metric.ball (0 : Space 3) 1) = ENNReal.ofReal v₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hv0 : 0 < v₁ := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨9 * Real.exp 1 ^ 3 * v₁, by positivity, fun τ hτ K => ?_⟩
  obtain ⟨D, hD1, hD⟩ := exists_volDensity_le hτ K
  refine ⟨D, hD1, fun G T h hτT hK t ht => ?_⟩
  have hD0 : 0 < D := one_pos.trans_le hD1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  set f : Space 3 → ℝ≥0∞ := fun y => ENNReal.ofReal (volDensity (G t) y)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space 3) D).bddAbove_image
    ((contDiffOn_volDensity (h.isFlowOn.isMetricOn t)).continuousOn.mono (subset_univ _))
  have hfin : ∫⁻ y in Metric.closedBall 0 D, f y < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall
      (g := fun _ => ENNReal.ofReal B) fun y hy => ENNReal.ofReal_le_ofReal (hB ⟨y, hy, rfl⟩)) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  refine ⟨(∫⁻ y in Metric.closedBall 0 D, f y).toReal, ENNReal.toReal_nonneg, fun k => ?_⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
    rw [ENNReal.ofReal_toReal hfin.ne]
  | succ k ih =>
    set r := D * Real.exp k with hr
    have hr0 : 0 < r := by positivity
    have hsplit : Metric.closedBall (0 : Space 3) (D * Real.exp (k + 1 : ℕ)) ⊆
        Metric.closedBall 0 r ∪ (Metric.closedBall 0 (r * Real.exp 1) \ Metric.closedBall 0 r) := by
      rw [union_sdiff_self, Nat.cast_succ, Real.exp_add, ← mul_assoc, ← hr]
      exact subset_union_right
    refine ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)).trans ?_
    refine (add_le_add ih ((setLIntegral_mono'
      (measurableSet_closedBall.diff measurableSet_closedBall)
      (g := fun _ => ENNReal.ofReal (9 * (1 - t) / r ^ 3)) fun y hy => ?_).trans
      (le_of_eq (setLIntegral_const _ _)))).trans ?_
    · have hy' : r < ‖y‖ := not_le.1 fun h' => hy.2 (mem_closedBall_zero_iff.2 h')
      refine ENNReal.ofReal_le_ofReal ((hD G T h hτT hK t ht y ?_).trans ?_)
      · exact ((le_mul_of_one_le_right hD0.le (Real.one_le_exp (Nat.cast_nonneg k))).trans hy'.le)
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hr0.le hy'.le 3)
    refine (add_le_add le_rfl (mul_le_mul' le_rfl ((measure_mono sdiff_subset).trans_eq
      (Measure.addHaar_closedBall volume (0 : Space 3) (by positivity))))).trans (le_of_eq ?_)
    rw [finrank_euclideanSpace_fin, hv', ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

end IsStandardSolution

end Riemannian
