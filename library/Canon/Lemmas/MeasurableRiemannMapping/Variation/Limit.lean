/-
The first variation of normalised solutions of the Beltrami equation.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Solution
import Canon.Lemmas.MeasurableRiemannMapping.Variation.Smooth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The first variation of the normalised solution

For `v` in `L^∞` the normalised solution of the coefficient `t v` has at each point the derivative
`∫ v · variationKernel` at `t = 0`: the kernel is integrable on the plane, so the formula for
smoothed coefficients passes to the limit.

## Main statements

* `MeasurableRiemann.integrable_variationKernel`: the kernel is integrable.
* `MeasurableRiemann.hasDerivAt_solution`: the first variation.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Real ContDiff

noncomputable section

namespace MeasurableRiemann

/-- The kernel of the first variation is integrable on the plane. -/
theorem integrable_variationKernel (z : ℂ) : Integrable (variationKernel z) := by
  set T := 2 * (1 + ‖z‖)
  set S := closedBall (0 : ℂ) T
  have hS : IntegrableOn (variationKernel z) S := by
    have hk : ∀ a : ℂ, IntegrableOn (fun x => (a - x)⁻¹) S := fun a =>
      ((setIntegral_norm_inv_sub_le T a).1).mono'
        (measurable_id.const_sub a).inv.aestronglyMeasurable
        (ae_of_all _ fun x => by simp [norm_sub_rev a x])
    have e : (fun x => (π : ℂ)⁻¹ * ((z - x)⁻¹ - (1 - z) * (0 - x)⁻¹ - z * (1 - x)⁻¹))
        =ᵐ[volume.restrict S] variationKernel z := by
      refine ae_restrict_of_ae ?_
      filter_upwards [(countable_singleton (0 : ℂ)).ae_notMem volume,
        (countable_singleton (1 : ℂ)).ae_notMem volume,
        (countable_singleton z).ae_notMem volume] with x h0 h1 hz
      exact (variationKernel_eq z h0 h1 hz).symm
    exact (((((hk z).sub ((hk 0).const_mul _)).sub ((hk 1).const_mul _)).const_mul _)).congr e
  have hSc : IntegrableOn (variationKernel z) Sᶜ := by
    set C := π⁻¹ * (‖z‖ * ‖z - 1‖) * 4 * 8
    have hj : Integrable (fun x : ℂ => C * (1 + ‖x‖) ^ (-(3 : ℝ))) :=
      (integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)).const_mul C
    refine hj.integrableOn.mono' ?_ ?_
    · exact (((((measurable_id.mul (measurable_id.sub_const 1)).mul
        (measurable_id.sub_const z)).const_div (z * (z - 1))).const_mul
          (-(π : ℂ)⁻¹))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_closedBall.compl).2 (ae_of_all _ fun x hx => ?_)
      have hx' : T < ‖x‖ := not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)
      simp only [T] at hx'
      have hz0 := norm_nonneg z
      have h1 : ‖x‖ / 2 ≤ ‖x - 1‖ := by
        linarith [norm_sub_norm_le x 1, (norm_one : ‖(1 : ℂ)‖ = 1)]
      have h2 : ‖x‖ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
      have hxp : 0 < ‖x‖ := by linarith
      have h4 : (1 + ‖x‖) ^ (-(3 : ℝ)) = ((1 + ‖x‖) ^ 3)⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
        norm_num
      rw [variationKernel, norm_mul, norm_neg, norm_inv, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_div, norm_mul, norm_mul, norm_mul, h4]
      have hden : (1 + ‖x‖) ^ 3 / 32 ≤ ‖x‖ * ‖x - 1‖ * ‖x - z‖ := by
        have e1 : ‖x‖ * (‖x‖ / 2) * (‖x‖ / 2) ≤ ‖x‖ * ‖x - 1‖ * ‖x - z‖ := by gcongr
        have e2 : (1 + ‖x‖) ^ 3 ≤ (2 * ‖x‖) ^ 3 := by gcongr; linarith
        nlinarith
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        hden) (by positivity)).trans_eq ?_
      simp only [C]
      field_simp
      ring
  have := hS.union hSc
  rwa [union_compl_self, integrableOn_univ] at this

/-- **The first variation**: the normalised solutions of the coefficients `t v` are differentiable
in `t` at zero at each point, with derivative the integral of `v` against the kernel. -/
theorem hasDerivAt_solution {v : Lp ℂ ⊤ (volume : Measure ℂ)} {G : ℂ → ℂ ≃ₜ ℂ} {r : ℝ}
    (hr : 0 < r)
    (hG : ∀ t ∈ ball (0 : ℂ) r, G t 0 = 0 ∧ G t 1 = 1 ∧
      IsBeltramiSolution (fun x => t * v x) (G t))
    (z : ℂ) : HasDerivAt (fun t => G t z) (∫ x, v x * variationKernel z x) 0 := by
  set r₀ := 1 / (2 * (‖v‖ + 1)) with hr₀
  set r₁ := min r r₀
  have hr₀p : 0 < r₀ := by positivity
  have hr₁ : 0 < r₁ := lt_min hr hr₀p
  have hsmall : ∀ t ∈ ball (0 : ℂ) r₁, ‖t‖ * ‖v‖ ≤ 1 / 2 := fun t ht => by
    have h1 : ‖t‖ * (‖v‖ + 1) ≤ r₀ * (‖v‖ + 1) := mul_le_mul_of_nonneg_right
      ((mem_ball_zero_iff.1 ht).le.trans (min_le_right _ _)) (by positivity)
    have h2 : r₀ * (‖v‖ + 1) = 1 / 2 := by rw [hr₀]; field_simp
    nlinarith [norm_nonneg t]
  set σ : ℕ → ℂ → ℂ := fun n => mollifyCutoff n (v : ℂ → ℂ)
  have hb : ∀ n x, ‖σ n x‖ ≤ ‖v‖ := fun n => norm_mollifyCutoff_le (ae_norm_coeFn_le v) n
  have hσs : ∀ n, ContDiff ℝ ∞ (σ n) := fun n => contDiff_mollifyCutoff (locallyIntegrable_coeFn v) n
  choose e he hed using fun n : ℕ => exists_hasDerivAt_normalised_smooth (R := (n : ℝ) + 2)
    (hσs n) (hb n) fun x hx => mollifyCutoff_eq_zero hx.le
  obtain ⟨M, -, hM⟩ := exists_forall_norm_le (k := 1 / 2) (by norm_num) (by norm_num) ‖z‖
  have hsub : ball (0 : ℂ) r₁ ⊆ ball 0 r₀ := ball_subset_ball (min_le_right _ _)
  refine hasDerivAt_of_tendsto_of_bounded (g := fun n t => e n t z)
    (c := fun n => ∫ x, σ n x * variationKernel z x) (M := M) hr₁
    (fun n => ((hed n z).1).mono hsub) (fun n t ht => ?_) (fun n => (hed n z).2)
    (fun t ht => ?_) ?_
  · have hn := (he n t (mem_ball_zero_iff.1 (hsub ht))).1
    exact hM (e n t) { hn with
      norm_wirtingerBar_le := fun w => (hn.norm_wirtingerBar_le w).trans
        (mul_le_mul_of_nonneg_right (hsmall t ht) (norm_nonneg _)) } z le_rfl
  · obtain ⟨g0, g1, hsol⟩ := hG t (ball_subset_ball (min_le_left _ _) ht)
    have hae : (fun x => t * v x) =ᵐ[volume] ⇑(t • v) := by
      filter_upwards [Lp.coeFn_smul t v] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    have hnorm : ‖t • v‖ = ‖t‖ * ‖v‖ := norm_smul t v
    refine tendsto_solution (v := t • v) (e := fun n => e n t)
      (by rw [hnorm]; linarith [hsmall t ht]) (fun n => ?_) g0 g1
      (isBeltramiSolution_congr_ae hae hsol) z
    obtain ⟨hn, hns, hnb⟩ := he n t (mem_ball_zero_iff.1 (hsub ht))
    refine ⟨hnorm ▸ hn, hns, fun x => ?_⟩
    rw [hnb x, mollifyCutoff_congr_ae (g := (⇑(t • v) : ℂ → ℂ)) (g' := t • (v : ℂ → ℂ))
      (Lp.coeFn_smul t v) n, mollifyCutoff_smul]
  · refine tendsto_integral_of_dominated_convergence (fun x => ‖v‖ * ‖variationKernel z x‖)
      (fun n => (hσs n).continuous.aestronglyMeasurable.mul
        (integrable_variationKernel z).aestronglyMeasurable)
      ((integrable_variationKernel z).norm.const_mul _)
      (fun n => ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _))
      ((ae_tendsto_mollifyCutoff (locallyIntegrable_coeFn v)).mono fun x hx => hx.mul_const _)

end MeasurableRiemann
