/-
Paths around a point of a Riemann surface, and one-forms with a pole there.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.PathKernel
import Canon.Lemmas.Manifold.ComplexModel

/-!
# Paths around a point

A punctured disc is connected by smooth paths, so that a function whose differences are the
integrals of a one-form is known near a pole of the form if the form has a primitive there.

## Main results

* `TopologicalRecursion.eventually_exists_path`: paths around a point.
* `TopologicalRecursion.hasDerivAt_comp_chart`: primitives along a path.
-/

noncomputable section

open Filter Set Metric
open FurtherTheory.RiemannRelations Supplements.RamifiedRoot StableMappingClass.Moduli
open scoped Topology Manifold ContDiff Real

namespace TopologicalRecursion

/-- Two points of a punctured disc are joined by a smooth path in it. -/
theorem exists_contDiff_ball {r : ℝ} {v w : ℂ} (hv : v ∈ ball (0 : ℂ) r) (hv0 : v ≠ 0)
    (hw : w ∈ ball (0 : ℂ) r) (hw0 : w ≠ 0) : ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ c 0 = v ∧ c 1 = w ∧
      ∀ t, c t ∈ ball (0 : ℂ) r ∧ c t ≠ 0 := by
  have h1 : Complex.exp (Complex.log (w / v)) = w / v := Complex.exp_log (div_ne_zero hw0 hv0)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => (((1 - Real.cos (π * t)) / 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (ContDiff.div_const (by fun_prop) 2)
  refine ⟨fun t => v * Complex.exp (((1 - Real.cos (π * t)) / 2 : ℝ) * Complex.log (w / v)),
    contDiff_const.mul (h2.mul contDiff_const).cexp, by simp, ?_, fun t =>
      ⟨?_, mul_ne_zero hv0 (Complex.exp_ne_zero _)⟩⟩
  · beta_reduce
    rw [mul_one, Real.cos_pi, sub_neg_eq_add, one_add_one_eq_two, div_self two_ne_zero,
      Complex.ofReal_one, one_mul, h1, mul_div_cancel₀ _ hv0]
  · have h3 : 0 ≤ (1 - Real.cos (π * t)) / 2 := by linarith [Real.cos_le_one (π * t)]
    have h4 : (1 - Real.cos (π * t)) / 2 ≤ 1 := by linarith [Real.neg_one_le_cos (π * t)]
    have h5 : Real.exp (Complex.log (w / v)).re = ‖w‖ / ‖v‖ := by
      rw [← Complex.norm_exp, h1, norm_div]
    rw [mem_ball_zero_iff] at hv hw ⊢
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    rcases le_total (Complex.log (w / v)).re 0 with h6 | h6
    · refine (mul_le_of_le_one_right (norm_nonneg v) (Real.exp_le_one_iff.2 ?_)).trans_lt hv
      exact mul_nonpos_of_nonneg_of_nonpos h3 h6
    · refine lt_of_le_of_lt ?_ hw
      rw [← mul_div_cancel₀ ‖w‖ (norm_ne_zero_iff.2 hv0), ← h5]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_left h6 h4))
        (norm_nonneg v)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **Around a point** any two points are joined by a smooth path that stays near it and avoids
it. -/
theorem eventually_exists_path (a : X) {P : X → Prop} (hP : ∀ᶠ q in 𝓝[≠] a, P q) :
    ∀ᶠ s : X × X in 𝓝[≠] a ×ˢ 𝓝[≠] a, ∃ c : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c ∧ c 0 = s.1 ∧
      c 1 = s.2 ∧ ∀ t, P (c t) := by
  set e := extChartAt 𝓘(ℝ, ℂ) a with he
  have h1 : ∀ᶠ v in 𝓝 (0 : ℂ), e a + v ∈ e.target ∧ (v ≠ 0 → P (e.symm (e a + v))) := by
    have h2 : Tendsto (fun v : ℂ => e a + v) (𝓝 0) (𝓝 (e a)) :=
      Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
    have h3 : ∀ᶠ z in 𝓝 (e a), e.symm z ≠ a → P (e.symm z) := by
      have h4 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) a).tendsto
      rw [extChartAt_to_inv] at h4
      exact h4.eventually (eventually_nhdsWithin_iff.1 hP)
    filter_upwards [h2.eventually (extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) a), h2.eventually h3]
      with v h4 h5
    refine ⟨h4, fun hv => h5 fun h6 => hv ?_⟩
    have h7 := (e.right_inv h4).symm.trans (congrArg e h6)
    exact add_eq_left.1 h7
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ᶠ p in 𝓝[≠] a, e p - e a ∈ ball (0 : ℂ) r ∧ e p - e a ≠ 0 ∧ p ∈ e.source := by
    have h4 : Tendsto (fun p => e p - e a) (𝓝 a) (𝓝 0) := by
      have := (continuousAt_extChartAt (I := 𝓘(ℝ, ℂ)) a).tendsto.sub_const (e a)
      rwa [sub_self] at this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h4.eventually (ball_mem_nhds 0 hr)),
      mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) a),
      self_mem_nhdsWithin] with p h5 h6 (h7 : p ≠ a)
    exact ⟨h5, fun h8 => h7 (e.injOn h6 (mem_extChartAt_source a) (sub_eq_zero.1 h8)), h6⟩
  filter_upwards [h3.prod_mk h3] with ⟨p, q⟩ ⟨hp, hq⟩
  obtain ⟨c, hc, hc0, hc1, h4⟩ := exists_contDiff_ball hp.1 hp.2.1 hq.1 hq.2.1
  refine ⟨fun t => e.symm (e a + c t), ?_, ?_, ?_, fun t => (h2 _ (h4 t).1).2 (h4 t).2⟩
  · refine ((contMDiffOn_extChartAt_symm (n := 1) (I := 𝓘(ℝ, ℂ)) a).comp_contMDiff
      (f := fun t => e a + c t) ?_ fun t => (h2 _ (h4 t).1).1)
    exact (contDiff_const.add (hc.of_le (by simp))).contMDiff
  · beta_reduce
    rw [hc0, add_sub_cancel, e.left_inv hp.2.2]
  · beta_reduce
    rw [hc1, add_sub_cancel, e.left_inv hq.2.2]

/-- A primitive of a form in a chart is one along every path. -/
theorem hasDerivAt_comp_chart {φ : X → ℂ} {G : ℂ → ℂ} {b : X} {c : ℝ → X} {t : ℝ}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (ht : c t ∈ (chartAt ℂ b).source)
    (hG : HasDerivAt G (chartCoeff φ b (chartAt ℂ b (c t))) (chartAt ℂ b (c t))) :
    HasDerivAt (fun s => G (chartAt ℂ b (c s))) (formAlong φ c t) t := by
  have h1 : DifferentiableAt ℝ (fun s => (chartMem b).1 (c s)) t := by
    have h2 := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, ℂ)) (n := 1) ht).comp t (hc t)
    exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt one_ne_zero
  refine (hG.scomp t h1.hasDerivAt).congr_deriv ?_
  rw [formAlong_eq_formOf φ hc.continuous (e := chartMem b) ht h1,
    formOf_eq_chartCoeff φ ((chartAt ℂ b).map_source ht)]
  exact mul_comm _ _

end TopologicalRecursion

end
