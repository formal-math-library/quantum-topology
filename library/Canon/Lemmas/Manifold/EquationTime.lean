/-
Local equations which solve a linear equation in time.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.Manifold.EquationSystem
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local equations which solve a linear equation in time

If the derivative in time of a complex function on a manifold is a smooth multiple of the function,
then the function at one time is a factor without zeros times the function at another time.

## Main results

* `Manifold.eventually_isConformalAt_of_hasDerivAt`: solutions of a linear equation in time agree
  up to factors at different times.
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℂ}
  {x : M}

namespace IsConformalAt

theorem eq_zero_iff (h : IsConformalAt I f g x) : f x = 0 ↔ g x = 0 := by
  obtain ⟨a, -, h0, h | h⟩ := h
  · rw [h.self_of_nhds, mul_eq_zero, or_iff_right h0]
  · rw [h.self_of_nhds, mul_eq_zero, or_iff_right h0, map_eq_zero]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {φ : M' → M} {x : M'}

/-- The relation is preserved by maps which are smooth near the point. -/
theorem comp_of_eventually (hφ : ∀ᶠ y in 𝓝 x, ContMDiffAt I' I ∞ φ y)
    (h : IsConformalAt I f g (φ x)) : IsConformalAt I' (f ∘ φ) (g ∘ φ) x := by
  obtain ⟨a, ha, h0, h⟩ := h
  have ht := hφ.self_of_nhds.continuousAt
  exact ⟨a ∘ φ, (hφ.and (ht.eventually ha)).mono fun y hy => hy.2.comp y hy.1, h0,
    h.imp ht.eventually ht.eventually⟩

/-- The relation is preserved by smooth maps. -/
theorem comp (hφ : ContMDiff I' I ∞ φ) (h : IsConformalAt I f g (φ x)) :
    IsConformalAt I' (f ∘ φ) (g ∘ φ) x :=
  h.comp_of_eventually (.of_forall hφ)

end IsConformalAt

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- **Solutions of a linear equation in time** agree at different times up to factors. -/
theorem eventually_isConformalAt_of_hasDerivAt {F h : ℝ × M → ℂ} {t₀ : ℝ} {x₀ : M}
    (hh : ∀ᶠ p in 𝓝 (t₀, x₀), ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ h p)
    (hF : ∀ᶠ p in 𝓝 (t₀, x₀), HasDerivAt (fun s => F (s, p.2)) (h p * F p) p.1) :
    ∀ᶠ t in 𝓝 t₀, IsConformalAt I (fun y => F (t, y)) (fun y => F (t₀, y)) x₀ := by
  obtain ⟨u, v, hu, htu, hv, hxv, huv⟩ := mem_nhds_prod_iff'.1 (hh.and hF)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu t₀ htu
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  -- the interval between the times
  let τ : ℝ → ℝ := fun s => t₀ + s * (t - t₀)
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Metric.ball t₀ ε := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
    rw [show τ s - t₀ = s * (t - t₀) by simp [τ], abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt ht
  have hτc : ContDiff ℝ ∞ τ := by fun_prop
  have hS : IsOpen (τ ⁻¹' Metric.ball t₀ ε) := Metric.isOpen_ball.preimage hτc.continuous
  let c : M → ℂ := fun y => ∫ s in Icc (0 : ℝ) 1, (1 : ℝ) • ((t - t₀) • h (τ s, y))
  have hc : ∀ y ∈ v, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ c y := fun y hy => by
    set φ := extChartAt I y
    have hU : IsOpen (φ.target ∩ φ.symm ⁻¹' v) :=
      (continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y) hv
    have hf : ContDiffOn ℝ ∞ (fun q : E × ℝ => (t - t₀) • h (τ q.2, φ.symm q.1))
        ((φ.target ∩ φ.symm ⁻¹' v) ×ˢ (τ ⁻¹' Metric.ball t₀ ε)) := by
      intro q hq
      have h1 : ContMDiffAt 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : E × ℝ => (τ q.2, φ.symm q.1)) q :=
        (hτc.contMDiff.comp contDiff_snd.contMDiff).contMDiffAt.prodMk
          (((contMDiffOn_extChartAt_symm y).contMDiffAt
            ((isOpen_extChartAt_target y).mem_nhds hq.1.1)).comp q
              contDiff_fst.contMDiff.contMDiffAt)
      have h2 := (huv (mk_mem_prod (hεu hq.2) hq.1.2)).1
      exact ((h2.comp q h1).contDiffAt.const_smul (t - t₀)).contDiffWithinAt
    have h3 := ParametricSetIntegral.contDiffOn_setIntegral (μ := volume) hU hS.uniqueDiffOn
      isCompact_Icc hτ (w := fun _ => 1) continuousOn_const hf
    have hy' : φ y ∈ φ.target ∩ φ.symm ⁻¹' v :=
      ⟨mem_extChartAt_target y, by rwa [mem_preimage, φ.left_inv (mem_extChartAt_source y)]⟩
    refine ((h3.contDiffAt (hU.mem_nhds hy')).contMDiffAt.comp y
      contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) y] with z hz
    simp only [c, comp_apply, φ.left_inv hz]
  have hexp : ∀ y ∈ v, F (t, y) = Complex.exp (c y) * F (t₀, y) := fun y hy => by
    let f : ℝ → ℂ := fun s => (t - t₀) • h (τ s, y)
    have hfc : ContinuousOn f (τ ⁻¹' Metric.ball t₀ ε) := fun s hs => by
      have h1 := (huv (mk_mem_prod (hεu hs) hy)).1.continuousAt
      exact ((h1.comp (f := fun s => (τ s, y)) (by fun_prop)).const_smul
        (t - t₀)).continuousWithinAt
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => F (τ s, y)) (f s * F (τ s, y)) s := fun s hs => by
      have h1 : HasDerivAt τ (t - t₀) s :=
        (((hasDerivAt_id s).mul_const (t - t₀)).const_add t₀).congr_deriv (one_mul _)
      have h2 := (huv (mk_mem_prod (hεu (hτ s hs)) hy)).2.scomp s h1
      exact h2.congr_deriv (by simp [f, mul_assoc])
    have hA : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, f r) (f s) s :=
      fun s hs => intervalIntegral.integral_hasDerivAt_right
        ((hfc.mono fun r hr => hτ r (by
          rw [uIcc_of_le hs.1] at hr
          exact ⟨hr.1, hr.2.trans hs.2⟩)).intervalIntegrable)
        (hfc.stronglyMeasurableAtFilter hS s (hτ s hs)) (hfc.continuousAt (hS.mem_nhds (hτ s hs)))
    have hg : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => Complex.exp (-∫ r in (0 : ℝ)..s, f r) * F (τ s, y)) 0 s := fun s hs =>
      (((hA s hs).neg.cexp).mul (hd s hs)).congr_deriv (by ring)
    have h1 := constant_of_has_deriv_right_zero
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
    have h2 : c y = ∫ r in (0 : ℝ)..1, f r := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      simp only [c, f, one_smul]
    simp only [τ, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul, zero_mul,
      add_zero, add_sub_cancel] at h1
    rw [← h1, h2, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  refine ⟨fun y => Complex.exp (c y), ?_, Complex.exp_ne_zero _, .inl ?_⟩
  · filter_upwards [hv.mem_nhds hxv] with y hy
    exact (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff.contMDiffAt.comp y (hc y hy)
  · filter_upwards [hv.mem_nhds hxv] with y hy using hexp y hy

end Manifold
