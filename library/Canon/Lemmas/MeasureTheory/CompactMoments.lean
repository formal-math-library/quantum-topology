/-
Compactly supported measures on the line are determined by their moments.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Moments of compactly supported measures

Two finite measures on the reals that vanish outside bounded intervals and have the same moments
are equal, by the Weierstrass approximation theorem.
-/

open Set Polynomial

namespace MeasureTheory.Measure

/-- Two finite measures on the reals that vanish outside bounded intervals and have the same
moments are equal. -/
theorem ext_of_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R S : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0) (hS : ν (Icc (-S) S)ᶜ = 0)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) : μ = ν := by
  set T := max R S
  have aux : ∀ (m : Measure ℝ) (Q : ℝ), Q ≤ T → m (Icc (-Q) Q)ᶜ = 0 →
      ∀ᵐ x ∂m, x ∈ Icc (-T) T := fun m Q hQ hm =>
    Filter.mem_of_superset (mem_ae_iff.2 hm) (Icc_subset_Icc (neg_le_neg hQ) hQ)
  have key : ∀ (m : Measure ℝ) [IsFiniteMeasure m], (∀ᵐ x ∂m, x ∈ Icc (-T) T) →
      ∀ g : ℝ → ℝ, Continuous g → Integrable g m := by
    intro m _ hm g hg
    rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hμ := aux μ R (le_max_left _ _) hR
  have hν := aux ν S (le_max_right _ _) hS
  have hp : ∀ p : ℝ[X], ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := fun p => by
    simp only [eval_eq_sum_range]
    rw [integral_finsetSum _ fun i _ => (key μ hμ _ (by fun_prop)),
      integral_finsetSum _ fun i _ => (key ν hν _ (by fun_prop))]
    simp only [integral_const_mul, h]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  set c := μ.real univ + ν.real univ + 1
  have hc : 0 < c := by positivity
  obtain ⟨p, hpf⟩ := exists_polynomial_near_of_continuousOn (-T) T f f.continuous.continuousOn
    (ε / c) (by positivity)
  have bound : ∀ (m : Measure ℝ) [IsFiniteMeasure m], (∀ᵐ x ∂m, x ∈ Icc (-T) T) →
      |∫ x, f x ∂m - ∫ x, p.eval x ∂m| ≤ ε / c * m.real univ := by
    intro m _ hm
    rw [← integral_sub (key m hm _ f.continuous) (key m hm _ p.continuous)]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (C := ε / c) ?_
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hpf x hx).le
  rw [Real.dist_eq]
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      = |(∫ x, f x ∂μ - ∫ x, p.eval x ∂μ) - (∫ x, f x ∂ν - ∫ x, p.eval x ∂ν)| := by
        rw [hp p]; ring_nf
    _ ≤ ε / c * μ.real univ + ε / c * ν.real univ :=
        (abs_sub _ _).trans (add_le_add (bound μ hμ) (bound ν hν))
    _ ≤ ε := by
        rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hc]
        exact mul_le_mul_of_nonneg_left (by linarith) hε.le

end MeasureTheory.Measure
