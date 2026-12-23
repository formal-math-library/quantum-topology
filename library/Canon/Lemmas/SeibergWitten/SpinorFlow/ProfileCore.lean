/-
Vortices with a zero at the origin only, and a section without zeros.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.Core
import Canon.Lemmas.SeibergWitten.VortexLine.PowerVortex

/-!
# Vortices and a section without zeros

For the connection of the vortex `z ^ d exp g` the section `exp g` is holomorphic as well. It has no
zeros, so each positive multiple of it removes the zero of the vortex.

## Main result

* `SeibergWitten.PlaneVortex.IsVortex.isHolomorphicPair`.
-/

open Complex Filter SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ContDiff

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {g : ℂ → ℝ} {d : ℕ}

/-- The exponential of the potential is bounded, also with powers of the distance from the zero. -/
theorem IsVortex.exists_exp_le (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z, Real.exp (g z) ≤ C ∧ ∀ n ≤ d, ‖z‖ ^ n * Real.exp (g z) ≤ C := by
  obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hg.continuous.rexp.continuousOn
  suffices h1 : ∀ z, ∀ n ≤ d, ‖z‖ ^ n * Real.exp (g z) ≤ max (Real.exp (g w)) 1 from
    ⟨_, le_max_right _ _, fun z => ⟨by simpa using h1 z 0 d.zero_le, h1 z⟩⟩
  intro z n hn
  obtain hz | hz := le_total ‖z‖ 1
  · refine (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg z) hz)).trans
      ((hw (by simpa using hz)).trans (le_max_left _ _))
  · have h1 := h.norm_le_one z
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hn) (Real.exp_pos _).le).trans
      h1).trans (le_max_right _ _)

/-- **A vortex and its core.**  The section `ε exp g` is holomorphic for the connection of the
vortex `z ^ d exp g`, and the two have no common zero. -/
theorem IsVortex.isHolomorphicPair (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) {ε : ℝ} (hε : 0 < ε) :
    IsHolomorphicPair (realConnection g) (fun z => z ^ d * Real.exp (g z))
      fun z => ε * Real.exp (g z) := by
  have hα := h.contDiff_section
  have hE : ContDiff ℝ ∞ fun z => (Real.exp (g z) : ℂ) :=
    ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hg)
  have hn (z : ℂ) : ‖(ε * Real.exp (g z) : ℂ)‖ = ε * Real.exp (g z) := by
    rw [← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨h.contDiff_connection, hα, contDiff_const.mul hE, h.dbar_eq_zero,
    fun z => dbar_realConnection (hg.differentiable (by simp) z)
      (differentiableAt_const _), ?_, ?_⟩
  · obtain ⟨w, hw⟩ := Continuous.exists_forall_le' (x₀ := 0)
      (f := fun z => min (‖z ^ d * (Real.exp (g z) : ℂ)‖ ^ 2 + ‖(ε * Real.exp (g z) : ℂ)‖ ^ 2)
        (1 / 4)) (by have := hα.continuous; have := hE.continuous; fun_prop) (by
        filter_upwards [(h.tendsto_norm hκ).eventually (lt_mem_nhds one_half_lt_one)]
          with z hz
        refine le_min ((min_le_right _ _).trans ?_) (min_le_right _ _)
        nlinarith [sq_nonneg ‖(ε * Real.exp (g z) : ℂ)‖])
    refine ⟨_, lt_min ?_ (by norm_num), fun z => (hw z).trans (min_le_left _ _)⟩
    rw [hn]
    positivity
  · obtain ⟨C, hC⟩ := exists_bound_pow hκ hg h 0
    obtain ⟨E, hE1, hE'⟩ := h.exists_exp_le hg
    refine ⟨max C 1 + (ε * E + 2 * ε * d * E ^ 2 + κ), fun z => ?_⟩
    have h0 : 0 < ε * E ∧ 0 ≤ 2 * ε * d * E ^ 2 := ⟨by positivity, by positivity⟩
    have h1 := le_max_left C 1
    have h2 := le_max_right C 1
    have h3 := (hC z).1
    rw [norm_iteratedFDeriv_zero] at h3
    have h4 := h.norm_le_one z
    have h5 := mul_le_mul_of_nonneg_left (hE' z).1 hε.le
    have hd := hE.differentiable (by simp) z
    have h6 : ε * Real.exp (g z) * del (realConnection g) (fun z => z ^ d * Real.exp (g z)) z -
        z ^ d * Real.exp (g z) * del (realConnection g) (fun z => ε * Real.exp (g z)) z =
          2 * ε * d * (z ^ (d - 1) * Real.exp (g z)) * Real.exp (g z) := by
      have hp : DifferentiableAt ℂ (fun z : ℂ => z ^ d) z := differentiableAt_pow d
      rw [del, del, (wirtinger_mul (hp.restrictScalars ℝ) hd).1, (wirtinger_const_mul _ hd).1,
        (wirtinger_of_differentiableAt hp).1, deriv_pow_field]
      ring
    have h7 := h.curvature_eq z
    have h8 := mul_nonneg hκ.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h4 (n := 2)))
    have h9 := mul_nonneg hκ.le (sq_nonneg ‖z ^ d * (Real.exp (g z) : ℂ)‖)
    refine ⟨by linarith, by linarith, by linarith [hn z], ?_, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [h6]
      have h10 : ‖2 * ε * d * (z ^ (d - 1) * (Real.exp (g z) : ℂ)) * Real.exp (g z)‖ =
          2 * ε * d * (‖z‖ ^ (d - 1) * Real.exp (g z)) * Real.exp (g z) := by
        simp only [norm_mul, norm_pow, norm_real, Complex.norm_natCast, Complex.norm_ofNat,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hε.le]
      rw [h10]
      have h11 : 2 * ε * d * (‖z‖ ^ (d - 1) * Real.exp (g z)) * Real.exp (g z) ≤
          2 * ε * d * E * E := by
        gcongr
        · exact (hE' z).2 _ (Nat.sub_le d 1)
        · exact (hE' z).1
      linarith
    · linarith
    · linarith

end SeibergWitten.PlaneVortex
