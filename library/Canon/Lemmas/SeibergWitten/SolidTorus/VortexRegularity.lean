/-
Smoothness of radial vortices up to the core.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.SeibergWitten.SolidTorus.RadialVortex
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smoothness of radial vortices

For a smooth metric factor the function `v` of a radial vortex is smooth on `σ ≥ 0`, and so is
`u = v'`, with `u + σ u' = q (σ ^ k exp v - 1)` up to `σ = 0`.

## Main results

* `SeibergWitten.SolidTorus.exists_smooth_radialVortex`: smooth vortices exist.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The mean over the segments from zero is as smooth as the function. -/
theorem contDiffOn_segmentMean {P : ℝ → ℝ} {n : ℕ} (hP : ContDiffOn ℝ n P (Ici 0)) :
    ContDiffOn ℝ n (segmentMean P) (Ici 0) :=
  contDiffOn_nat_intervalIntegral_of_convex (convex_Ici 0) (uniqueDiffOn_Ici 0) n
    (ψ := fun τ t => P (t * τ))
    (hP.comp (contDiff_snd.mul contDiff_fst).contDiffOn fun _ hz => mem_Ici.2
      (mul_nonneg hz.2.1 hz.1))

/-- **Smooth radial vortices exist.** -/
theorem exists_smooth_radialVortex {q : ℝ → ℝ} (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop) (k : ℕ) :
    ∃ v u : ℝ → ℝ, ContDiffOn ℝ ∞ v (Ici 0) ∧ ContDiffOn ℝ ∞ u (Ici 0) ∧
      IsRadialVortex q k v (fun σ => σ * u σ) ∧
      (∀ σ, 0 ≤ σ → σ ^ k * Real.exp (v σ) ≤ 1) ∧
      (∀ σ, 0 ≤ σ → HasDerivWithinAt v (u σ) (Ici 0) σ) ∧
      ∀ σ, 0 ≤ σ → u σ + σ * derivWithin u (Ici 0) σ = q σ * (σ ^ k * Real.exp (v σ) - 1) := by
  obtain ⟨v, w, hvw, hvc, hle, hv⟩ := exists_isRadialVortex hqs.continuous.continuousOn hq hL hdiv k
  set P : ℝ → ℝ := fun x => q x * (x ^ k * Real.exp (v x) - 1)
  set P₀ : ℝ → ℝ := fun x => q (max x 0) * (max x 0 ^ k * Real.exp (v (max x 0)) - 1)
  have hm : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
  have hP₀ : Continuous P₀ := (hqs.continuous.comp hm).mul
    (((hm.pow k).mul (Real.continuous_exp.comp
      (hvc.comp_continuous hm fun x => mem_Ici.2 (le_max_right x 0)))).sub continuous_const)
  have hPP : ∀ x, 0 ≤ x → P₀ x = P x := fun x hx => by simp [P₀, P, max_eq_left hx]
  have hsm : ∀ τ, 0 ≤ τ → segmentMean P₀ τ = segmentMean P τ := fun τ hτ =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact hPP _ (mul_nonneg ht.1 hτ)
  have hderiv : ∀ σ, 0 ≤ σ → HasDerivWithinAt v (segmentMean P σ) (Ici 0) σ := fun σ hσ => by
    rw [← hsm σ hσ]
    refine (((((continuous_segmentMean hP₀).integral_hasStrictDerivAt 0 σ).hasDerivAt.const_add
      (v 0))).hasDerivWithinAt).congr_of_mem (fun τ hτ => ?_) hσ
    rw [hv τ hτ]
    refine congrArg (v 0 + ·) (intervalIntegral.integral_congr fun t ht => ?_)
    rw [uIcc_of_le (mem_Ici.1 hτ)] at ht
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp [P₀, max_eq_left (mul_nonneg hx.1 ht.1)]
  have hsmooth : ∀ n : ℕ, ContDiffOn ℝ n v (Ici 0) := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.2 hvc
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun σ hσ => (hderiv σ hσ).differentiableWithinAt, fun h => by simp at h, ?_⟩
      refine (contDiffOn_segmentMean ?_).congr fun σ hσ =>
        (hderiv σ hσ).derivWithin (uniqueDiffOn_Ici 0 σ hσ)
      exact ((hqs.of_le (by exact_mod_cast le_top)).contDiffOn).mul
        ((((contDiff_id.pow k).contDiffOn).mul
          (Real.contDiff_exp.comp_contDiffOn ih)).sub contDiffOn_const)
  have hPs : ∀ n : ℕ, ContDiffOn ℝ n P (Ici 0) := fun n =>
    ((hqs.of_le (by exact_mod_cast le_top)).contDiffOn).mul
      ((((contDiff_id.pow k).contDiffOn).mul
        (Real.contDiff_exp.comp_contDiffOn (hsmooth n))).sub contDiffOn_const)
  set u := segmentMean P
  have hu : ContDiffOn ℝ ∞ u (Ici 0) := contDiffOn_infty.2 fun n => contDiffOn_segmentMean (hPs n)
  have hw : ∀ σ, 0 < σ → w σ = σ * u σ := fun σ hσ => by
    have h := (hderiv σ hσ.le).hasDerivAt (Ici_mem_nhds hσ)
    have := (hvw.hasDerivAt σ hσ).unique h
    rw [← this]
    field_simp
  have hvw' : IsRadialVortex q k v fun σ => σ * u σ := by
    refine ⟨hvw.continuousWithinAt, fun σ hσ => ?_, fun σ hσ => ?_, ?_, hvw.tendsto_one⟩
    · simpa [← hw σ hσ] using hvw.hasDerivAt σ hσ
    · refine (hvw.hasDerivAt_flux σ hσ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hσ] with t ht using (hw t ht).symm
    · exact hvw.tendsto_zero.congr' (eventually_nhdsWithin_of_forall hw)
  refine ⟨v, u, contDiffOn_infty.2 hsmooth, hu, hvw', hle, hderiv, fun σ hσ => ?_⟩
  have hud := ((hu.differentiableOn (by simp)) σ hσ).hasDerivWithinAt
  rcases hσ.lt_or_eq with hσ' | rfl
  · have h1 := (((hasDerivAt_id σ).hasDerivWithinAt).mul hud).hasDerivAt (Ici_mem_nhds hσ')
    have := h1.unique (hvw'.hasDerivAt_flux σ hσ')
    simpa using this
  · simp [u, segmentMean, P]

end SeibergWitten.SolidTorus

end
