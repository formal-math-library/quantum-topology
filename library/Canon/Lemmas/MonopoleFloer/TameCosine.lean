/-
Tame perturbations of the Chern-Simons-Dirac functional that are not affine.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineTame

/-!
# The cosine of the pairing with an exact two-form

The integral of `a ∧ dξ` is a gauge invariant function of the connection `A₀ + i a`, and so is its
cosine.  The gradient of the cosine is a tame perturbation.  It takes a zero value at a multiple of
`∗dξ` and another value at half of it, so it is not affine unless `dξ = 0`.

## Main results

* `MonopoleFloer.isTame_sin_exactForm`: the gradient of the cosine is tame.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  [Nonempty Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [Nonempty Y] in
/-- The pairing with an exact two-form is invariant under the gauge group. -/
theorem integral_exactForm_mul_gaugeField {ξ : Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : Field Y}
    (hx : IsSmoothField x) :
    ∫ y, ∑ k, (gaugeField he u g x).1 y k * exactForm he ξ y k ∂frameVolume e =
      ∫ y, ∑ k, x.1 y k * exactForm he ξ y k ∂frameVolume e := by
  have hθ : Continuous fun y k => ((g y)⁻¹ * frameDeriv e k g y).im :=
    continuous_pi fun k => Complex.continuous_im.comp
      ((hg.1.continuous.inv₀ fun y h => by simpa [h] using hg.2 y).mul
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1).continuous)
  have h (y : Y) : ∑ k, (gaugeField he u g x).1 y k * exactForm he ξ y k =
      ∑ k, exactForm he ξ y k * x.1 y k -
        2 * ∑ k, exactForm he ξ y k * ((g y)⁻¹ * frameDeriv e k g y).im := by
    simp only [gaugeField, Fin.sum_univ_three]
    ring
  simp only [h]
  rw [integral_sub (integrable_exactForm_mul hξ hx.1.continuous)
    ((integrable_exactForm_mul hξ hθ).const_mul 2), integral_const_mul,
    integral_exactForm_mul_eq_zero hξ hg, mul_zero, sub_zero]
  simp only [mul_comm]

/-- The gradient of the cosine of the pairing with an exact two-form is tame. -/
theorem isTame_sin_exactForm
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) {ξ : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) :
    IsTame he u fun x =>
      (-(4 * Real.sin (∫ y, ∑ k, x.1 y k * exactForm he ξ y k ∂frameVolume e)) • exactForm he ξ,
        0) := by
  have h := (IsPhaseFunction.form (e := e) (L := ℝ) (ν := fun _ => exactForm he ξ)
    ((contMDiff_exactForm hξ).comp contMDiff_snd)).isTame he ⟨hu, hu0⟩ (isCompact_singleton (x := 0))
      (m := Measure.dirac 0) fun g hg x hx => by
        simp only [integral_exactForm_mul_gaugeField hξ hg hx]
  convert h using 2 with x
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp [cosineGradient]
    ring
  · simp [cosineGradient]

omit [T2Space Y] [Nonempty Y] in
/-- The sine of the pairing with an exact two-form is not affine unless the two-form vanishes. -/
theorem exists_sin_integral_exactForm_eq {ξ : Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (h0 : exactForm he ξ ≠ 0) :
    ∃ x : Field Y, IsSmoothField x ∧
      Real.sin (∫ y, ∑ k, x.1 y k * exactForm he ξ y k ∂frameVolume e) = 1 ∧
        Real.sin (∫ y, ∑ k, ((2 : ℝ) • x).1 y k * exactForm he ξ y k ∂frameVolume e) = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set b := exactForm he ξ with hb
  have hbc : Continuous b := (contMDiff_exactForm hξ).continuous
  have hc : Continuous fun y => ∑ k, b y k * b y k := by fun_prop
  have hn (y : Y) : 0 ≤ ∑ k, b y k * b y k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hpos : 0 < ∫ y, ∑ k, b y k * b y k ∂frameVolume e := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hn (x := y) ?_
    exact (Finset.sum_pos' (fun k _ => mul_self_nonneg _)
      ⟨k, Finset.mem_univ k, mul_self_pos.2 hk⟩).ne'
  set c := ∫ y, ∑ k, b y k * b y k ∂frameVolume e
  have hr (r : ℝ) : ∫ y, ∑ k, (r • b) y k * b y k ∂frameVolume e = r * c := by
    rw [← integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  refine ⟨((Real.pi / 2 / c) • b, 0), ⟨?_, contMDiff_const⟩, ?_, ?_⟩
  · exact (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ)) (c := Real.pi / 2 / c)).smul
      (contMDiff_exactForm hξ)
  · rw [hr, div_mul_cancel₀ _ hpos.ne', Real.sin_pi_div_two]
  · simp only [Prod.smul_fst, smul_smul]
    rw [hr, mul_assoc, div_mul_cancel₀ _ hpos.ne', mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]

end MonopoleFloer
