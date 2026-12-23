/-
Forms on shrinking clusters at a seam carry no mass when their flat limit integrates to zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Concentration
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamScales

/-!
# Forms on shrinking clusters

Let `y` be relative coordinates of clusters at a seam and `w` the other coordinates.  Seen at
radius `r`, that is at configurations `(w, r y)` with widths `r σ`, let the integrand be the value
on a frame of a form in configuration and width.  Suppose that on velocities which respect heights
and separations this form is bounded and tends uniformly to a flat form as `r → 0`, and that the
flat integrand of width one integrates to zero in `y`.  Then near `y = 0` the integrand carries no
mass as the width tends to zero.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_negligible`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Metric Function
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {J K : Type*} [Fintype J] [Fintype K] {N : ℕ}

/-- Almost everywhere no height and no separation vanishes. -/
theorem ae_scales_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] {H : J → X →L[ℝ] ℝ} {D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0) :
    ∀ᵐ z ∂μ, (∀ j, H j z ≠ 0) ∧ ∀ a, D a z ≠ 0 := by
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X →L[ℝ] F), f ≠ 0 →
      ∀ᵐ z ∂μ, f z ≠ 0 := fun {F} _ _ f hf => by
    have hker : LinearMap.ker (f : X →ₗ[ℝ] F) ≠ ⊤ := fun h0 => hf (ContinuousLinearMap.ext
      fun z => by simpa using DFunLike.congr_fun (LinearMap.ker_eq_top.1 h0) z)
    rw [ae_iff]
    exact le_antisymm ((measure_mono fun z hz => by simpa using hz).trans_eq
      (Measure.addHaar_submodule μ _ hker)) bot_le
  filter_upwards [ae_all_iff.2 fun j => key (H j) (hH j), ae_all_iff.2 fun a => key (D a) (hD a)]
    with z h1 h2
  exact ⟨h1, h2⟩

variable {H : J → W × Y →L[ℝ] ℝ} {D : K → W × Y →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

/-- **No mass at clusters.**  The constant `C` fixes the velocities on which the forms `ω r` at
radius `r`, with flat limit `ω 0`, have to be bounded. -/
theorem exists_negligible (μ : Measure W) [μ.IsAddHaarMeasure] (ν : Measure Y)
    [ν.IsAddHaarMeasure] (e : Basis (Fin N) ℝ (W × Y)) (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0) :
    ∃ C, ∀ (S : Set W), IsCompact S → ∀ (r₀ : ℝ), 0 < r₀ →
      ∀ (ω : ℝ → (W × Y) × ℝ → ((W × Y) × ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ) (M : ℝ), 0 ≤ M →
      ∀ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) →
      ∀ (f : ℝ → W × Y → ℝ) (Φ : W × Y → ℝ),
        (∀ w ∈ S, ∀ y ∈ closedBall (0 : Y) 1, ∀ σ ∈ Ioc (0 : ℝ) 1,
          (∀ j, H j (w, y) ≠ 0) → (∀ a, D a (w, y) ≠ 0) → ∀ v : Fin N → (W × Y) × ℝ,
            (∀ i, IsSeamTame H D C (w, y) σ (v i)) →
              |ω 0 ((w, y), σ) v| ≤ M ∧
              ∀ r ∈ Ioc (0 : ℝ) r₀, |ω r ((w, y), σ) v - ω 0 ((w, y), σ) v| ≤ κ r) →
        (∀ w ∈ S, ∀ y ∈ closedBall (0 : Y) 1, ∀ σ ∈ Ioc (0 : ℝ) 1,
          (∀ j, H j (w, y) ≠ 0) → (∀ a, D a (w, y) ≠ 0) →
            (σ ^ finrank ℝ Y)⁻¹ * Φ (w, σ⁻¹ • y) = ω 0 ((w, y), σ) (fun i => (e i, 0)) ∧
            ∀ r ∈ Ioc (0 : ℝ) r₀,
              r ^ finrank ℝ Y * f (r * σ) (w, r • y) = ω r ((w, y), σ) (fun i => (e i, 0))) →
        AEStronglyMeasurable Φ ((μ.restrict S).prod ν) →
        (∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (f h) ((μ.restrict S).prod ν)) →
        (∀ᵐ w ∂μ.restrict S, ∫ y, Φ (w, y) ∂ν = 0) →
        ∀ χ : W × Y → ℝ, Continuous χ → HasCompactSupport χ → (∀ w, w ∉ S → ∀ y, χ (w, y) = 0) →
        ∀ θ : Y → ℝ, Continuous θ → (∀ y, |θ y| ≤ 1) → (∀ y, 1 < ‖y‖ → θ y = 0) →
        ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
          |∫ z, χ z * θ (r⁻¹ • z.2) * f h z ∂μ.prod ν| ≤ ε := by
  obtain ⟨C, g, -, hgS, hbound⟩ := exists_seamScaleBound H D (μ.prod ν) e
  refine ⟨C, fun S hS r₀ hr₀ ω M hM κ hκ f Φ hform hval hΦm hfm hzero χ hχ hχs hχS θ hθ hθ1 hθs
    ε hε => ?_⟩
  have hres : (μ.restrict S).prod ν = (μ.prod ν).restrict (S ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ S
  have hmeas : MeasurableSet (S ×ˢ (univ : Set Y)) := hS.measurableSet.prod MeasurableSet.univ
  have hbox : Bornology.IsBounded (S ×ˢ closedBall (0 : Y) 1) :=
    hS.isBounded.prod isBounded_closedBall
  obtain ⟨C', hC'⟩ := hgS _ hbox
  have hae : ∀ᵐ z ∂(μ.restrict S).prod ν, z.1 ∈ S ∧ (∀ j, H j z ≠ 0) ∧ ∀ a, D a z ≠ 0 := by
    rw [hres]
    filter_upwards [ae_restrict_mem hmeas,
      ae_restrict_of_ae (ae_scales_ne_zero (μ.prod ν) hH hD)] with z h1 h2
    exact ⟨h1.1, h2⟩
  have hgood : ∀ σ ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun z => (M + 1) * g σ z) unitTube
        ((μ.restrict S).prod ν) ∧
      ∫ z in unitTube, (M + 1) * g σ z ∂(μ.restrict S).prod ν ≤ (M + 1) * C' := fun σ hσ => by
    have hset : unitTube ∩ S ×ˢ univ = S ×ˢ closedBall (0 : Y) 1 := by
      ext z
      simp [unitTube, and_comm]
    rw [IntegrableOn, hres, Measure.restrict_restrict measurableSet_unitTube, hset]
    refine ⟨(hC' σ hσ).1.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC' σ hσ).2 (by linarith)
  have hflat : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂(μ.restrict S).prod ν, z ∈ unitTube →
      |(σ ^ finrank ℝ Y)⁻¹ * Φ (z.1, σ⁻¹ • z.2)| ≤ (M + 1) * g σ z := fun σ hσ => by
    filter_upwards [hae] with ⟨w, y⟩ ⟨hw, hHz, hDz⟩ hz
    have hy : y ∈ closedBall (0 : Y) 1 := hz.2
    obtain ⟨hg0, hle⟩ := hbound σ hσ (w, y) hHz hDz
    rw [(hval w hw y hy σ hσ hHz hDz).1]
    exact (hle _ M hM fun v hv => (hform w hw y hy σ hσ hHz hDz v hv).1).trans
      (mul_le_mul_of_nonneg_right (by linarith) hg0)
  have hκ' : Tendsto (fun r => |κ r|) (𝓝[>] 0) (𝓝 0) := by simpa using hκ.abs
  have hscaled : ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ h ∈ Ioc (0 : ℝ) r,
      ∀ᵐ z ∂(μ.restrict S).prod ν, z ∈ unitTube →
        |r ^ finrank ℝ Y * f h (z.1, r • z.2) -
          ((h / r) ^ finrank ℝ Y)⁻¹ * Φ (z.1, (h / r)⁻¹ • z.2)| ≤
            |κ r| * ((M + 1) * g (h / r) z) := fun r hr h hh => by
    have hσ : h / r ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hh.1 hr.1, (div_le_one hr.1).2 hh.2⟩
    filter_upwards [hae] with ⟨w, y⟩ ⟨hw, hHz, hDz⟩ hz
    have hy : y ∈ closedBall (0 : Y) 1 := hz.2
    obtain ⟨hg0, hle⟩ := hbound _ hσ (w, y) hHz hDz
    obtain ⟨h0, hr'⟩ := hval w hw y hy _ hσ hHz hDz
    rw [h0, ← mul_div_cancel₀ h hr.1.ne', hr' r hr, mul_div_cancel₀ h hr.1.ne']
    refine (hle (ω r ((w, y), h / r) - ω 0 ((w, y), h / r)) |κ r| (abs_nonneg _) fun v hv =>
      ((hform w hw y hy _ hσ hHz hDz v hv).2 r hr).trans (le_abs_self _)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg0 (by linarith)) (abs_nonneg _))
  obtain ⟨B, hB⟩ := hχ.bounded_above_of_compact_support hχs
  have huc := hχs.uniformContinuous_of_continuous hχ
  have hχc : ∀ δ', 0 < δ' → ∃ δ, 0 < δ ∧ ∀ w y, ‖y‖ ≤ δ → |χ (w, y) - χ (w, 0)| ≤ δ' :=
    fun δ' hδ' => by
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 huc δ' hδ'
    refine ⟨δ / 2, half_pos hδ, fun w y hy => (hd ?_).le⟩
    simpa [Prod.dist_eq] using hy.trans_lt (half_lt_self hδ)
  filter_upwards [eventually_abs_integral_cutOff_le hgood hΦm hflat hzero hr₀ hfm hκ' hscaled
    hχ.measurable (fun z => by simpa [Real.norm_eq_abs] using hB z) hχc hθ hθ1 hθs hε] with r hr
  filter_upwards [hr] with h hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  rw [hres]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  rw [hχS z.1 (fun h1 => hz ⟨h1, mem_univ _⟩) z.2, zero_mul, zero_mul]

end QuantisationTheory.BVBFV.ClusterLimit

end
