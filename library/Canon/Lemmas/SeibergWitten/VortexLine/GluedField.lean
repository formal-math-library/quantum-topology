/-
Fields that are vortices near closed orbits and the expansion of a vacuum off the orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SeriesBounds
import Canon.Lemmas.SeibergWitten.VortexLine.GluedSeries
import Canon.Lemmas.SeibergWitten.VortexLine.PairNorm
import Canon.Lemmas.SeibergWitten.VortexLine.ScaledFields
import Canon.Lemmas.SeibergWitten.VortexLine.TubeJets

/-!
# Vortices along closed orbits joined to the vacuum

We join vortices with the terms of formal solutions in linear tubes about closed orbits to the
expansion of the vacuum off the tubes.

## Main result

* `SeibergWitten.VortexLine.exists_glued_field`: the fields and the sizes of their derivatives.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.LargeField
open FarTopology.InstantonClosed (jetNorm jetNorm_add_le jetNorm_clm_le jetNorm_sum_le)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {κ : ℝ}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {q α : ι → ℂ → ℂ} {d : ι → ℕ}

include he in
/-- Fields that agree with the truncated formal solutions near the orbits and with the truncated
expansion of the vacuum off the tubes. -/
theorem exists_glued_field
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {X Z : ι → ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hXZ : ∀ i, IsFormalSolution κ (q i) (α i)
      (T i).period (T i).rotation (T i).shear (X i) (Z i))
    {a : ℕ → Y → Fin 3 → ℝ} {φ : ℕ → Y → ℍ[ℝ]} (ha : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k))
    (hφ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ k)) {x : MonopoleFloer.Field Y} {n : ℕ}
    (haφ : ∀ i p, ‖p.2‖ < (T i).radius → ∀ r,
      extendedSection (0, truncatedSeries a φ n r) (T i p) =
        (1 - (T i).cutoff p.2) • extendedSection (0, (x.1, √r • x.2)) (T i p)) (m : ℕ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∃ w : Extended Y, IsSmoothExtended w ∧
      (∀ i p, ‖p.2‖ < (T i).radius → extendedSection w (T i p) =
        (1 - (T i).cutoff p.2) • extendedSection (0, (x.1, (ρ * √(2 * κ)) • x.2)) (T i p) +
          (T i).cutoff p.2 • (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ p) ∧
      (∀ y, (∀ i, y ∉ (T i).image (T i).radius) → w.1 =ᶠ[𝓝 y] 0 ∧
        w.2.1 =ᶠ[𝓝 y] (truncatedSeries a φ n (2 * κ * ρ ^ 2)).1 ∧
        w.2.2 =ᶠ[𝓝 y] (truncatedSeries a φ n (2 * κ * ρ ^ 2)).2) ∧
      ∀ j, jetNorm e j (extendedSection (0, w.2)) ≤ C j * ρ ^ (j + 1) := by
  set E : ℝ → ι → Y → SpinorPair := fun ρ i => (T i).extend fun p =>
    (T i).cutoff p.2 • (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ p with hE
  have hr (i : ι) : 2 * (T i).radius / 3 < (T i).radius := by linarith [(T i).radius_pos]
  have hF (ρ : ℝ) (i : ι) : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (T i).cutoff p.2 • (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ p :=
    ((T i).contDiff_cutoff.comp contDiff_snd).smul ((T i).contDiff_nearField (h i).isVortex
      (fun k => ((hXZ i).isDecaying k).1) (fun k => ((hXZ i).isDecaying k).2) _ ρ)
  have hFp (ρ : ℝ) (i : ι) (t : ℝ) (z : ℂ) : (T i).cutoff z •
      (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ (t + (T i).period, z) =
      (T i).cutoff z • (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ (t, z) := by
    rw [LinearTube.nearField_add (hXZ i)]
  have hF0 (ρ : ℝ) (i : ι) (p : ℝ × ℂ) (hp : 2 * (T i).radius / 3 ≤ ‖p.2‖) : (T i).cutoff p.2 •
      (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ p = 0 := by
    rw [(T i).cutoff_eq_zero hp, zero_smul]
  have hEs (ρ : ℝ) (i : ι) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (E ρ i) :=
    (T i).contMDiff_extend he (hF ρ i) (hFp ρ i) (hr i) (hF0 ρ i)
  have hV (r : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞
      (extendedSection (0, truncatedSeries a φ n r)) := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun y => ∑ k ∈ Finset.range (n + 1), r⁻¹ ^ k • a k y :=
      contMDiff_finsetSum fun k _ => (contDiff_const_smul (r⁻¹ ^ k)).contMDiff.comp (ha k)
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun y => ∑ k ∈ Finset.range (n + 1), r⁻¹ ^ k • φ k y :=
      contMDiff_finsetSum fun k _ => (contDiff_const_smul (r⁻¹ ^ k)).contMDiff.comp (hφ k)
    exact contMDiff_extendedSection
      ⟨contMDiff_const, h1, (contDiff_const_smul √r).contMDiff.comp h2⟩
  choose C₁ hC₁ h1 using exists_jetNorm_truncatedSeries_le he ha hφ n
  choose C₂ h2 using fun i => (T i).exists_jetNorm_extend_le (W := SpinorPair) he (hr i)
  choose C₃ h3 using fun i => (h i).exists_norm_iteratedFDeriv_le (T i)
    (fun k => ((hXZ i).isDecaying k).1) (fun k => ((hXZ i).isDecaying k).2) m
  have hk : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨fun j => ‖dropMultiplier‖ * (C₁ j * √(2 * κ) + ∑ i, |C₂ i j| * |C₃ i j|), fun j => ?_,
    max 1 (√(2 * κ))⁻¹, fun ρ hρ => ?_⟩
  · have := hC₁ j
    positivity
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hsr : √(2 * κ * ρ ^ 2) = ρ * √(2 * κ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le, mul_comm]
  have hr1 : 1 ≤ 2 * κ * ρ ^ 2 := by
    rw [← Real.one_le_sqrt, hsr, ← div_le_iff₀ hk, one_div]
    exact (le_max_right _ _).trans hρ
  set V := extendedSection (0, truncatedSeries a φ n (2 * κ * ρ ^ 2)) with hVdef
  set W : Y → SpinorPair := V + ∑ i, E ρ i with hW
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W := by
    have h4 : ∑ i, E ρ i = fun y => ∑ i, E ρ i y := funext fun y => Finset.sum_apply _ _ _
    rw [hW, h4]
    exact (hV _).add (contMDiff_finsetSum fun i _ => hEs ρ i)
  refine ⟨extendedSection.symm W, isSmoothExtended_symm hWs, fun i p hp => ?_, fun y hy => ?_,
    fun j => ?_⟩
  · rw [LinearEquiv.apply_symm_apply, hW, Pi.add_apply, Finset.sum_apply, hVdef, haφ i p hp, hsr]
    exact congrArg _ (sum_extend_apply (F := fun i p => (T i).cutoff p.2 •
      (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ p) hd (hFp ρ i) hp)
  · have h4 : W =ᶠ[𝓝 y] V := by
      filter_upwards [glue_eventuallyEq (T := T) (V := 0) (F := fun i =>
        (T i).nearField κ (q i) (α i) (X i) (Z i) (m + 1) ρ)
        (fun i => LinearTube.nearField_add (hXZ i) _ _) hy] with z hz
      rw [glue, Pi.zero_apply, smul_zero, zero_add] at hz
      rw [hW, Pi.add_apply, Finset.sum_apply]
      exact (congrArg (V z + ·) hz).trans (add_zero _)
    have h5 : ∀ᶠ z in 𝓝 y, ((extendedSection.symm W).1 z, (extendedSection.symm W).2.1 z,
        (extendedSection.symm W).2.2 z) = (0, (truncatedSeries a φ n (2 * κ * ρ ^ 2)).1 z,
          (truncatedSeries a φ n (2 * κ * ρ ^ 2)).2 z) := by
      filter_upwards [h4] with z hz
      change ((extendedSection.symm fun _ => W z).1 z, (extendedSection.symm fun _ => W z).2.1 z,
        (extendedSection.symm fun _ => W z).2.2 z) = _
      rw [hz]
      change ((extendedSection.symm V).1 z, (extendedSection.symm V).2.1 z,
        (extendedSection.symm V).2.2 z) = _
      rw [hVdef, LinearEquiv.symm_apply_apply]
      rfl
    exact ⟨h5.mono fun z hz => congrArg Prod.fst hz, h5.mono fun z hz => congrArg (·.2.1) hz,
      h5.mono fun z hz => congrArg (·.2.2) hz⟩
  · have h4 : extendedSection (0, (extendedSection.symm W).2) = fun y => dropMultiplier (W y) := by
      funext y
      rw [extendedSection_snd, LinearEquiv.apply_symm_apply]
    have h5 : jetNorm e j V ≤ C₁ j * √(2 * κ) * ρ ^ (j + 1) := by
      refine (h1 j _ hr1).trans ?_
      rw [hsr, mul_comm ρ, ← mul_assoc]
      have := hC₁ j
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hρ1 j.succ_ne_zero) (by positivity)
    have h6 (i : ι) : jetNorm e j (E ρ i) ≤ |C₂ i j| * |C₃ i j| * ρ ^ (j + 1) := by
      refine (h2 i j _ (hF ρ i) (hFp ρ i) (hF0 ρ i) _ (h3 i j ρ hρ1)).trans ?_
      have h7 : 0 ≤ C₃ i j * ρ ^ (j + 1) := (norm_nonneg _).trans (h3 i j ρ hρ1 0 j.zero_le 0)
      rw [mul_assoc]
      refine mul_le_mul (le_abs_self _) ?_ h7 (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [h4, mul_assoc]
    refine (jetNorm_clm_le he dropMultiplier j hWs).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (jetNorm_add_le he j (hV _) ?_).trans ?_
    · have h7 : ∑ i, E ρ i = fun y => ∑ i, E ρ i y := funext fun y => Finset.sum_apply _ _ _
      rw [h7]
      exact contMDiff_finsetSum fun i _ => hEs ρ i
    · rw [add_mul, Finset.sum_mul]
      exact add_le_add h5 ((jetNorm_sum_le he j _ (hEs ρ)).trans
        (Finset.sum_le_sum fun i _ => h6 i))

end SeibergWitten.VortexLine
