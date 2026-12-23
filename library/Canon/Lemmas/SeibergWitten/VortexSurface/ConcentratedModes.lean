/-
The modes that border the equations along a curve are concentrated on it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CompactMean
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveBound
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMap
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCover

/-!
# Modes are concentrated on the curve

The variations of thin vortices under the translation by a normal field decay exponentially away
from the holomorphic curve of their centres. So they are bounded in the mean and concentrated on the
part of the curve where the normal field is not zero.

## Main result

* `SeibergWitten.VortexSurface.isConcentrated_unitMode`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω Z : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Fields with compact support that decay away from the curve. -/
private theorem exists_pathMean_le (hS : IsCurveSetting he u v Ω σ P B d foot R) {K : Set (ℝ × Y)}
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, σ p.1 p.2 = 0 → p ∈ Ω) {c : ℝ} (hc : 0 < c) {D : ℝ}
    (hD : 0 ≤ D) : ∃ C, ∀ ρ, 0 < ρ → ∀ f : ℝ → Y → SpinorPair,
      (∀ p ∉ K, f p.1 p.2 = 0) →
      (∀ t y, ‖f t y‖ ^ 2 ≤ D * ρ ^ 2 * Real.exp (-(c * ρ * ‖σ t y‖))) → pathMean e f ≤ C := by
  obtain ⟨C, hC, h⟩ := hS.isNormalSection.exists_integral_exp_le_of_isCompact
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
    hK hKΩ hc
  refine ⟨√(D * C), fun ρ hρ f hf0 hf => Real.sqrt_le_sqrt ?_⟩
  have := isFiniteMeasure_frameVolume he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun p hp => by
    rw [hf0 p hp, norm_zero, zero_pow two_ne_zero]]
  have h1 : Continuous fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) :=
    (continuous_const.mul hS.isNormalSection.contMDiff.continuous.norm).neg.rexp
  refine (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    ((h1.continuousOn.integrableOn_compact hK).const_mul (D * ρ ^ 2))
      (.of_forall fun p => hf p.1 p.2)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h ρ hρ) (by positivity)).trans_eq ?_
  field_simp

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
include he in
/-- Modes decay away from the curve. -/
private theorem exists_norm_mode_sq_le (hg : IsProfile κ g) (hκ : 0 < κ)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {N : ℝ → Y → ℍ[ℝ]} (hN : IsTestField Ω N) (s : ℝ) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ ρ, 0 < ρ → ∀ t y, ‖s • mode v e κ g ρ σ N t y‖ ^ 2 ≤
      D * ρ ^ 2 * Real.exp (-(c * ρ * ‖σ t y‖)) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_norm_modeValue_sq_le hg hκ
  have h1 : IsSmoothFunctionFamily fun t y => star (normalVector e σ t y (N t y)) * imQ (v t y) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (starQuaternionCLM.contMDiff.comp (contMDiff_normalVector he hσ hN.1))
        (imQCLM.contMDiff.comp hv)
  have h2 := hN.of_eq_zero (g := fun t y => star (normalVector e σ t y (N t y)) * imQ (v t y)) h1
    fun t y h => by simp [h, normalVector]
  obtain ⟨A, hA⟩ := h2.2.1.exists_bound_of_continuous h2.1.continuous
  obtain ⟨B, hB⟩ := hN.2.1.exists_bound_of_continuous hN.1.continuous
  refine ⟨c, s ^ 2 * (C * max A B ^ 2), hc, by positivity, fun ρ hρ t y => ?_⟩
  have h3 := h hρ.le (norm_nonneg (σ t y)) ((hA (t, y)).trans (le_max_left A B))
    ((hB (t, y)).trans (le_max_right A B))
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg s)).trans_eq ?_
  rw [mul_assoc c]
  ring

/-- **Modes are concentrated** along the curve, where their normal fields are not zero. -/
theorem isConcentrated_unitMode (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hZ : IsClosed Z ∧ Z ⊆ interior Ω) (hg : IsProfile κ g)
    (hκ : 0 < κ) {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, IsTestField univ (q i) ∧
      ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z) :
    IsConcentrated e σ Z fun i ρ => unitMode he u v κ g σ d foot (q i) ρ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hqs (i : Fin m) : IsTestField (curveRegion σ d foot Z) (spread σ d foot (q i)) :=
    isTestField_spread_of_mem hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection
      hS.isRetraction hS.exists_norm_le hZ.1 (hZ.2.trans interior_subset) (hq i).1 (hq i).2
  have hN (i : Fin m) := isTestField_normalField hn hS.contMDiff (hqs i)
  have h0 (i : Fin m) (ρ : ℝ) (p : ℝ × Y)
      (hp : p ∉ tsupport fun p : ℝ × Y => normalField he u v σ d foot (q i) p.1 p.2) :
      unitMode he u v κ g σ d foot (q i) ρ p.1 p.2 = 0 := by
    have h1 : normalField he u v σ d foot (q i) p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun p : ℝ × Y => normalField he u v σ d foot (q i) p.1 p.2) hp
    simp [unitMode, mode, modeValue, normalVector, h1]
  have hd (i : Fin m) (p : ℝ × Y)
      (hp : p ∈ tsupport fun p : ℝ × Y => normalField he u v σ d foot (q i) p.1 p.2)
      (hp0 : σ p.1 p.2 = 0) : p ∈ Ω := by
    have h1 := (hN i).2.2 hp (by rw [hp0, norm_zero]; exact hS.isRetraction.pos)
    rw [hS.isRetraction.eq_self p hp0] at h1
    exact interior_subset (hZ.2 h1)
  choose c D hc hD h1 using fun i =>
    exists_norm_mode_sq_le (he := he) hg hκ hS.contMDiff hσ.contMDiff (hN i)
      (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹
  refine ⟨fun i ρ hρ => ?_, ?_, fun χ hχ hχ0 => ?_⟩
  · have h2 : IsTestField univ (normalField he u v σ d foot (q i)) :=
      ⟨(hN i).1, (hN i).2.1, subset_univ _⟩
    have h3 := isTestField_mode hg (zero_lt_one.trans_le hρ) hn hn1 hS.contMDiff hS.dotProduct_self
      hσ.contMDiff hσ.imQ_mul h2
    exact h3.smul _
  · choose C hC using fun i => exists_pathMean_le hS (hN i).2.1 (hd i) (hc i) (hD i)
    obtain ⟨M, hM⟩ := Finite.exists_le C
    exact ⟨M, fun i ρ hρ => (hC i ρ (by linarith) _ (h0 i ρ) (h1 i ρ (by linarith))).trans (hM i)⟩
  · obtain ⟨K, hK⟩ := hS.exists_abs_sub_foot_le hσ hχ
    have hK' (i : Fin m) (ρ t : ℝ) (y : Y) (hy : unitMode he u v κ g σ d foot (q i) ρ t y ≠ 0) :
        |χ t y| ≤ K * ‖σ t y‖ := by
      obtain ⟨h2, h3, h4, -⟩ := (hqs i).foot_mem hS.isRetraction (p := (t, y)) fun h => hy (by
        simp [unitMode, mode, modeValue, normalVector, normalField, alphaPart, h])
      have h5 := hK t y h3
      rwa [hχ0 _ _ (h2 h3) h4, sub_zero] at h5
    choose C hC using fun i => exists_pathMean_le hS (hN i).2.1 (hd i) (half_pos (hc i))
      (D := (4 / c i * K) ^ 2 * D i) (mul_nonneg (sq_nonneg _) (hD i))
    obtain ⟨M, hM⟩ := Finite.exists_le C
    refine ⟨M, fun i ρ hρ => ?_⟩
    have hρ0 : 0 < ρ := by linarith
    refine le_trans (le_of_eq ?_) ((hC i ρ hρ0 (fun t y => ρ • χ t y •
      unitMode he u v κ g σ d foot (q i) ρ t y) (fun p hp => by rw [h0 i ρ p hp, smul_zero,
        smul_zero]) fun t y => ?_).trans (hM i))
    · rw [pathMean, pathMean]
      simp only [norm_smul ρ, mul_pow, integral_const_mul]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg ρ), Real.norm_of_nonneg hρ0.le]
    · by_cases hy : unitMode he u v κ g σ d foot (q i) ρ t y = 0
      · rw [hy, smul_zero, smul_zero, norm_zero, zero_pow two_ne_zero]
        have := hD i
        positivity
      · have h2 := pow_le_pow_left₀ (by positivity)
          (mul_exp_neg_le (half_pos (hc i)) (ρ * ‖σ t y‖)) 2
        rw [mul_pow _ (Real.exp _), mul_pow _ (Real.exp _), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          at h2
        have h3 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hK' i ρ t y hy) 2)
          (h1 i ρ hρ0 t y) (sq_nonneg _) (sq_nonneg _)
        have h4 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (mul_nonneg (sq_nonneg K) (hD i)) (sq_nonneg ρ))
        rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs (χ t y), Real.norm_eq_abs,
          sq_abs ρ]
        refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg ρ)).trans
          (le_of_eq_of_le ?_ (h4.trans_eq ?_))
        · ring_nf
        · ring_nf

end SeibergWitten.VortexSurface
