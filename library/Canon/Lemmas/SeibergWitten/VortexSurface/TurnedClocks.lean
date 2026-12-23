/-
Modes of normal fields with compact support, and the complex structure.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceModes

/-!
# Modes of normal fields with compact support

Near a holomorphic curve with thin vortices there are modes for the normal fields of the curve. Two
normal fields, for example those of two clocks, may belong together for the complex structure. Then
so do their modes, up to a small error. The modes are small where their normal fields vanish.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_turnPair_add_le`
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_smul_unitMode_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open private exists_pathMean_smul_mode_sub_le from
  Canon.Lemmas.SeibergWitten.VortexSurface.CurveHessian
open private exists_cutoff from Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceModes
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The part of the curve near a compact set. -/
private theorem exists_isNormalSection (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) {S : Set (ℝ × Y)} (hS : IsCompact S)
    (hSΩ : S ⊆ interior Ω) : ∃ Ω', IsNormalSection he u v Ω' σ P B ∧
      ∀ q : ℝ → Y → ℍ[ℝ], IsTestField univ q → (∀ t y, σ t y = 0 → q t y ≠ 0 → (t, y) ∈ S) →
        IsTestField Ω' (spread σ d foot q) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨K, w, -, hK, hw, hwK⟩ := exists_cutoff (he := he) hS hSΩ
  have hwΩ (t : ℝ) (y : Y) (h : 0 < w t y) : (t, y) ∈ Ω := hK ((hwK t y).2.2.2 h.ne')
  refine ⟨_, h.isNormalSection_curveRegion hσ hw hwΩ, fun q hq hqS => ?_⟩
  refine isTestField_spread_of_mem hn hn1 h.contMDiff h.dotProduct_self h.isNormalSection
    h.isRetraction h.exists_norm_le (isClosed_le continuous_const hw.contMDiff.continuous)
      (fun p hp => hwΩ _ _ (one_pos.trans_le hp)) hq fun t y h0 h1 => ?_
  change 1 ≤ w t y
  rw [(hwK t y).2.2.1 (hqS t y h0 h1)]
  norm_num

/-- **The modes of normal fields** are small where the normal fields vanish. -/
theorem IsCurveSetting.exists_pathMean_smul_unitMode_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hg : IsProfile κ g) (hκ : 0 < κ) {S : Set (ℝ × Y)} (hS : IsCompact S) (hSΩ : S ⊆ interior Ω)
    {q : ℝ → Y → ℍ[ℝ]} (hq : IsTestField univ q) (hqS : ∀ t y, σ t y = 0 → q t y ≠ 0 → (t, y) ∈ S)
    {β : ℝ → Y → ℝ} (hβ : HasBoundedDerivs e β) (hqβ : ∀ t y, σ t y = 0 → β t y • q t y = 0) :
    ∃ C, ∀ ρ, 1 ≤ ρ →
      pathMean e (fun t y => β t y • unitMode he u v κ g σ d foot q ρ t y) ≤ C / ρ := by
  obtain ⟨Ω', hσ', hΩ'⟩ := exists_isNormalSection h hσ hS hSΩ
  choose D hD using fun k : Fin 4 => hβ.exists_norm_le [k]
  obtain ⟨D', hD'⟩ := Finite.exists_le D
  obtain ⟨C, -, hC⟩ := exists_pathMean_smul_mode_sub_le h.contMDiff_field h.field_ne_zero
    h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self hσ' hg hκ h.isRetraction
    h.exists_norm_le hβ.contMDiff ⟨D', fun t y k => (hD k t y).trans (hD' k)⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  have h1 (t : ℝ) (y : Y) : normalField he u v σ d foot (fun s z => β s z • q s z) t y = 0 := by
    have h2 : spread σ d foot (fun s z => β s z • q s z) t y = 0 := by
      by_cases ht : ‖σ t y‖ < d
      · rw [spread, hqβ _ _ (h.isRetraction.eq_zero (t, y) ht), smul_zero]
      · rw [spread, tubeCutoff_eq_zero h.isRetraction.pos (by linarith [h.isRetraction.pos]),
          zero_smul]
    rw [normalField, h2, ← alphaMap_apply, map_zero]
  have h2 (ρ t : ℝ) (y : Y) : β t y • unitMode he u v κ g σ d foot q ρ t y =
      N • (β t y • mode v e κ g ρ σ (normalField he u v σ d foot q) t y -
        mode v e κ g ρ σ (normalField he u v σ d foot fun s z => β s z • q s z) t y) := by
    have h3 : mode v e κ g ρ σ (normalField he u v σ d foot fun s z => β s z • q s z) t y = 0 := by
      rw [mode, h1, normalVector_eq_adjoint (t, y), map_zero, star_zero, zero_mul]
      simpa using modeValue_smul (κ := κ) (g := g) (ρ := ρ) ‖σ t y‖ 0 0 0
    rw [unitMode, ← hN, h3, sub_zero, smul_comm]
  refine ⟨|N| * (C * √(curveIntegral e σ foot fun t y => ‖q t y‖ ^ 2)), fun ρ hρ => ?_⟩
  simp only [h2, pathMean_const_smul]
  refine (mul_le_mul_of_nonneg_left (hC ρ q hρ hq (hΩ' q hq hqS)) (abs_nonneg N)).trans_eq ?_
  ring

/-- **The modes of complex linear normal fields**: if `q'` is `-q n` on the curve, then the mode of
`q'` is minus the complex structure on the mode of `q`, up to a small error. -/
theorem IsCurveSetting.exists_pathMean_turnPair_add_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ) {S : Set (ℝ × Y)}
    (hS : IsCompact S) (hSΩ : S ⊆ interior Ω) {q q' : ℝ → Y → ℍ[ℝ]} (hq : IsTestField univ q)
    (hqS : ∀ t y, σ t y = 0 → q t y ≠ 0 → (t, y) ∈ S)
    (hqq' : ∀ t y, σ t y = 0 → q' t y = -(q t y * imQ (direction he u y))) :
    ∃ C, ∀ ρ, 1 ≤ ρ → pathMean e (fun t y =>
      turnPair (v t y) (direction he u y) (unitMode he u v κ g σ d foot q ρ t y) +
        unitMode he u v κ g σ d foot q' ρ t y) ≤ C / ρ := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨Ω', hσ', hΩ'⟩ := exists_isNormalSection h hσ hS hSΩ
  obtain ⟨C, -, hC⟩ := exists_pathMean_turnPair_mode_sub_le hn hn1 h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self hσ' h.isRetraction h.exists_norm_le hg hκ
  obtain ⟨N, hN⟩ : ∃ N, N = (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  have h1 (t : ℝ) (y : Y) : normalField he u v σ d foot q' t y =
      -normalField he u v σ d foot (fun s z => q s z * imQ (direction he u z)) t y := by
    have h2 : spread σ d foot q' t y =
        -spread σ d foot (fun s z => q s z * imQ (direction he u z)) t y := by
      rw [spread, spread, ← smul_neg]
      by_cases ht : ‖σ t y‖ < d
      · rw [hqq' _ _ (h.isRetraction.eq_zero (t, y) ht)]
      · rw [tubeCutoff_eq_zero h.isRetraction.pos (by linarith [h.isRetraction.pos]), zero_smul,
          zero_smul]
    rw [normalField, normalField, h2, ← alphaMap_apply, ← alphaMap_apply, map_neg]
  have h2 (ρ t : ℝ) (y : Y) :
      turnPair (v t y) (direction he u y) (unitMode he u v κ g σ d foot q ρ t y) +
        unitMode he u v κ g σ d foot q' ρ t y =
      N • (turnPair (v t y) (direction he u y)
          (mode v e κ g ρ σ (normalField he u v σ d foot q) t y) -
        mode v e κ g ρ σ (normalField he u v σ d foot fun s z =>
          q s z * imQ (direction he u z)) t y) := by
    have h3 : mode v e κ g ρ σ (normalField he u v σ d foot q') t y =
        -mode v e κ g ρ σ (normalField he u v σ d foot fun s z =>
          q s z * imQ (direction he u z)) t y := by
      rw [mode, h1, normalVector_eq_adjoint (t, y), map_neg, ← normalVector_eq_adjoint (t, y),
        star_neg, neg_mul, mode]
      simpa using modeValue_smul (κ := κ) (g := g) (ρ := ρ) ‖σ t y‖ (-1) _ _
    have h4 (V : SpinorPair) : turnPair (v t y) (direction he u y) (N • V) =
        N • turnPair (v t y) (direction he u y) V :=
      pair_ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _)
    rw [unitMode, unitMode, ← hN, h3, h4, smul_neg, smul_sub, sub_eq_add_neg]
  refine ⟨|N| * (C * √(curveIntegral e σ foot fun t y => ‖q t y‖ ^ 2)), fun ρ hρ => ?_⟩
  simp only [h2, pathMean_const_smul]
  refine (mul_le_mul_of_nonneg_left (hC ρ q hρ hq (hΩ' q hq hqS)) (abs_nonneg N)).trans_eq ?_
  ring

end SeibergWitten.VortexSurface
