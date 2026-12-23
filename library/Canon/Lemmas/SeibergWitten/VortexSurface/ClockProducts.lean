/-
The product of a variation with the field of a clock, in terms of modes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockRow

/-!
# Products with the fields of clocks

Near a holomorphic curve with thin vortices the product of a variation with the field of a clock is
a multiple of the product with the mode of its normal field, up to the linearised Seiberg-Witten
equations.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_mul_integral_clockField_add_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ : ℝ → Y → ℝ} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}

/-- Small fields with supports in a compact set have small means. -/
private theorem exists_pathMean_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {S : Set (ℝ × Y)} (hS : IsCompact S) : ∃ D, 0 ≤ D ∧ ∀ (U : ℝ → Y → SpinorPair) (c : ℝ), 0 ≤ c →
      (∀ t y, ‖U t y‖ ≤ c) → (∀ p ∉ S, U p.1 p.2 = 0) → pathMean e U ≤ c * D := by
  obtain ⟨f, hf, -, hfc, hf1⟩ :=
    exists_continuous_one_zero_of_isCompact hS isClosed_empty (disjoint_empty S)
  refine ⟨pathMean e fun t y => f (t, y), pathMean_nonneg _, fun U c hc hU hUS =>
    IsCompactPath.pathMean_le_mul he (g := fun t y => f (t, y)) ⟨f.continuous, hfc⟩ hc
      fun t y => ?_⟩
  by_cases hp : (t, y) ∈ S
  · rw [hf hp]
    simpa using hU t y
  · rw [hUS _ hp, norm_zero]
    positivity

/-- **The product with the field of a clock** is the product with the mode of its normal field, up
to the linearised equations and a small error. -/
theorem IsCurveSetting.exists_abs_mul_integral_clockField_add_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hbη : tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆ interior Ω) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ V →
      |ρ * (∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        2 * √(2 / κ) * √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
          ∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ b η) ρ p.1 p.2,
            V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        C * (pathMean e V / ρ + pathMean e (pathHessian he u 1 A φ V)) := by
  obtain ⟨C, ρ₀, h1⟩ := h.exists_clock hg hκ hμ hm hμm hμσ hb hbc hη hbη hσ
  have hF := isTestField_clockField (he := he) hb hbc hη
  obtain ⟨D, hD, h2⟩ := exists_pathMean_le he hF.2.1.isCompact
  refine ⟨|C| * (1 + D), max 1 ρ₀, by positivity, fun ρ A φ V hρ hA hφ hAφ hV => ?_⟩
  obtain ⟨hρ1, hρ0⟩ := max_le_iff.1 hρ
  obtain ⟨U, hU, hU1, h3⟩ := h1 ρ hρ0
  obtain ⟨-, h4⟩ := h3 A φ hA hφ hAφ
  have h5 := h4 V hV
  have hρ2 : 0 < ρ := one_pos.trans_le hρ1
  have hLV := hV.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ 1
  have hLU := hU.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ (-1)
  have h6 := integral_inner_pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ hU hV
    (-1)
  rw [neg_neg] at h6
  have h7 := h2 U (|C| / ρ) (by positivity) (fun t y => (hU1 t y).2.1.trans
    (div_le_div_of_nonneg_right (le_abs_self C) hρ2.le)) fun p hp => (hU1 p.1 p.2).2.2
      (image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => clockField he b η p.1 p.2) hp)
  have h8 := hU.isCompactPath.abs_integral_inner_le he hLV.isCompactPath
  simp only [inner_sub_left] at h5
  rw [integral_sub (hF.isCompactPath.integrable_inner he hV.isCompactPath)
    (hLU.isCompactPath.integrable_inner he hV.isCompactPath), h6] at h5
  have hv0 := pathMean_nonneg (e := e) V
  have hl0 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
  generalize ∫ p : ℝ × Y, ⟪U p.1 p.2, pathHessian he u 1 A φ V p.1 p.2⟫
    ∂(volume.prod (frameVolume e)) = I₁ at *
  generalize ∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V p.1 p.2⟫
    ∂(volume.prod (frameVolume e)) = I₂ at *
  generalize ∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ b η) ρ p.1 p.2,
    V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = I₃ at *
  generalize pathMean e (pathHessian he u 1 A φ V) = l at *
  generalize pathMean e V = x at *
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * √(2 / κ) * √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) := ⟨_, rfl⟩
  rw [← hN] at h5 ⊢
  have h9 : ρ * I₂ + N * I₃ = ρ * (I₂ - I₁) + N * I₃ + ρ * I₁ := by ring
  have h10 : |ρ * I₁| ≤ |C| * D * l := by
    rw [abs_mul, abs_of_pos hρ2]
    refine (mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_right h7 hl0))
      hρ2.le).trans_eq ?_
    field_simp
  have h11 : C / ρ * (x + l) ≤ |C| * (x / ρ + l) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, add_div]
    have h12 : l / ρ ≤ l := div_le_self hl0 hρ1
    exact mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
  rw [h9]
  refine (abs_add_le _ _).trans ((add_le_add (h5.trans h11) h10).trans ?_)
  have h12 : 0 ≤ |C| * D * (x / ρ) := by positivity
  linarith

end SeibergWitten.VortexSurface
