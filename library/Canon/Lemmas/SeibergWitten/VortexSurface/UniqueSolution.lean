/-
Two solutions of the Seiberg-Witten equations near the same pair are equal.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.SolutionDifference

/-!
# Two solutions near the same pair are equal

On the product of the line with a closed three-manifold let the linearised Seiberg-Witten equations
satisfy uniform estimates at a connection and a spinor, and let fields fix the time of solutions.
If two solutions with the same time differ from this pair, after changes of gauge, by variations
whose slow means are small, then they are gauge equivalent.

## Main result

* `SeibergWitten.VortexSurface.exists_gaugeField_eq_of_isSlowlySmall`: such solutions are gauge
  equivalent at one time.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Two solutions near the same pair** that have the same time are gauge equivalent at one time,
if their differences from this pair are slowly small after suitable changes of gauge. -/
theorem exists_gaugeField_eq_of_isSlowlySmall (K : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ →
    128 * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (v n w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (ρ : ℝ)
      (A φ A₁ φ₁ A₂ φ₂ : ℝ → Y → ℍ[ℝ]) {m : ℕ} (W : Fin m → ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      Continuous (fun p : ℝ × Y => v p.1 p.2) → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      (∀ X ∈ ({A, φ, A₁, φ₁, A₂, φ₂} : Set (ℝ → Y → ℍ[ℝ])),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => X p.1 p.2) →
      IsUniformlyOnto he u v n τ ρ χ A φ → FixesTime he u K A φ W →
      (∀ t y, pathError he u w A₁ φ₁ t y = 0 ∧ pathError he u w A₂ φ₂ t y = 0) →
      (∀ R η : ℝ, ρ ≤ R → 0 < η → ∃ (θ₁ θ₂ : ℝ → Y → ℝ) (V₁ V₂ : ℝ → Y → SpinorPair),
        IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁ ∧ IsGaugeVariation he u A φ A₂ φ₂ θ₂ V₂ ∧
        (∀ X ∈ ({V₁, V₂} : Set (ℝ → Y → SpinorPair)), (∀ t y, ‖X t y‖ ≤ ρ ∧
          (|t| ≤ R → |(pathHessian he u 1 A φ X t y).fst.re| ≤ η)) ∧
          ∀ s, |s| ≤ R → windowFour e X s ≤ ρ ^ (τ - 1 / 2) ∧
            windowFour e (fastVariation he u v n χ X) s ≤ ρ ^ (τ - 1)) ∧
        ∀ i, |∫ p : ℝ × Y, ⟪W i p.1 p.2, V₁ p.1 p.2 - V₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          pathMean e (W i) * (δ * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V₁ p.1 p.2 - V₂ p.1 p.2‖ ^ 2
            ∂(volume.prod (frameVolume e))) + η)) →
      ∃ t, ∃ g ∈ gaugeGroup Y, gaugeField he u g (fun y => imPart (A₁ t y), φ₁ t) =
        (fun y => imPart (A₂ t y), φ₂ t) := by
  obtain ⟨δ, hδ, h⟩ := exists_windowMean_sub_le (he := he) hu hu0 K
  refine ⟨δ, hδ, fun τ hτ hτ1 => ?_⟩
  obtain ⟨C, h⟩ := h τ hτ hτ1
  refine ⟨max C 1, fun v n w χ ρ A φ A₁ φ₁ A₂ φ₂ m W hρ hv hv1 hs ho hW h0 hV => ?_⟩
  obtain ⟨hCρ, hρ1⟩ := max_le_iff.1 hρ
  refine exists_gaugeField_eq_of_isGaugeVariation (A := A) (φ := φ)
    (contMDiff_direction he u hu hu0) hu0 (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
    (hs _ (by simp)) fun ε hε => ?_
  obtain ⟨R, hRρ, hR⟩ : ∃ R, ρ ≤ R ∧ C * (√R * (1 / R) + ρ / √R) ≤ ε := by
    have hC : 0 < |C| * (1 + ρ) / ε + 1 := by positivity
    refine ⟨max ρ ((|C| * (1 + ρ) / ε + 1) ^ 2), le_max_left _ _, ?_⟩
    set R := max ρ ((|C| * (1 + ρ) / ε + 1) ^ 2)
    have hR0 : 0 < R := by positivity
    have h1 : |C| * (1 + ρ) / ε + 1 ≤ √R := Real.le_sqrt_of_sq_le (le_max_right _ _)
    have h2 : √R * (1 / R) + ρ / √R = (1 + ρ) / √R := by
      field_simp
      rw [Real.sq_sqrt hR0.le]
      ring
    rw [h2, mul_div_assoc']
    refine (div_le_iff₀ (by positivity)).2 ?_
    have h3 := mul_le_mul_of_nonneg_left h1 hε.le
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ 1 + ρ)
    have h5 : ε * (|C| * (1 + ρ) / ε + 1) = |C| * (1 + ρ) + ε := by field_simp
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨θ₁, θ₂, V₁, V₂, h₁, h₂, h3, h4⟩ := hV R (1 / R / 2) hRρ (by positivity)
  refine ⟨θ₁, θ₂, V₁, V₂, h₁, h₂, (h v n χ ρ R (1 / R) A φ W V₁ V₂ hCρ hRρ (by positivity) hv hv1
    (hs _ (by simp)) (hs _ (by simp)) h₁.contMDiff_variation h₂.contMDiff_variation ho hW
    (fun X hX => ⟨fun t y => ((h3 X hX).1 t y).1, (h3 X hX).2⟩) (fun i => (h4 i).trans ?_)
    fun t y ht => ?_).trans hR⟩
  · have h5 : 1 / R / 2 ≤ 1 / R := half_le_self (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (pathMean_nonneg (W i))
  · rw [h₁.pathHessian_add_pathQuadratic hu hu0 (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
      (hs _ (by simp)) (h0 t y).1, h₂.pathHessian_add_pathQuadratic hu hu0 (hs _ (by simp))
        (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp)) (h0 t y).2, sub_sub_sub_cancel_right]
    have h5 := ((h3 V₁ (by simp)).1 t y).2 ht
    have h6 := ((h3 V₂ (by simp)).1 t y).2 ht
    refine (norm_sub_le _ _).trans ?_
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_fst, Quaternion.norm_coe, Quaternion.norm_coe,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith

end SeibergWitten.VortexSurface
