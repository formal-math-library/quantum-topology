/-
The explicit field for a perturbation of variable length, far from the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HarmonicForm
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# The explicit field far from the curve, for perturbations of variable length

For a perturbation `μ v`, with a unit field `v` and a positive function `μ`, the explicit field
along a holomorphic curve is near the vacuum, far from the curve.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_sub_harmonicForm_le`
-/

open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}

/-- **The explicit field far from the curve** is near the vacuum. -/
theorem IsNormalSection.exists_norm_sub_harmonicForm_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ : ℝ} (hκ : 0 < κ)
    (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hμ : IsSteady e μ) {m : ℝ} (hm : 0 < m)
    (hμm : ∀ t y, m ≤ μ t y) {f : ℂ → ℝ} (hf : IsProfile κ f) {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B) {c : ℝ} (hc : 0 < c) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ t y, c ≤ ‖σ t y‖ →
      let ψ := fun s z => (√(μ s z) / ‖σ s z‖) • σ s z
      ‖vortexForm he u v f ρ P σ t y + strengthForm e v μ t y - harmonicForm he u ψ t y‖ ≤ C / ρ ∧
      ‖√(μ t y) • vortexSpinor κ f ρ σ B t y - (ρ * √(2 * κ)) • ψ t y‖ ≤ C / ρ := by
  obtain ⟨C, ρ₀, h⟩ := hσ.exists_norm_sub_vacuumForm_le hn hn1 hv.contMDiff hv1 hκ hf hc
  obtain ⟨M, hM⟩ := hμ.exists_norm_le []
  refine ⟨max C (√M * C), max ρ₀ 0, fun ρ hρ t y hs => ?_⟩
  obtain ⟨h1, h2⟩ := h ρ ((le_max_left _ _).trans hρ) t y hs
  have hρ0 : 0 ≤ ρ := (le_max_right _ _).trans hρ
  have h0 : σ t y ≠ 0 := norm_pos_iff.1 (hc.trans_le hs)
  constructor
  · rw [← vacuumForm_add_strengthForm (hμ.contMDiff.mdifferentiableAt (by simp))
      (hm.trans_le (hμm t y)) (hσ.contMDiff.mdifferentiableAt (by simp)) (hσ.imQ_mul t y) h0,
      add_sub_add_right_eq_sub]
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hρ0)
  · have h3 : √(μ t y) • vortexSpinor κ f ρ σ B t y -
        (ρ * √(2 * κ)) • (√(μ t y) / ‖σ t y‖) • σ t y =
          √(μ t y) • (vortexSpinor κ f ρ σ B t y - (ρ * √(2 * κ) / ‖σ t y‖) • σ t y) := by
      module
    rw [h3, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans (hM t y))) h2 (norm_nonneg _)
      (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hρ0

end SeibergWitten.VortexSurface
