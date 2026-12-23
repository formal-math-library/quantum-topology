/-
The size of the explicit field along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# The size of the vortex along a curve

The vortex of width `ρ⁻¹` along a normal section has a connection and a spinor of size `ρ`.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_vortex_le`
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- **The size of the vortex**: its connection and its spinor are not larger than `ρ`. -/
theorem IsNormalSection.exists_norm_vortex_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {κ : ℝ} (hκ : 0 < κ) {g : ℂ → ℝ} (hg : IsProfile κ g)
    {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B) :
    ∃ C : ℝ, ∀ ρ, 1 ≤ ρ → ∀ t y,
      ‖vortexForm he u v g ρ P σ t y‖ ≤ C * ρ ∧ ‖vortexSpinor κ g ρ σ B t y‖ ≤ C * ρ := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨max (13 * C * K) (√(2 * κ) * C + √(κ / 2) * C ^ 2 * K), fun ρ hρ t y => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le)
    have h1 := abs_inner_vortexForm_le hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hC hK hρ t y
      (vortexForm he u v g ρ P σ t y)
    rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (by positivity)] at h1
    rcases (norm_nonneg (vortexForm he u v g ρ P σ t y)).eq_or_lt with h2 | h2
    · rw [← h2]
      positivity
    · exact le_of_mul_le_mul_right h1 h2
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0.le)
    have h1 := mul_le_mul_of_nonneg_left (hC.radius_mul_exp_le hr) (Real.sqrt_nonneg (2 * κ))
    have h2 := hC.one_sub_mul_exp_neg_le_const hr
    have h3 := hC.one_sub_mul_exp_neg_nonneg hr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc √(κ / 2),
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h3), add_mul]
    refine add_le_add ?_ ?_
    · refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right h1 hρ0.le)
      ring
    · refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (hK.norm_spinor_le t y)
        (norm_nonneg _) (by positivity)).trans (le_mul_of_one_le_right (by positivity) hρ)

end SeibergWitten.VortexSurface
