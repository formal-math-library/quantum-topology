/-
The distance from a holomorphic curve as a weight.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# The distance from the curve as a weight

Let the spinor of a vortex of width `ρ⁻¹` along the zeros of `σ` be large where `ρ |σ|` is. Then a
smooth function close to `|σ|` is a weight for the estimates of the linearised Seiberg-Witten
equations.

## Main result

* `SeibergWitten.VortexSurface.isMassiveWeight_sqrt`: the weight.
-/

open Manifold SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A smooth function close to the norm. -/
private theorem contDiff_sqrt_and_norm_fderiv_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (fun w : V => √(‖w‖ ^ 2 + c)) ∧
      ∀ w : V, ‖fderiv ℝ (fun w : V => √(‖w‖ ^ 2 + c)) w‖ ≤ 1 := by
  have h0 (w : V) : 0 < ‖w‖ ^ 2 + c := by positivity
  refine ⟨((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun w => (h0 w).ne', fun w => ?_⟩
  have h1 := Real.sqrt_pos.2 (h0 w)
  rw [(((hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const c).sqrt (h0 w).ne').fderiv, two_smul,
    ← two_smul ℝ, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg zero_le_two, one_div, mul_inv, mul_mul_mul_comm,
    inv_mul_cancel₀ two_ne_zero, one_mul, inv_mul_le_iff₀ h1, mul_one]
  exact Real.le_sqrt_of_sq_le (by linarith)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {σ A φ : ℝ → Y → ℍ[ℝ]} {K ρ : ℝ}

/-- **The distance from the curve is a weight.** -/
theorem isMassiveWeight_sqrt {K₁ : ℝ}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) (hρ : 1 ≤ ρ)
    (hσ0 : ∀ t y, ‖σ t y‖ + 1 ≤ K) (hσ1 : ∀ t y i, ‖pathDeriv e σ t y (unit i)‖ ≤ K)
    (hK : K₁ + 1 ≤ K) (h : ∀ t y, (t, y) ∈ Ω → K₁ ≤ ρ * ‖σ t y‖ → ρ ≤ K * ‖φ t y‖ ∧
      2 * ∑ i, ‖spinorDeriv he u A φ t y (unit i)‖ ≤ ‖φ t y‖ ^ 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => √(‖σ p.1 p.2‖ ^ 2 + (ρ ^ 2)⁻¹)) ∧
    IsMassiveWeight he u Ω K ρ A φ (fun t y => √(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨h1, h2⟩ := contDiff_sqrt_and_norm_fderiv_le (V := ℍ[ℝ]) (by positivity : 0 < (ρ ^ 2)⁻¹)
  refine ⟨h1.comp_contMDiff hσ, ⟨fun t y i hp => ⟨?_, ?_⟩, fun t y hp hw => h t y hp ?_⟩⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_left (by positivity)).2 ?_ |>.trans (hσ0 t y)
    have h3 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ)
    nlinarith [norm_nonneg (σ t y)]
  · rw [pathDeriv_comp (hσ.mdifferentiableAt (by simp)) (h1.differentiable (by simp) _)]
    refine ((fderiv ℝ (fun w : ℍ[ℝ] => √(‖w‖ ^ 2 + (ρ ^ 2)⁻¹)) (σ t y)).le_opNorm _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (h2 _)).trans (hσ1 t y i)
  · by_contra h3
    rw [not_le] at h3
    have h4 : 0 ≤ ρ * ‖σ t y‖ := by positivity
    have h5 : (ρ * |√(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹)|) ^ 2 = (ρ * ‖σ t y‖) ^ 2 + 1 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), mul_add, mul_inv_cancel₀ (by positivity),
        mul_pow]
    have h6 := pow_le_pow_left₀ (by linarith) hw 2
    have h7 := pow_lt_pow_left₀ h3 h4 two_ne_zero
    nlinarith

end SeibergWitten.VortexSurface
