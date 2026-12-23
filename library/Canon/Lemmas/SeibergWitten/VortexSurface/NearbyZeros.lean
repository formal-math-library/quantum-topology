/-
The zeros of solutions near approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingTime
import Canon.Lemmas.SeibergWitten.VortexLine.ModelMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine

/-!
# The zeros of nearby solutions

Where the spinor of a solution near an approximate one is small, the approximate spinor is smaller
than that of the vacuum.

## Main result

* `SeibergWitten.VortexSurface.IsNearbyLine.norm_le_of_mem_smallSet`
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m w : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Gauge transformations preserve the length of the part `α`. -/
private theorem norm_alphaPart_gaugeField (hu0 : ∀ y, u y ≠ 0) {v₀ : Y → Fin 3 → ℝ} {γ : Y → ℂ}
    {y : Y} (hγ : ‖γ y‖ = 1) (x : MonopoleFloer.Field Y) :
    ‖alphaPart (v₀ y) (direction he u y) ((gaugeField he u γ x).2 y)‖ =
      ‖alphaPart (v₀ y) (direction he u y) (x.2 y)‖ := by
  change ‖alphaPath he u v₀ (fun _ => gaugeField he u γ x) 0 y‖ =
    ‖alphaPath he u v₀ (fun _ => x) 0 y‖
  rw [alphaPath_gaugeField, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) hγ]

/-- **At the zeros** of a solution near an approximate solution, the approximate spinor is smaller
than that of the vacuum. -/
theorem IsNearbyLine.norm_le_of_mem_smallSet (h : IsNearbyLine he u v m τ ρ χ w A φ V z)
    (hu0 : ∀ y, u y ≠ 0) {v₀ : Y → Fin 3 → ℝ} (hv₀ : ∀ y, v₀ y ⬝ᵥ v₀ y = 1) (hρ : 0 < ρ)
    {p : ℝ × Y} (hp : p ∈ smallSet he u v₀ fun t => ((z t).1, ρ⁻¹ • (z t).2)) :
    ‖ρ⁻¹ • alphaPart (v₀ p.2) (direction he u p.2) (φ p.1 p.2)‖ ≤ √(3 / 4) + ρ ^ (τ - 1 / 2) := by
  obtain ⟨t, y⟩ := p
  obtain ⟨θ, g, hg, -, -, hz⟩ := h.exists_gauge
  have h1 := direction_sq_add_sq_add_sq he u (hu0 y)
  have h2 : ‖alphaPart (v₀ y) (direction he u y) ((z t).2 y)‖ =
      ‖alphaPart (v₀ y) (direction he u y) (φ t y + (V t y).snd)‖ := by
    rw [hz t, norm_alphaPart_gaugeField hu0 (hg.2 y),
      norm_alphaPart_gaugeField hu0 (norm_exp_ofReal_mul_I _)]
  have h3 : ‖ρ⁻¹ • alphaPart (v₀ y) (direction he u y) ((z t).2 y)‖ ≤ √(3 / 4) := by
    have h3 : alphaPart (v₀ y) (direction he u y) (ρ⁻¹ • (z t).2 y) =
        ρ⁻¹ • alphaPart (v₀ y) (direction he u y) ((z t).2 y) := by
      simp only [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact smul_comm _ _ _
    exact Real.le_sqrt_of_sq_le (h3 ▸ le_of_lt hp)
  have h4 : ρ⁻¹ * ‖V t y‖ ≤ ρ ^ (τ - 1 / 2) := by
    refine inv_mul_le_of_le_mul₀ hρ.le (by positivity) ((h.norm_le t y).trans_eq ?_)
    rw [show 1 / 2 + τ = 1 + (τ - 1 / 2) by ring, Real.rpow_add hρ, Real.rpow_one]
  have h5 : alphaPart (v₀ y) (direction he u y) (φ t y) =
      alphaPart (v₀ y) (direction he u y) (φ t y + (V t y).snd) -
        alphaPart (v₀ y) (direction he u y) (V t y).snd := by
    simp only [alphaPart, mul_add, add_mul, ← smul_sub]
    congr 1
    abel
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le] at h3 ⊢
  rw [h2] at h3
  have h6 := norm_alphaPart_le (hv₀ y) (dotProduct_direction_self he u (hu0 y)) (V t y).snd
  have h7 := (norm_sub_le (alphaPart (v₀ y) (direction he u y) (φ t y + (V t y).snd)) _).trans
    (add_le_add le_rfl (h6.trans (WithLp.norm_snd_le _ (V t y))))
  rw [← h5] at h7
  exact ((mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 hρ.le)).trans_eq (mul_add ..)).trans
    (add_le_add h3 h4)

end SeibergWitten.VortexSurface
