/-
The gain of entropy along horns: on the middle spheres of necks and in the caps of surgery.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.Gain
import Canon.Lemmas.Riemannian.Surgery.Entropy.ScaleChartSource

/-!
# The gain of entropy on necks and caps

* `Riemannian.Surgery.exists_gain_of_necks_caps`: a function that lives at centres of necks
  and in caps of surgery gains half of `τ K` when `R ≥ K` where it lives, with a constant of the radius
  of the caps only.
* `Riemannian.Surgery.exists_gain_beyond_levels`: so the functions beyond the levels of a
  coordinate along horns gain as the non-collapsing of bubbling-off solutions asks.
-/

open scoped Manifold ContDiff
open Bundle Set Metric MeasureTheory

noncomputable section

namespace Riemannian.Surgery

universe u

open Coord (Space)

/-- **The gain of entropy on necks and caps.** -/
theorem exists_gain_of_necks_caps :
    ∃ ε₀ > (0 : ℝ), ∀ r : ℝ, ∃ δ₀ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
        [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
        (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
        (ε δ τ K : ℝ) (v : M → ℝ), ε ≤ ε₀ → δ ∈ Ioc 0 δ₀ → 0 < τ →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v →
        (∀ x, v x ≠ 0 → IsNeckCentre g ε x ∨ ∃ (Q : ℝ) (ψ : Space 3 → M) (z : Space 3),
          IsSurgeryCap g δ Q ψ ∧ 0 < Q ∧ ‖z‖ ≤ r ∧ ψ z = x) →
        (∀ x, v x ≠ 0 → K ≤ Global.scal g x) →
          (τ * K / 2 - C) * (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) +
            Real.negMulLog (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
              Global.entropySq g τ v := by
  obtain ⟨ε₀, hε₀, hneck⟩ := exists_isScaleChart_of_isNeck.{u}
  refine ⟨ε₀, hε₀, fun r => ?_⟩
  obtain ⟨δ₀, hδ₀, Λ, hΛ, hcap⟩ := exists_isScaleChart_of_isSurgeryCap.{u} r
  obtain ⟨C, hC, hgain⟩ := exists_gain_of_scaleChart.{u} 3 (by norm_num) (max 64 Λ)
    (le_max_of_le_left (by norm_num))
  refine ⟨δ₀, hδ₀, C, hC, fun M _ _ _ _ _ _ _ g ε δ τ K v hε hδ hτ hv hsupp hK =>
    hgain M g τ K v hτ hv (fun x hx => ?_) hK⟩
  rcases hsupp x hx with ⟨Q, φ, hφ, y, hy, rfl⟩ | ⟨Q, ψ, z, hψ, hQ, hz, rfl⟩
  · obtain ⟨χ, hχ⟩ := hneck g hφ hε y hy
    exact ⟨χ, hχ.mono (le_max_left _ _)⟩
  · obtain ⟨χ, hχ⟩ := hcap g hψ hδ.1 hδ.2 hQ z (mem_closedBall_zero_iff.2 hz)
    exact ⟨χ, hχ.mono (le_max_right _ _)⟩

/-- **The gain beyond the levels of a coordinate along horns.** If beyond the level `2j` there are
only centres of necks and caps of surgery, with `R₀ ρ^j ≤ R`, then the functions that vanish up to
it gain half of `τ R₀ ρ^j`, up to a constant of the radius of the caps. -/
theorem exists_gain_beyond_levels :
    ∃ ε₀ > (0 : ℝ), ∀ r : ℝ, ∃ δ₀ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
        [CompactSpace M] [T2Space M]
        (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
        (ε δ τ R₀ ρ : ℝ) (N : ℕ) (s : M → ℝ), ε ≤ ε₀ → δ ∈ Ioc 0 δ₀ → 0 < τ →
        (∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → R₀ * ρ ^ j ≤ Global.scal g x ∧
          (IsNeckCentre g ε x ∨ ∃ (Q : ℝ) (ψ : Space 3 → M) (z : Space 3),
            IsSurgeryCap g δ Q ψ ∧ 0 < Q ∧ ‖z‖ ≤ r ∧ ψ z = x)) →
        ∀ [MeasurableSpace M] [BorelSpace M], ∀ j ≤ N,
          ∀ v : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v → (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
            (τ * R₀ * ρ ^ j / 2 - C) * (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) +
              Real.negMulLog (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
                Global.entropySq g τ v := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_gain_of_necks_caps.{u}
  refine ⟨ε₀, hε₀, fun r => ?_⟩
  obtain ⟨δ₀, hδ₀, C, hC, hgain⟩ := h r
  refine ⟨δ₀, hδ₀, C, hC, fun M _ _ _ _ _ g ε δ τ R₀ ρ N s hε hδ hτ hs _ _ j hj v hv hv0 => ?_⟩
  have hlt : ∀ x, v x ≠ 0 → 2 * (j : ℝ) < s x := fun x hx => not_le.1 fun hle => hx (hv0 x hle)
  rw [mul_assoc τ]
  exact hgain M g ε δ τ (R₀ * ρ ^ j) v hε hδ hτ hv (fun x hx => (hs j hj x (hlt x hx)).2)
    fun x hx => (hs j hj x (hlt x hx)).1

end Riemannian.Surgery
