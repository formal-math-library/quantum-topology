/-
Solutions of the Seiberg-Witten equations near approximate solutions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates

/-!
# Solutions near approximate solutions

An approximate solution of the Seiberg-Witten equations on the product of the line with a closed
three-manifold, for which the linearised equation is uniformly onto, has solutions nearby. We define
these solutions as paths of pairs on the three-manifold.

## Main definitions

* `SeibergWitten.VortexSurface.IsNearbyLine`: these solutions.
* `SeibergWitten.VortexSurface.IsNearbyEnd`: such solutions that do not change in time.

## Main results

* `SeibergWitten.VortexSurface.IsNearbyLine.gaugeField`: gauge transforms of them.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The path `z` is a gauge transform of the solution `(A, φ) + V` of the equations with the
perturbation `w`, which converges at both ends. The variation `V` is small, and at this solution the
linearised equation is uniformly onto. -/
structure IsNearbyLine (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (τ ρ : ℝ) (χ : ℝ → Y → ℝ)
    (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
    (z : ℝ → MonopoleFloer.Field Y) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2
  exists_norm_pathDerivs_le (l : List (Fin 4)) : ∃ B, ∀ t y, ‖pathDerivs e V l t y‖ ≤ B
  norm_le (t : ℝ) (y : Y) : ‖V t y‖ ≤ ρ ^ (1 / 2 + τ)
  windowMean_le (s : ℝ) : windowMean e V s ≤ ρ ^ (τ - 1)
  isSlowlySmall : IsSlowlySmall he u v m τ ρ χ V
  isUniformlyOnto : IsUniformlyOnto he u v m τ ρ χ (fun t y => A t y - 2 * star (V t y).fst)
    fun t y => φ t y + (V t y).snd
  pathError_eq_zero (t : ℝ) (y : Y) : pathError he u w (fun t y => A t y - 2 * star (V t y).fst)
    (fun t y => φ t y + (V t y).snd) t y = 0
  exists_hasEnd (s : ℝ) (hs : s ∈ ({-1, 1} : Set ℝ)) : ∃ x : MonopoleFloer.Field Y,
    IsSmoothField x ∧ HasEnd e (fun y => imQ (x.1 y))
      (fun t y => A (s * t) y - 2 * star (V (s * t) y).fst) ∧
        HasEnd e x.2 fun t y => φ (s * t) y + (V (s * t) y).snd
  exists_gauge : ∃ (θ : ℝ → Y → ℝ) (g : Y → ℂ), g ∈ gaugeGroup Y ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
    (∀ t y, deriv (fun s => θ s y) t = (A t y - 2 * star (V t y).fst).re / 2) ∧
    ∀ t, z t = gaugeField he u g (gaugeField he u (fun y => exp (θ t y * I))
      (fun y => imPart (A t y - 2 * star (V t y).fst), fun y => φ t y + (V t y).snd))

variable (e) in
/-- The static pair `x` is the variation `V` of the static pair `(A, φ)`, and `V` is small. -/
structure IsNearbyEnd (τ ρ : ℝ) (A φ : Y → ℍ[ℝ]) (V : Y → SpinorPair) (x : MonopoleFloer.Field Y) :
    Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V
  form_eq (y : Y) : A y - 2 * star (V y).fst = imQ (x.1 y)
  spinor_eq (y : Y) : φ y + (V y).snd = x.2 y
  norm_le (y : Y) : ‖V y‖ ≤ ρ ^ (1 / 2 + τ)
  windowMean_le : windowMean e (fun _ => V) 0 ≤ ρ ^ (τ - 1)

/-- **Gauge transforms** of such paths are such paths. -/
theorem IsNearbyLine.gaugeField {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v m w : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}
    (h : IsNearbyLine he u v m τ ρ χ w A φ V z) (hu0 : ∀ y, u y ≠ 0) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) :
    IsNearbyLine he u v m τ ρ χ w A φ V fun t => MonopoleFloer.gaugeField he u g (z t) :=
  { h with
    exists_gauge := by
      obtain ⟨θ, g', hg', hθ, h1, h2⟩ := h.exists_gauge
      exact ⟨θ, _, mul_mem_gaugeGroup hg' hg, hθ, h1, fun t => by
        rw [h2, gaugeField_gaugeField hu0 hg hg']⟩ }

end SeibergWitten.VortexSurface
