/-
The linearised Seiberg-Witten equations on the segment from an approximate solution to a solution.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbySegment

/-!
# Rigid segments

An approximate solution of the Seiberg-Witten equations on the product of the line with a
three-manifold and a solution near it are the ends of a segment of connections and spinors. We say
that the segment is rigid if the linearised equations are onto everywhere on it, and given fields
control their kernels.

## Main definition

* `SeibergWitten.VortexSurface.IsRigidSegment`

## Main result

* `SeibergWitten.VortexSurface.exists_isRigidSegment`: **the segments to nearby solutions** are
  rigid.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The linearised equations are onto at all pairs between `(A, φ)` and `(A, φ) + V`, and the
products with the fields `W i` control their kernels. -/
def IsRigidSegment {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair)
    (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1,
    let A' t y := A t y - 2 * star (s • V t y).fst
    let φ' t y := φ t y + (s • V t y).snd
    (∃ C : ℝ, ∀ F : ℝ → Y → SpinorPair, IsTestField univ F →
      pathMean e F ≤ C * pathMean e (pathHessian he u (-1) A' φ' F)) ∧
    ∃ C : ℝ, ∀ F : ℝ → Y → SpinorPair, IsTestField univ F →
      pathMean e F ≤ C * (pathMean e (pathHessian he u 1 A' φ' F) +
        ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖)

/-- **The segments from approximate solutions to solutions near them are rigid**, if the exponents
are small. -/
theorem exists_isRigidSegment {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ N : ℝ, 0 < N ∧ ∀ K τ : ℝ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
      ∀ (ρ τ₀ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
        (W : Fin k → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
        (z : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ → τ₀ ≤ τ →
        IsMovingStart he u w v m K τ₀ ρ χ W A φ → IsNearbyLine he u v m τ ρ χ w A φ V z →
          IsRigidSegment he u W A φ V := by
  obtain ⟨N, -, H⟩ := exists_isUniformlyOnto_segment (he := he) hu hu0
  refine ⟨max N 128, by positivity, fun K τ hτ hNτ => ?_⟩
  obtain ⟨ρ₁, H₁⟩ := H τ hτ ((mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le).trans hNτ)
  obtain ⟨ρ₂, H₂⟩ := exists_pathMean_le_segment (he := he) hu hu0 K hτ
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le).trans hNτ)
  refine ⟨max 1 (max ρ₁ ρ₂), fun ρ τ₀ v m w χ k W A φ V z hρ hτ₀ h hz s hs => ?_⟩
  obtain ⟨hρ, hρ₁, hρ₂⟩ : 1 ≤ ρ ∧ ρ₁ ≤ ρ ∧ ρ₂ ≤ ρ := by simpa using hρ
  exact ⟨⟨_, fun F hF => (H₁ ρ K τ₀ v m w χ W A φ V z hρ₁ hτ₀ h hz s hs).pathMean_le hu0
    h.dotProduct_unit (by linarith) hF⟩, H₂ ρ τ₀ v m w χ W A φ V z hρ₂ hτ₀ h hz s hs⟩

end SeibergWitten.VortexSurface
