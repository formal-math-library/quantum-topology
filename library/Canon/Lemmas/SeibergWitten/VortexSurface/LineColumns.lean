/-
Columns of the linearised Seiberg-Witten equations along solutions near approximate solutions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbySegment
import Canon.Lemmas.SeibergWitten.VortexSurface.PathColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.TransferredColumns

/-!
# Columns along solutions

Near an approximate solution of the Seiberg-Witten equations for a moving perturbation there is a
solution. If the formal adjoint of the linearised equations is bounded below together with some
columns at the approximate solution, then so it is at the solution.

## Main result

* `SeibergWitten.VortexSurface.exists_hasColumns_line`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Columns along solutions** near approximate solutions. -/
theorem exists_hasColumns_line : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ K τ₀ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k n : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
      (z : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ → τ₀ ≤ τ →
      IsMovingStart he u w v m K τ₀ ρ χ W A φ → IsNearbyLine he u v m τ ρ χ w A φ V z →
      HasColumns he u n A φ →
        HasColumns he u n (fun t y => imQ ((z t).1 y)) fun t => (z t).2 := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  borelize Y
  obtain ⟨N, hN, H⟩ := exists_isUniformlyOnto_segment (he := he) hu hu0
  refine ⟨N, hN, fun τ hτ hNτ => ?_⟩
  obtain ⟨ρ₀, H⟩ := H τ hτ hNτ
  refine ⟨max 1 ρ₀, fun ρ K τ₀ v m w χ k n W A φ V z hρ hτ₀ h hz hc => ?_⟩
  obtain ⟨hρ1, hρ⟩ := max_le_iff.1 hρ
  obtain ⟨θ, g, hg, hθ, hθA, hzA⟩ := hz.exists_gauge
  obtain ⟨C, hC⟩ := hz.exists_norm_pathDerivs_le []
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, _, isTame_zero_of_frame (he := he) hu hu0, univ,
    fun _ _ _ _ => trivial⟩
  refine (SliceDatum.hasColumns_of_segment (D := D) h.contMDiff_form h.contMDiff_spinor hz.contMDiff
    hC (K := ρ ^ (N * τ) * (1 + ρ ^ (-1 / 4 : ℝ))) (fun s hs U hU => ?_) hc).temporal hu hu0 hg hθ
      hθA hzA
  exact (H ρ K τ₀ v m w χ W A φ V z hρ hτ₀ h hz s hs).pathMean_le hu0 h.dotProduct_unit
    (one_pos.trans_le hρ1) hU

end SeibergWitten.VortexSurface
