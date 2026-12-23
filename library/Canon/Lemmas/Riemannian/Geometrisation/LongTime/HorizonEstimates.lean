/-
The estimates of the long-time argument for the solutions on one horizon.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Bridge
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Induction
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.SolutionBase

/-!
# The estimates for the solutions on one horizon

The hypothesis on parabolic control of `Geometrisation.supply_of_estimates`, for the property
`Geometrisation.IsHorizonSolution` of the histories.

* `Geometrisation.exists_hasCurvatureControl_of_isHorizonSolution`: parabolic control, from the
  relative bound of the curvature.
-/

open Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

universe u

/-- **Parabolic control.** Solutions on a horizon have parabolic control with constants of the
volume ratio alone, given the relative bound of the curvature about controlled balls (`hrel`). -/
theorem exists_hasCurvatureControl_of_isHorizonSolution {ε C₀ : ℝ}
    (hrel : ∀ w A : ℝ, 0 < w → 0 < A → ∃ rbar K₂ : ℝ, 0 < rbar ∧
      ∀ (_k : ℕ) (D : HorizonData), ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0, ∃ θ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → IsHorizonSolution ε C₀ D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (A * r),
          Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2) :
    ∀ w : ℝ, 0 < w → ∃ rbar τ B θ : ℝ, 0 < rbar ∧ 0 < τ ∧ 0 < θ ∧ ∃ K : ℕ → ℝ,
      ∀ (k : ℕ) (D : HorizonData), ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → IsHorizonSolution ε C₀ D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
        H.HasCurvatureControl k w rbar τ B K ∧
        ∀ (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
          CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
            (Ici (-(r ^ 2)⁻¹)) →
          w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) x r) →
          ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
            H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z :=
  exists_hasCurvatureControl (fun _ D E P S H => IsHorizonSolution ε C₀ D E P S H)
    (fun D => D.C) (fun D => D.r) (fun D => zero_lt_one.trans_le D.one_le_C) (fun D => D.r_pos)
    (fun _ _ _ _ S _ h => ⟨h.C_nonneg, h.C_le, h.le_r, h.canonical S.finish⟩)
    (exists_parabolicControl (fun _ D E P => isTruncationStable_isHorizonSolution ε C₀ D E P)
      (fun _ _ E => ⟨E, fun _ _ _ h => ⟨h.exp_le, h.threshold_le⟩⟩) hrel)

end Geometrisation
