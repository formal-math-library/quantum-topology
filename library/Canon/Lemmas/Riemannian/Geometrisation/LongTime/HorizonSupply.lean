/-
The supply of almost geometric metrics from the solutions on horizons.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HorizonEstimates
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LargeBall
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeEstimate
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.SupplyFromEstimates

/-!
# The supply from the solutions on horizons

`Geometrisation.supply_of_estimates` at the property `Geometrisation.IsHorizonSolution`: the
relative bound comes from canonical neighbourhoods about controlled centres, and with it parabolic
control and the almost hyperbolic balls at times of small drop of the volume; the bound at small
scales needs no hypothesis.

* `Geometrisation.exists_supply_of_horizon`: almost geometric metrics of every level.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

universe u

/-- **Supply.** For canonical neighbourhoods of small quality let the controlled balls of the
solutions on horizons have relative canonical neighbourhoods along their centres (`hcan`), and let
`M` begin such solutions to every horizon (`hflow`).  Then `M` has, for radii and bounds of `M`,
almost geometric metrics of every level and hardly larger volume. -/
theorem exists_supply_of_horizon :
    ∃ ε₀ > 0, ∀ ε C₀ : ℝ, 0 < ε → ε ≤ ε₀ →
    (∀ w A : ℝ, 0 < w → 0 < A → ∃ C K₁ τ₀ rbar : ℝ, 1 ≤ C ∧ 1 ≤ K₁ ∧ 0 < τ₀ ∧ 0 < rbar ∧
      ∀ D : HorizonData, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0, ∃ θ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → IsHorizonSolution ε C₀ D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        H.ForallBack (fun S' v z => S'.start < v →
          ∀ y ∈ Riemannian.ball (S'.metric v) z (A * r),
            K₁ / r ^ 2 ≤ Global.scal (S'.metric v) y → IsCanonicalAt (S'.metric v) ε C y)
          (S.finish - τ₀ * r ^ 2) x) →
    ∀ {M : Type u} [TopologicalSpace M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M],
    (∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∃ d > 0, ∀ _k : ℕ, ∀ T > 0, ∃ D : HorizonData, ∀ δ > 0, ∃ δ₁ ∈ Ioc 0 δ, ∃ E, ∀ h > 0,
      ∃ (P : SurgeryParams) (S : Stage.{u}) (H : History S),
        P.δ = δ₁ ∧ 0 < P.h ∧ P.h ≤ h ∧ S.finish = T ∧ H.IsBubblingOff P ∧
        H.CapsNonneg ∧ H.first.HasScalBound d 0 ∧
        H.first.volume 0 * (4 * d) ^ (-(3 : ℝ) / 2) ≤
          (Riemannian.volumeMeasure g₀).real univ ∧
        IsHorizonSolution ε C₀ D E P S H ∧
        H.ForallTimes fun A _ => ∃ e : M → A.space.carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
          Function.Injective e ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e x)) →
    ∃ (θ rbar : ℕ → ℝ) (K : ℕ → ℕ → ℝ), (∀ j, 0 < θ j) ∧ (∀ j, 0 < rbar j) ∧
      ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g θ rbar K k := by
  obtain ⟨ε₁, hε₁, hrel⟩ := exists_relative_estimate.{u}
  obtain ⟨ε₂, hε₂, hsmall⟩ := exists_global_estimate.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
    fun ε C₀ hε hle hcan {M} _ _ _ _ _ _ hflow => ?_⟩
  have hL5 := hrel ε C₀ hε (hle.trans (min_le_left _ _)) hcan
  let Base : ℕ → HorizonData → ℝ → SurgeryParams → ∀ S : Stage.{u}, History S → Prop :=
    fun _ D E P S H => IsHorizonSolution ε C₀ D E P S H
  have hL7 := exists_hasCurvatureControl_of_isHorizonSolution hL5
  -- the bound on the balls alone
  have hL9 := exists_isHyperbolicNear_of_estimates Base (fun w hw => by
    obtain ⟨rbar, τ, B, θ, hrbar, hτ, hθ, _, h⟩ := hL7 w hw
    refine ⟨rbar, τ, B, θ, hrbar, hτ, hθ, fun k D => ?_⟩
    obtain ⟨δ₀, hδ₀, h⟩ := h k D
    refine ⟨δ₀, hδ₀, fun E => ?_⟩
    obtain ⟨h₀, hh₀, h⟩ := h E
    exact ⟨h₀, hh₀, fun P S H h1 h2 h3 h4 h5 h6 => (h P S H h1 h2 h3 h4 h5 h6).2⟩)
    hL5 (exists_entropyData ε C₀)
  obtain ⟨c, rbar, K, hc, hrbar, hg⟩ :=
    supply_of_estimates (M := M) Base
      (fun _ D E P => isTruncationStable_isHorizonSolution ε C₀ D E P) hL7 hL5
      (hsmall ε C₀ hε (hle.trans (min_le_right _ _))) hL9 hflow
  exact ⟨fun j => c j ^ 3 / (j + 1), rbar, K,
    fun j => div_pos (pow_pos (hc j).1 3) (by positivity), hrbar, hg⟩

end Geometrisation
