/-
The relative estimate of the curvature on the solutions on one horizon.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.GlobalBound
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeBound
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.SolutionBase

/-!
# The relative estimate on the solutions on one horizon

If every controlled ball that is not collapsed has, along the trajectory of its centre, canonical
neighbourhoods above a universal multiple of the inverse square of its radius, then its bound of
the curvature spreads to any fixed multiple of the radius, above the scale of surgery.  This is the
hypothesis on relative bounds of `Geometrisation.supply_of_estimates`.  Below the scale of
canonical neighbourhoods of the horizon the bound spreads from one point, with constants of the
horizon and of the ratio of the threshold to `h⁻²`.

* `Geometrisation.exists_relative_estimate`: the estimate.
* `Geometrisation.exists_global_estimate`: the estimate below the scale of the horizon.

Route: `Riemannian.Surgery.History.exists_scal_le_of_canonicalBack` at the centre, whose curvature
is at most `r⁻²` by the hypothesis on the ball; below the scale of the horizon,
`Riemannian.Surgery.exists_scal_le_of_le_r_of_threshold`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

universe u

/-- **The relative estimate.** For good necks, canonical neighbourhoods about the trajectories of
the centres of controlled balls, with constants of the volume ratio and the distance alone, give
the relative bound of the curvature with such constants. -/
theorem exists_relative_estimate :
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
      ∀ w A : ℝ, 0 < w → 0 < A → ∃ rbar K₂ : ℝ, 0 < rbar ∧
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
            Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2 := by
  obtain ⟨ε₀, hε₀, hspread⟩ := History.exists_scal_le_of_canonicalBack.{u}
  refine ⟨ε₀, hε₀, fun ε C₀ hε hεε hcan w A hw hA => ?_⟩
  obtain ⟨C, K₁, τ₀, rbar₁, hC, hK₁, hτ₀, hrbar₁, hcan⟩ :=
    hcan w (2 * (A + 6)) hw (by positivity)
  obtain ⟨rbar₂, hrbar₂, K₂, δ₁, hδ₁, θ₂, hθ₂, hspread⟩ :=
    hspread ε C A K₁ τ₀ hε hεε hC hA hK₁ hτ₀
  refine ⟨min rbar₁ rbar₂, K₂, lt_min hrbar₁ hrbar₂, fun _ D => ?_⟩
  obtain ⟨δ₀, hδ₀, hcan⟩ := hcan D
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun E => ?_⟩
  obtain ⟨h₀, hh₀, θ₁, hθ₁, hcan⟩ := hcan E
  refine ⟨h₀, hh₀, min θ₁ θ₂, lt_min hθ₁ hθ₂,
    fun P S H hδ hδle hh hhle hbo hsol _ _ x r hr hhr hrt hback hvol y hy => ?_⟩
  have hθ : ∀ θ, min θ₁ θ₂ ≤ θ → P.h < θ * r := fun θ hle =>
    hhr.trans_le (mul_le_mul_of_nonneg_right hle hr.le)
  have hrt' : ∀ b, min rbar₁ rbar₂ ≤ b → r ≤ b * √S.finish := fun b hle =>
    hrt.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  have hx := (hback x (mem_ball_self _ x hr)).scal_le (sub_le_self _ (sq_nonneg r))
  exact hspread hδ (hδle.trans (min_le_right _ _)) hh hbo hr (hrt' _ (min_le_right _ _))
    (hθ _ (min_le_right _ _)).le (hx.trans (by rw [inv_eq_one_div]; gcongr))
    (hcan P S H hδ (hδle.trans (min_le_left _ _)) hh hhle hbo hsol x r hr (hθ _ (min_le_left _ _))
      (hrt' _ (min_le_left _ _)) hback hvol) y hy

/-- **The estimate below the scale of the horizon.** For good necks, below the scale of canonical
neighbourhoods a bound of the curvature at a point spreads to any multiple of the radius, with
constants of the horizon and of the ratio of the threshold. -/
theorem exists_global_estimate :
    ∃ ε₀ > 0, ∀ ε C₀ : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ A : ℝ, 0 < A → ∀ (_k : ℕ) (D : HorizonData), ∃ δ₀ > 0, ∀ E, ∃ ρ rbar K₃ h₀ : ℝ,
        0 < ρ ∧ 0 < rbar ∧ 0 < h₀ ∧
        ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
          P.h ≤ h₀ → H.IsBubblingOff P → IsHorizonSolution ε C₀ D E P S H →
        ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
          (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ ρ → r ≤ rbar * √S.finish →
          Global.scal (S.metric S.finish) x ≤ (r ^ 2)⁻¹ →
          ∀ y ∈ Riemannian.ball (S.metric S.finish) x (A * r),
            Global.scal (S.metric S.finish) y ≤ K₃ / r ^ 2 := by
  obtain ⟨ε₀, hε₀, hbound⟩ := exists_scal_le_of_le_r_of_threshold.{u}
  refine ⟨ε₀, hε₀, fun ε C₀ hε hεε A _ _ D => ?_⟩
  obtain ⟨δ₀, hδ₀, hbound⟩ := hbound ε D.C A hε hεε D.one_le_C
  refine ⟨δ₀, hδ₀, fun E => ?_⟩
  obtain ⟨K, -, Φ, hΦ, hbound⟩ := hbound (max E 0) (le_max_right _ _)
  refine ⟨D.r, (√Φ)⁻¹, K, 1, D.r_pos, by positivity, one_pos,
    fun P S H hδ hδle hh _ hbo hsol _ _ x r hr hrρ hrt hx => ?_⟩
  have hfin : 0 ≤ S.finish := hbo.isValid.start_nonneg.trans S.start_lt_finish.le
  have hnow : HasCanonicalNeighbourhoods (S.metric S.finish) P.ε P.C P.r :=
    History.ForallTimes.last (hsol.canonical (S.finish + 1))
      (right_mem_Icc.2 S.start_lt_finish.le) (lt_add_one _)
  refine hbound hδ hδle hsol.ε_le hsol.C_nonneg hsol.C_le hbo (hsol.canonical _) hnow hr
    (hrρ.trans hsol.le_r) hh (hsol.threshold_le.trans ?_) ?_ hx
  · exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have h2 := pow_le_pow_left₀ hr.le hrt 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hΦ.le, Real.sq_sqrt hfin, ← div_eq_inv_mul,
      le_div_iff₀ hΦ] at h2
    linarith

end Geometrisation
