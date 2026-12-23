/-
The joined propagator between the sides in straight coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CrossIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.FlatComposite

/-!
# The joined propagator between the sides in straight coordinates

At a point mirrored to the second side and a point of the first the joined propagator in straight
coordinates is the propagator between the pieces in the coordinates of the sides.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.chartReading_eta_cross`
-/

open Metric Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta : P.PairForm n} {s₀ : G.S} {y₀ : P.M} {ψ : PointVector n → PointVector n}
  {L₂ L₁ : PointVector n →L[ℝ] PointVector n} {x₂ : P₂.M} {x₁ : P₁.M}
  {Φ₂ Φ₁ : PointVector n → PointVector n} {a₀ : SeamVector n} {ρ₂ ρ₁ : ℝ}
  (h₂ : IsSideCoordinates (G.fold ∘ Sum.inr) (seamPointSnd G) s₀ y₀ ψ L₂ x₂ Φ₂ a₀ ρ₂)
  (h₁ : IsSideCoordinates (G.fold ∘ Sum.inl) (seamPointFst G) s₀ y₀ ψ L₁ x₁ Φ₁ a₀ ρ₁)

include h₂ h₁ in
/-- **The joined propagator between the sides** in the coordinates of the sides. -/
theorem chartReading_eta_cross (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) {x y : PointVector n}
    (hx : x ∈ ball (seamInclusion a₀) ρ₂) (hx0 : 0 < x 0)
    (hy : y ∈ ball (seamInclusion a₀) ρ₁) (hy0 : 0 < y 0)
    (v : Fin n → PointVector n × PointVector n) :
    chartReading y₀ ψ eta (L₂ x, L₁ y) (fun i => (L₂ (v i).1, L₁ (v i).2)) =
      crossReading G c₁ c₂ x₂ x₁ (Φ₂ x, Φ₁ y)
        (fun i => (fderiv ℝ Φ₂ x (v i).1, fderiv ℝ Φ₁ y (v i).2)) := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, -⟩ := G.isCutAlong
  have hxi := h₂.interior x hx hx0
  have hyi := h₁.interior y hy hy0
  set q₂ := (extChartAt I x₂).symm (Φ₂ x)
  set q₁ := (extChartAt I x₁).symm (Φ₁ y)
  have hq₂ : q₂ ∉ range (seamPointSnd G) := by
    rintro ⟨s, hs⟩
    exact symm_ne_incl hxi (G.seam₂ s) hs.symm
  have hq₁ : q₁ ∉ range (seamPointFst G) := by
    rintro ⟨s, hs⟩
    exact symm_ne_incl hyi (G.seam₁ s) hs.symm
  have hf₂ : MDifferentiableAt I I (G.fold ∘ Sum.inr) q₂ :=
    (hπ.comp ContMDiff.inr).mdifferentiableAt (by simp)
  have hf₁ : MDifferentiableAt I I (G.fold ∘ Sum.inl) q₁ :=
    (hπ.comp ContMDiff.inl).mdifferentiableAt (by simp)
  have hr₂ := h₂.isLinearReading x ⟨hx, hx0.le⟩
  have hr₁ := h₁.isLinearReading y ⟨hy, hy0.le⟩
  refine Eq.trans ?_ ((congrArg (fun F : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
    F fun i => (fderiv ℝ Φ₂ x (v i).1, fderiv ℝ Φ₁ y (v i).2))
    (seamFibre_crossEdges_comp G c₁ c₂ hq₂ hq₁ ((tangentCoordChange I x₂ q₂ q₂).prodMap
      (tangentCoordChange I x₁ q₁ q₁)))).symm)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hJ.eta_cross q₂ q₁ hq₂ hq₁,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg₂ (fun (p : P.M × P.M) (w : Fin n → PointVector n × PointVector n) =>
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from eta p) w)
    (Prod.ext (hr₂.eq_on x hr₂.mem).2.2.symm (hr₁.eq_on y hr₁.mem).2.2.symm)
    (funext fun i => Prod.ext (hr₂.mfderiv_comp hf₂ (v i).1).symm
      (hr₁.mfderiv_comp hf₁ (v i).2).symm)

end QuantisationTheory.BVBFV.CrossPropagator

end
