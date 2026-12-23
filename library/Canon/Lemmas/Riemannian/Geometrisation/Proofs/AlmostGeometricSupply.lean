/-
Almost geometric metrics of a closed manifold from the flow with surgery.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HorizonSupply
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeNeighbourhoods.Horizon
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.FlowSupply
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BlowUpCanonical

/-!
# Almost geometric metrics from the flow with surgery

The solutions with surgery exist to every horizon and their canonical neighbourhoods are proved,
so a closed orientable irreducible 3-manifold with infinite fundamental group has almost geometric
metrics of every level.

## Main results

* `Geometrisation.exists_almostGeometric_supply`: almost geometric metrics from the flow.
-/

open Bundle Set MeasureTheory Function
open scoped Manifold ContDiff
open Manifold3 (IsIrreducible)
open Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

/-- **The metrics from the flow.**  A closed orientable irreducible 3-manifold with infinite
fundamental group has, for radii and bounds of its own, almost geometric metrics of every level and
hardly larger volume than a metric with `R ≥ -6`. -/
theorem exists_almostGeometric_supply
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : IsIrreducible M) (x : M)
    (hinf : Infinite (FundamentalGroup M x)) :
    ∃ (θ rbar : ℕ → ℝ) (K : ℕ → ℕ → ℝ), (∀ j, 0 < θ j) ∧ (∀ j, 0 < rbar j) ∧
      ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g θ rbar K k := by
  have hcore := exists_eventually_isCanonicalAt.{0}
  obtain ⟨ε₁, hε₁, hflow⟩ := exists_horizon_solutions hcore
  obtain ⟨ε₂, hε₂, hsup⟩ := exists_supply_of_horizon.{0}
  obtain ⟨ε₃, hε₃, hcan⟩ := exists_canonicalBack hcore
  have hε : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  obtain ⟨C₀, hC₀⟩ := hflow _ ⟨hε, min_le_left _ _⟩
  exact hsup _ C₀ hε ((min_le_right _ _).trans (min_le_left _ _))
    (hcan _ C₀ hε ((min_le_right _ _).trans (min_le_right _ _))) (hC₀ hor hirr x hinf)

end Geometrisation

end
