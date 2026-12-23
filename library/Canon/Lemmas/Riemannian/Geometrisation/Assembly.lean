/-
Assembly of the long-time argument: supply, thick limit, collapse.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.MinimalVolume

/-!
# Hyperbolisation from almost geometric metrics

The three inputs of the long-time argument and their combination: the flow with surgery turns a
metric with `R ≥ -6` into almost geometric ones of hardly larger volume; almost hyperbolic base
points of uniform volume give a hyperbolic metric or one with `R ≥ -6` of volume below the bound;
collapse at all points does not occur.

## Main results

* `Geometrisation.exists_hasConstantCurvature_of_almostGeometric`: the combination.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

namespace Geometrisation

/-- **Hyperbolisation from almost geometric metrics.** -/
theorem exists_hasConstantCurvature_of_almostGeometric {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {θ rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ}
    (hsupply : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g θ rbar K k)
    (hthick : ∀ (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (x : ℕ → M) (j : ℕ) (φ : ℕ → ℕ) (V : ℝ),
      StrictMono φ → (∀ n y, -6 ≤ Riemannian.Global.scal (g n) y) →
      (∀ n, (Riemannian.volumeMeasure (g n)).real univ ≤ V + 2 / (n + 1)) →
      (∀ n, θ j ≤ (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) (x n) 1) ∧
        IsHyperbolicNear (g n) (φ n) (x n)) →
      (∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p), Riemannian.HasConstantCurvature g' (-1)) ∨
      ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p), (∀ y, -6 ≤ Riemannian.Global.scal g' y) ∧
          (Riemannian.volumeMeasure g').real univ < V)
    (hcollapse : ∀ (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (φ : ℕ → ℕ) (V : ℝ), StrictMono φ →
      (∀ n, HasLocalControl (g n) (φ n) rbar K) → (∀ n x, IsThinAt (g n) n x) →
      (∀ n, (Riemannian.volumeMeasure (g n)).real univ ≤ V) → False) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  refine exists_hasConstantCurvature_of_minimal_volume
    (fun k g => IsAlmostGeometric g θ rbar K k) hsupply fun g V hscal hgeo hvol => ?_
  have hle : ∀ k n : ℕ, k ≤ n → (2 : ℝ) / (n + 1) ≤ 2 / (k + 1) := fun k n hkn => by
    gcongr
  rcases thick_or_collapse g hgeo with ⟨j, φ, x, hφ, hx⟩ | ⟨φ, hφ, hx⟩
  · exact hthick (fun n => g (φ n)) x j φ V hφ (fun n => hscal (φ n))
      (fun n => (hvol (φ n)).trans (by linarith [hle n (φ n) hφ.le_apply])) hx
  · exact (hcollapse (fun n => g (φ n)) φ (V + 2) hφ (fun n => (hgeo (φ n)).2) hx
      fun n => (hvol (φ n)).trans (by
        have h := hle 0 (φ n) (Nat.zero_le _)
        norm_num at h
        linarith)).elim

end Geometrisation
