import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Volume
import Canon.Lemmas.Riemannian.Geometrisation.HyperboloidCurvature
import Canon.Lemmas.Riemannian.Global.ImageVolume
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Slice

/-!
# The volume of hyperbolic space in hyperboloid coordinates

The rigidity proof writes the volume of hyperbolic space as a measure on `ℝⁿ`, the hyperboloid
coordinates. It is the official volume measure `Riemannian.volumeMeasure` of the hyperboloid
metric on `ℝⁿ`. On a hyperbolic manifold the official measure is its image under a developing
cover.
-/

open Manifold MeasureTheory Set
open scoped ContDiff

namespace SharedLemmas

open Hyperbolic

variable {n : ℕ}

/-- The hyperboloid metric is a smooth Riemannian metric on `ℝⁿ`. -/
theorem exists_inner_eq_hyperboloidMetric (n : ℕ) :
    ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun v : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) v),
      ∀ v, g.inner v = HyperboloidCoord.metric v :=
  Riemannian.Coord.exists_metric_inner_eq HyperboloidCoord.isMetricOn_metric

/-- The volume of hyperbolic space in hyperboloid coordinates is the volume measure of the
hyperboloid metric. -/
theorem volumeMeasure_eq_hyperboloidVolume
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun v : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) v)}
    (hg : ∀ v, g.inner v = HyperboloidCoord.metric v) :
    Riemannian.volumeMeasure g = HyperboloidCoord.volumeMeasure n := by
  ext B hB
  have h := Riemannian.volumeMeasure_image_eq_lintegral_gramDensity (g := g) isOpen_univ
    (φ := id) contMDiffOn_id (G := HyperboloidCoord.metric) (fun v _ a b => ?_) hB (subset_univ B)
    (injOn_id B)
  · rwa [image_id, ← withDensity_apply _ hB] at h
  · rw [mfderiv_id]
    exact congrArg (fun G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      G a b) (hg v)

/-- On a hyperbolic manifold the volume measure of a set parametrised by a developing cover is the
volume of the set of parameters. -/
theorem volumeMeasure_image_developingCover {X : Type*} [MetricSpace X]
    {c : X → EuclideanSpace ℝ (Fin n)} {hm : HyperboloidCoord.IsModel c} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    {Φ : EuclideanSpace ℝ (Fin n) → M} (hΦ : IsDevelopingCover hm g Φ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) (hinj : InjOn Φ B) :
    Riemannian.volumeMeasure g (Φ '' B) = HyperboloidCoord.volumeMeasure n B := by
  rw [HyperboloidCoord.volumeMeasure, withDensity_apply _ hB]
  exact Riemannian.volumeMeasure_image_eq_lintegral_gramDensity isOpen_univ
    hΦ.contMDiff.contMDiffOn (fun v _ => hΦ.metric_eq v) hB (subset_univ B) hinj

end SharedLemmas
