/-
Scalar curvature, Laplacian and entropy of a Riemannian metric on a manifold.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Riemannian.Ricci
import Canon.Riemannian.VolumeMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Functions of a metric on a manifold, read in the preferred charts

* `Riemannian.Global.chartG g x`, `Riemannian.Global.chartPt x`: the coordinate expression of `g`
  in the preferred chart at `x` and the coordinates of `x` in it.
* `Riemannian.Global.scal`, `lap`, `gradInner`: the scalar curvature, the Laplacian and the inner
  product of differentials at a point.
* `Riemannian.Global.entropyDensity`, `Riemannian.Global.entropy`: Perelman's entropy `W(g, u, τ)`
  written in terms of the density `u = (4πτ)^{-n/2} e^{-f}`.
-/

open scoped Manifold ContDiff
open Bundle MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

variable (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x))

/-- The coordinate expression of `g` in the preferred chart at `x`. -/
noncomputable def chartG (x : M) :
    Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ :=
  chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x)

/-- The coordinates of `x` in the preferred chart at `x`. -/
noncomputable def chartPt (x : M) : Coord.Space n := chartAt (EuclideanSpace ℝ (Fin n)) x x

/-- The scalar curvature of `g` at `x`. -/
noncomputable def scal (x : M) : ℝ := Coord.scal (chartG g x) (chartPt x)

/-- The Laplacian of `f` at `x`. -/
noncomputable def lap (f : M → ℝ) (x : M) : ℝ :=
  Coord.lap (chartG g x) (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x)

/-- The inner product at `x` of the differentials of `f` and `h`. -/
noncomputable def gradInner (f h : M → ℝ) (x : M) : ℝ :=
  Coord.gradInner (chartG g x) (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
    (h ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x)

/-- The integrand of Perelman's entropy at the scale `τ`, for a positive density `u`:
`τ (|∇u|²/u + R u) − u log u − (n/2 log (4πτ) + n) u`. -/
noncomputable def entropyDensity (τ : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  τ * (gradInner g u u x / u x + scal g x * u x) - u x * Real.log (u x)
    - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) * u x

/-- Perelman's entropy `W(g, u, τ)`: the integral of `entropyDensity`. -/
noncomputable def entropy [MeasurableSpace M] [BorelSpace M] (τ : ℝ) (u : M → ℝ) : ℝ :=
  ∫ x, entropyDensity g τ u x ∂(Riemannian.volumeMeasure g)

/-- The Ricci tensor in coordinates on basis vectors is `Coord.ric`. -/
theorem ricci_eq_ric (G : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ)
    (y : Coord.Space n) (j k : Fin n) :
    ricci G y (Coord.vec j) (Coord.vec k) = Coord.ric G j k y := rfl

/-- The volume density of a chart is `Coord.volDensity` of the coordinate expression. -/
theorem chartVolumeDensity_eq_volDensity
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (y : Coord.Space n) :
    chartVolumeDensity g e y = ENNReal.ofReal (Coord.volDensity (chartMetric g.inner e) y) := rfl

end Global

end Riemannian
