/-
Integration of differential forms over oriented manifolds.
-/
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Canon.Manifold.ChartFrame

/-!
# The integral of a differential form over an oriented manifold

Let `M` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H`, with `E` of finite
dimension `n`; boundary and corners are allowed.  A differential form of degree `k` on `M` with
values in a real normed space `F` is given pointwise, as a family of continuous alternating maps
`α x : TangentSpace I x [⋀^Fin k]→L[ℝ] F`.

## Main definition

* `Manifold.integral I o α`: the integral of `α` over `M` for the orientation `o`.  It is the
  integral of the textbooks for forms of top degree which are continuous in charts
  (`Manifold.ContinuousInCharts`) and vanish outside a compact set, so for all continuous forms
  of top degree when `M` is compact.  For these it does not depend on the partition of unity nor
  on the basis of `E` used to write it (`Manifold.chartSum_eq_of_partition`,
  `Manifold.chartSum_basis`), and it can be computed through any parametrization of almost all
  of `M` (`Manifold.chartSum_eq_setIntegral_of_parametrization`).
-/

open scoped Manifold ContDiff
open Module MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral `∫_M α` of a differential form `α` over the manifold `M` with the orientation
`o`.  Take a smooth partition of unity `ρ` on `M`, indexed by the points of `M`, with the support
of `ρ c` inside the domain of the preferred chart at `c` (`Manifold.chartPartition`).  The
integral is the sum over `c` of the integrals, over the image of that chart in the model space
`E`, of the function `(ρ c * ε) • α (∂₁, …, ∂ₙ)`, where `∂₁, …, ∂ₙ` is the frame of coordinate
vector fields of the chart (`Manifold.chartFrame`) and `ε = ±1` is its sign for the orientation
(`Manifold.frameSign`).  The measure on `E` is the Lebesgue measure giving volume one to the
parallelepiped of the basis used for the coordinate frame.

See more: standard textbooks
Convention: the textbook integral for top-degree forms continuous in charts and zero outside a compact set; zero in other degrees; for other forms the same formula, with Mathlib's value zero for the integral of a non-integrable function (every function if the value space is incomplete) and for an infinite sum. -/
def integral (o : Orientation I M) {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    F :=
  if h : k = finrank ℝ E then
    ∑ᶠ c : M, ∫ y in (extChartAt I c).target,
      ((chartPartition I M).1 c ((extChartAt I c).symm y) *
          frameSign (o.toFun ((extChartAt I c).symm y))
            (chartFrame I c ((extChartAt I c).symm y))) •
        α ((extChartAt I c).symm y)
          (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))
      ∂(finBasis ℝ E).addHaar
  else 0

end Manifold
