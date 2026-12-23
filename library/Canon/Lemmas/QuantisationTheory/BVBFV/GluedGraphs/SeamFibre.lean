/-
Forms integrated over one point of a seam.
-/
import Canon.FieldTheory.BVBFV.ConfigurationIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contraction

/-!
# Forms integrated over one point of a seam

For a point of a closed manifold of dimension `n` the product of some forms on vectors of a space
times tangent vectors at the point is contracted with the tangent vectors in its last arguments and
integrated over the point.  The result is a form on the space.  This is the fibre integral by which
two propagators ending on a seam make the propagator between the pieces of a glued manifold.

## Main definitions

* `QuantisationTheory.BVBFV.seamPointFrame`: the standard vectors of a chart at a point.
* `QuantisationTheory.BVBFV.seamFibre`: the integrated form.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm wedgeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The standard vectors of the chart at `c`, as tangent vectors at `p`. -/
def seamPointFrame (c p : S) (a : Fin n) : EuclideanSpace ℝ (Fin n) :=
  tangentCoordChange (𝓡 n) c p p (EuclideanSpace.single a 1)

/-- The weight and sign of a chart at a point. -/
def seamPointWeight (oS : Manifold.Orientation (𝓡 n) S) (c p : S) : ℝ :=
  (Manifold.chartPartition (𝓡 n) S).1 c p *
    Manifold.frameSign (oS.toFun p) fun a => seamPointFrame c p (Fin.cast finrank_euclideanSpace_fin a)

/-- **The forms integrated over the point**: the product of the forms with the vectors of the
point in its last arguments, integrated over the point. -/
def seamFibre (oS : Manifold.Orientation (𝓡 n) S) (q : ℕ)
    (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))) : E [⋀^Fin q]→L[ℝ] ℝ :=
  ∑ᶠ c : S, ∫ z in (extChartAt (𝓡 n) c).target,
    seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) •
      secondSlot (wedgeForm (q + n) (F ((extChartAt (𝓡 n) c).symm z)))
        (seamPointFrame c ((extChartAt (𝓡 n) c).symm z))

end QuantisationTheory.BVBFV
