/-
The charts of a four-manifold cut down to the frames of a spin-c structure.
-/
import Canon.Lemmas.Manifold.RefinedCharts
import Canon.Manifold.SpincFour.Structure

/-!
# The cover of a spin-c structure

The manifold with every preferred chart cut down to the spinor frame chosen at its centre, so
that over each chart one frame of the spinors is given.

## Main definitions

* `Manifold.SpincStructureFour.Cover S`: the manifold with the charts cut down.
* `Manifold.SpincStructureFour.OneFormAt`, `Manifold.SpincStructureFour.TwoFormScalarAt`: the
  forms at its points.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SpincStructureFour

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The domain of the frame chosen at `x`. -/
def frameNhds (x : M) : TopologicalSpace.OpenNhdsOf x :=
  ⟨⟨S.baseSet (S.indexAt x), S.isOpen_baseSet _⟩, S.mem_baseSet_at x⟩

/-- The manifold with every chart cut down to the frame chosen at its centre. -/
abbrev Cover : Type := Manifold.Refined E4 M S.frameNhds

variable {S}

/-- A point of the cover as a point of the manifold. -/
abbrev Cover.base (x : S.Cover) : M := Refined.toBase x

/-- The one-forms at a point of the cover. -/
abbrev OneFormAt (x : S.Cover) : Type :=
  TangentSpace (𝓡 4) (Cover.base x) [⋀^Fin 1]→L[ℝ] ℝ

/-- The pairs of a two-form and a number at a point of the cover. -/
abbrev TwoFormScalarAt (x : S.Cover) : Type :=
  (TangentSpace (𝓡 4) (Cover.base x) [⋀^Fin 2]→L[ℝ] ℝ) × ℝ

/-- Over a chart of the cover the frame chosen at its centre is given. -/
theorem Cover.mem_baseSet {c x : S.Cover} (hx : x ∈ (extChartAt (𝓡 4) c).source) :
    x.base ∈ S.baseSet (S.indexAt c.base) :=
  ((Refined.extChartAt_source c).subset hx).2

end Manifold.SpincStructureFour
