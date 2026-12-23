/-
Frames of the two tori of a balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.Sutured.DiagramCircles

/-!
# Framed tori of a balanced diagram

The circles of a balanced diagram are two crossing families of smooth curves on the interior of
its surface, so their tori have complex linear frames that differ by rotations at the generators.

## Main results

* `Sutured.BalancedDiagram.exists_framedTori`: the tori of a balanced diagram can be framed.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis.Orientation HeegaardFloer

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The lower and upper circles of a balanced diagram cross. -/
theorem crosses : CurveFamily.Crosses D.lower D.upper :=
  D.transverse

/-- The tori of a balanced diagram have frames that are standard at the generators. -/
theorem exists_framedTori [Nonempty D.Surface] :
    ∃ F : FramedTori (d := D.size) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      F.ExtendsLocally :=
  FloerAnalysis.Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp

end Sutured.BalancedDiagram
