/-
The intersection form of a compact oriented four-manifold with boundary.
-/
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.MixedLemmas.SmoothManifold.DualCocycle

/-!
# The intersection form of a four-manifold with boundary

On a compact oriented smooth four-manifold with boundary every class of the second homology is dual
to a relative cocycle, so the manifold has exactly one intersection form.

## Main result

* `Manifold.existsUnique_isHomologyIntersectionForm_four`: the intersection form.
-/

open MixedLemmas TopManifold
open scoped Manifold ContDiff

namespace Manifold

/-- **The intersection form** of a compact oriented smooth four-manifold with boundary exists and is
unique. -/
theorem existsUnique_isHomologyIntersectionForm_four {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (o : Orientation (𝓡∂ 4) X) : ∃! Q, IsHomologyIntersectionForm (k := 2) o Q := by
  have hX : IsTopologicalManifold (2 + 2) X := isTopologicalManifold_of_compactSpace (n := 4)
    fun z => ⟨chartAt _ z, mem_chart_source _ z⟩
  obtain ⟨μ, hμ⟩ := Published3.exists_isTopologicalOrientation o
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_halfSpace (m := 3) o
  refine existsUnique_isHomologyIntersectionForm (fun z z' hz hz' => ?_) hz fun x => ?_
  · obtain ⟨w, u, hu, hw⟩ := hz'.homologousRel_boundary (n := 3) hz
    exact ⟨u, hu, w, hw⟩
  · obtain ⟨K, α, hα⟩ := exists_isDualCocycle hX μ x
    exact ⟨⟨α, hα.mem_relativeCocycles_boundary⟩, hα.isCapClass hμ hz⟩

end Manifold
