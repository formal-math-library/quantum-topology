/-
Heegaard diagrams with homeomorphic surfaces have one genus.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeGenus

/-!
# The genus of a diagram

The surface of a diagram with analytic data is the standard surface of its genus, so that diagrams
with homeomorphic surfaces have one genus.

## Main result

* `StatementNotions.ChainNaturality.genus_eq_of_homeomorph`.
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace StatementNotions.ChainNaturality

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Diagrams with homeomorphic surfaces have one genus. -/
theorem genus_eq_of_homeomorph {D D' : AnalyticDiagram o} (e : D.Surface ≃ₜ D'.Surface) :
    D'.genus = D.genus := by
  have h : ∀ E : AnalyticDiagram o, Surface.IsOfType E.Surface E.genus 0 0 := fun E =>
    have ⟨eS⟩ := E.isDiagram.isPointed.isHeegaardSplitting.nonempty_homeomorph_inter_standard
    Surface.isOfType_of_homeomorph_standard
      ((E.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr E.isDiagram.complexStructure.range_eq)).trans eS)
  exact (h D').genus_unique ((h D).of_homeomorph e)

end StatementNotions.ChainNaturality
