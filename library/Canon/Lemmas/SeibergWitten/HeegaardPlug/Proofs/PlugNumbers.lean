/-
The numbers of discs modulo two in all plugs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscSums
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageShifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlugCounts

/-!
# The numbers of discs modulo two in all plugs

The differentials of the monopoles in a plug are sums over the rigid discs of its Heegaard diagram,
and the actions lead along the pages.  So their complexes show the numbers of discs in rings where
signs do not matter.

## Main result

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.hasPlugCounts`
-/

open FloerAnalysis HeegaardFloer Manifold
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o}

/-- **The numbers of discs modulo two** are seen in all plugs, for every system of orientations. -/
theorem IsGenericDiagram.hasPlugCounts (hE : IsGenericDiagram E) (or : E.Orientations) {R : Type*}
    [CommRing R] [IsDomain R] [Fact (∀ u : Rˣ, u * u = 1)] (h2 : (2 : R) = 0) :
    HasPlugCounts or s R := by
  intro c T L thin F w A P ν ε δ δ₀ a x' m hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx
    ha hm hm1 _
  exact (holdsForLabels_hasOfficialCounts hD hF ht hv hw hA ha hx' hm1 hE hz hshort h2
    (holdsForLabels_hasDiscSums hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx hm hm1)
    (holdsForLabels_hasShifts hE hD hz hF ht hcl hshort hpos hwind hv hw hA haL hLT hx hx' hm
      hm1)).mono fun h _ => h

end SeibergWitten.HeegaardPlug
