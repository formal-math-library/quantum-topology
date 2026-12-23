/-
Filling families of diffeomorphisms of surfaces with boundary.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Filling
import Canon.Lemmas.StableMappingClass.EarleEells.LoopsContract
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel

/-!
# The theorem of Earle and Eells for surfaces with boundary

The families in the class of the identity of diffeomorphisms of a compact oriented surface with
nonempty boundary, fixed near the boundary, fill: the interior is a gate surface, whose loops
contract.

## Main results

* `StableMappingClass.EarleEells.fillsDiffeoFamilies_of_isOfType`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

/-- Families in the class of the identity given on the boundary hyperplanes of an extended simplex
extend, for every surface of type `(g, r, 0)` with `r ≥ 1`. -/
theorem fillsDiffeoFamilies_of_isOfType {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g r : ℕ} (hr : 1 ≤ r) (hS : Surface.IsOfType S g r 0) :
    Classifying.FillsDiffeoFamilies o := by
  obtain ⟨D, ι, ⟨_⟩, _, hD, hinj, hι, hrange⟩ := exists_gateData_of_isOfType o hr hS
  exact Classifying.fillsDiffeoFamilies_of_loopsContract hinj hι hrange (D.loopsContract hD)

end StableMappingClass.EarleEells
