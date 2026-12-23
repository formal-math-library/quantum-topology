/-
A class of the figure-eight cusp that bounds in the triangulated space.
-/
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Lemmas.ThreeDIndex.FluxBounding

/-!
# A flux on the figure-eight cusp that bounds in the triangulated space

The meridian generates the first homology of the exterior, so it does not tell the homology of the
boundary from that of the manifold. The flux here has no net flux through any face, so its chain
bounds in the manifold, while its periods are not zero.

## Main results

* `TuraevViro.GluedTetrahedra.IndexExamples.boundingFlux`: the flux.
* `TuraevViro.GluedTetrahedra.IndexExamples.boundingFlux_notMem`: it is no peripheral boundary.
* `TuraevViro.GluedTetrahedra.IndexExamples.exists_boundary_boundingFlux`: its spokes bound.
-/

noncomputable section

open Finset AlgebraicTopology

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples

/-- A cycle on the figure-eight cusp of periods `(-2, 1)` with no net flux through any face. -/
def boundingFlux (t : Bool) (a b : Fin 4) : ℤ :=
  -2 * figureEight.sideFlux meridianWeight t a b + figureEight.sideFlux longitudeWeight t a b +
    ((![1, -1, 0, 0] : Fin 4 → ℤ) (sideStart t a b) - ![1, -1, 0, 0] (sideEnd t a b))

theorem boundingFlux_mem : boundingFlux ∈ figureEight.peripheralCycles :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ _ h => absurd trivial h⟩

/-- The bounding flux is no peripheral boundary. -/
theorem boundingFlux_notMem : boundingFlux ∉ figureEight.peripheralBoundaries :=
  fun h => absurd ((mem_peripheralBoundaries_iff _ boundingFlux_mem).1 h) (by decide +kernel)

/-- The segments from the centres to the sides, weighted by the bounding flux, bound in the
triangulated space. -/
theorem exists_boundary_boundingFlux :
    ∃ z, singularChainBoundary _ 2 z = ∑ t, ∑ a, ∑ b,
      boundingFlux t a b • Finsupp.single (FluxBounding.spokeSimplex figureEight t a b) (1 : ℤ) :=
  FluxBounding.exists_boundary_eq (T := figureEight) boundingFlux_mem (by decide +kernel)

end TuraevViro.GluedTetrahedra.IndexExamples

end
