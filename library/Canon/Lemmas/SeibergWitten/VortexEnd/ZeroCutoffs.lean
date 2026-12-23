/-
Functions that cut off the zeros of a field.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart

/-!
# Cutting off the zeros of a field

Near the zeros of its perturbation the Seiberg-Witten equations are studied in flat coordinates,
which reach some way along the lines of vortices. To go on from there we need functions that are one
near the zeros and change slowly along the lines.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.AreCutoffs`: these functions.
-/

open Manifold MonopoleFloer Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} (N : StillSet he u J)

/-- The functions `b` cut off the zeros of the field. Near the points of the set that are not in the
core one of them is one. In the flat coordinates number `j` the function `b j` changes slowly near
the vortices, in comparison with the growth of the field across the line. -/
structure StillSet.AreCutoffs (η : ℝ) (b : J → Y → ℝ) : Prop where
  contMDiff (j : J) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (b j)
  mem_Icc (j : J) (y : Y) : b j y ∈ Icc 0 1
  tsupport_subset (j : J) : tsupport (b j) ⊆ (N.chart j).toFun '' (N.chart j).region
  exists_eventually_eq (y : Y) (hy : y ∈ N.carrier) (hc : y ∉ interior N.core) :
    ∃ j, ∀ᶠ x in 𝓝 y, b j x = 1
  exists_slow (j : J) : ∃ Λ > 0, ∃ c > 0, ∀ p ∈ (N.chart j).region,
    (N.chart j).toFun p ∈ tsupport (b j) → |(N.chart j).length p.1| ≤ Λ * ‖(N.chart j).rate‖ ∧
      (‖p.2‖ < c → 0 < (N.chart j).length p.1 →
        ∀ i, |frameDeriv e i (b j) ((N.chart j).toFun p)| ≤ η / Λ)

end SeibergWitten.VortexEnd
