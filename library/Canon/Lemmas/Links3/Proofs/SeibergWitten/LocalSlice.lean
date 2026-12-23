/-
The slice at a configuration in the gluing proofs is the official local slice of the gauge action.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Monopoles
import Canon.Published3.SeibergWitten.LocalSlice

/-!
# The slice at a configuration

The gluing of monopoles uses the increments of a configuration at which the function component of
the linearised equations vanishes.  They are the elements of the official local slice.

## Main results

* `Published3.Links.LocalSlice.isInSlice_iff`: the increments in the slice are the elements of the
  local slice at the spinor of the configuration.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

namespace Published3.Links.LocalSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The increment `h` is in the slice at the configuration `c` exactly when it lies in the official
local slice at the spinor of `c`. -/
theorem isInSlice_iff (u : (x : M) → TangentSpace I x)
    (c h : _root_.SeibergWitten.Configuration he) :
    _root_.SeibergWitten.Cylinder.IsInSlice he u c h ↔
      h ∈ SeibergWitten.localSlice he u fun x => (c.1 x).1.1 := by
  rw [SeibergWitten.localSlice, LinearMap.mem_ker]
  exact Filter.Germ.coe_eq.symm

end Published3.Links.LocalSlice
