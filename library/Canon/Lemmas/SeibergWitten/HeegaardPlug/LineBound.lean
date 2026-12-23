/-
How near the exact solutions of a line are to the explicit pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StripLines

/-!
# The closeness of the lines in a plug

The exact solutions near a surface are found near explicit pairs. If they are near enough, their
wide strips exist. How near is enough depends on the three-manifold and the number of handles only.
We fix one such number, so that the pairs of two lines can be mixed.

## Main definition

* `SeibergWitten.HeegaardPlug.lineBound`: this number.
-/

open SeibergWitten.VortexEnd
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] (g : ℕ)

/-- **How near the exact solutions are to the explicit pairs**: the first number of
`StillSet.HasSurface.eventually_exists_hasLine`. -/
def lineBound : ℝ :=
  (StillSet.HasSurface.eventually_exists_hasLine (Y := M) (Fin g ⊕ Fin g) g (Λ := 4)
    (by norm_num)).choose

/-- The number is positive. -/
theorem lineBound_pos : 0 < lineBound M g :=
  (StillSet.HasSurface.eventually_exists_hasLine (Y := M) (Fin g ⊕ Fin g) g (Λ := 4)
    (by norm_num)).choose_spec.choose_spec.1

end SeibergWitten.HeegaardPlug
