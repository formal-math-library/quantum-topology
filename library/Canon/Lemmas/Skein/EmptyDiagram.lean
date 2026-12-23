/-
The empty diagram as a positively ordered stated diagram.
-/
import Canon.Skein.DiagramDegree
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TangleDiagram.Examples

/-!
# The empty diagram

The empty tangle stands in diagram position and is positively ordered, so it is a positively
ordered stated diagram (`Skein.PositiveDiagram`) of every oriented surface; it is the only one
without components.

## Main definitions and statements

* `Skein.PositiveDiagram.empty o`: the empty diagram.
* `Skein.PositiveDiagram.eq_empty_of_bands_eq_empty`: a diagram without components is the empty
  diagram.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.PositiveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

variable (o) in
/-- The empty diagram, as a positively ordered stated diagram. -/
def empty : PositiveDiagram o :=
  ⟨StatedTangle.empty I (I.boundary S) ℤˣ, isInDiagramPosition_empty,
    fun p hp => absurd hp (notMem_empty p)⟩

/-- A positively ordered stated diagram without components is the empty diagram. -/
theorem eq_empty_of_bands_eq_empty {D : PositiveDiagram o} (h : D.1.1.1 = ∅) : D = empty o := by
  obtain ⟨n, m, c, a, σ, -, e⟩ := D.2.1
  refine Subtype.ext (Subtype.ext ?_)
  rw [e]
  rw [e] at h
  obtain ⟨rfl, rfl⟩ := (HalfPlaneBand.bandSystemSet_eq_empty_iff c a).1 h
  exact Prod.ext h (funext fun l => bandEnds_fin_zero a σ l)

end Skein.PositiveDiagram
