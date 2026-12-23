import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.ClosedBallPairs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homeomorph.Defs

/-!
# Charts of topological discs in the plane

A homeomorphism of a subset of the plane with the closed unit disc sends the frontier of the
subset onto the unit circle, by invariance of domain.
-/

open Metric Set

namespace Complex

variable {D : Set ℂ} (e : D ≃ₜ closedBall (0 : ℂ) 1)

/-- A chart sends interior points into the open unit disc. -/
theorem norm_chart_lt_one_of_mem_interior {z : D} (hz : (z : ℂ) ∈ interior D) :
    ‖(e z : ℂ)‖ < 1 := by
  classical
  let f : ℂ → ℂ := fun w => if h : w ∈ D then (e ⟨w, h⟩ : ℂ) else 0
  have hfD : D.domRestrict f = fun w : D => (e w : ℂ) := funext fun w => dif_pos w.2
  have hc : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict, hfD]
    exact continuous_subtype_val.comp e.continuous
  have hi : InjOn f (interior D) := by
    intro a ha b hb hab
    simp only [f, dif_pos (interior_subset ha), dif_pos (interior_subset hb)] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  have hopen : IsOpen (f '' interior D) :=
    Brouwer.isOpen_image_of_injOn isOpen_interior
      (hc.mono interior_subset) hi
  have hsub : f '' interior D ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨a, ha, rfl⟩
    simp only [f, dif_pos (interior_subset ha)]
    exact (e ⟨a, interior_subset ha⟩).2
  have hball := interior_maximal hsub hopen ⟨z, hz, rfl⟩
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hball
  simpa [f, z.2] using hball

/-- The points that a chart sends to the unit circle lie on the frontier. -/
theorem mem_frontier_of_norm_chart_eq_one {z : D} (hz : ‖(e z : ℂ)‖ = 1) :
    (z : ℂ) ∈ frontier D :=
  ⟨subset_closure z.2, fun h => (norm_chart_lt_one_of_mem_interior e h).ne hz⟩

include e in
/-- A topological closed disc is closed, so it contains its frontier. -/
theorem frontier_subset_of_chart : frontier D ⊆ D := by
  have : CompactSpace D := e.symm.compactSpace
  exact (isCompact_iff_compactSpace.2 ‹_›).isClosed.frontier_subset

end Complex
