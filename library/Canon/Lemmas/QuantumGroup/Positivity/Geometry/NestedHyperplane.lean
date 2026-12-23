/-
Nesting of a configuration with a hyperplane appended.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Hyperplane.Defs
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeFrame

/-!
# Appending a hyperplane keeps nesting

The frames of the old nodes of a configuration with a hyperplane appended are those of the
configuration, and the new node has zero `low`.

## Main results

* `HodgeRiemann.Configuration.IsNested.addHyperplane`
-/

open Finset

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}
  {v : V} {o : Option (Fin c.numNodes)}

theorem frame_addHyperplane (pick : Fin (c.numNodes + 1) → X)
    (z : Fin (c.numNodes + 1) → X → ℂ) : ∀ r : Fin c.numNodes,
    (c.addHyperplane v o).frame pick z r.castSucc =
      c.frame (Fin.init pick) (Fin.init z) r := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    funext a
    have hopt : ∀ p : Option (Fin c.numNodes), (∀ s, p = some s → s < r) →
        (c.addHyperplane v o).optFrame pick z (p.map Fin.castSucc) =
          c.optFrame (Fin.init pick) (Fin.init z) p := fun p hp => by
      cases p with
      | none => rfl
      | some s => exact ih s (hp s rfl)
    rw [frame_eq, frame_eq, coefficient, coefficient]
    simp only [Fin.snoc_castSucc]
    rw [hopt _ fun s hs => c.up_lt r s hs, hopt _ fun s hs => c.low_lt r s hs]
    erw [kernel_addHyperplane, lowSet_addHyperplane]
    simp only [Fin.init]

/-- A configuration with a hyperplane appended is nested if the configuration is. -/
theorem IsNested.addHyperplane (hn : c.IsNested) : (c.addHyperplane v o).IsNested := by
  intro pick hp z r
  have hopt : ∀ p : Option (Fin c.numNodes),
      (c.addHyperplane v o).optFrame pick z (p.map Fin.castSucc) =
        c.optFrame (Fin.init pick) (Fin.init z) p := fun p => by
    cases p with
    | none => rfl
    | some s => exact frame_addHyperplane pick z s
  induction r using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    rw [lowSpace_none]
    exact bot_le
  | cast r =>
    simp only [Fin.snoc_castSucc]
    rw [lowSpace, space, hopt, hopt]
    erw [lowSet_addHyperplane, upSet_addHyperplane]
    exact hn _ ((c.isPick_addHyperplane_iff v o pick).1 hp).1 (Fin.init z) r

end HodgeRiemann.Configuration
