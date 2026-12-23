import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.BoxModel
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotBrackets
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.StandardTubes

/-!
# Brackets of Borromean insertions lie in the Y-graph filtration

Surgery on the six curves of a Y-graph in a box inserts the Borromean braid in three vertical
strands, so a bracket of `d` insertions is one of `d` Y-graphs.

## Main results

* `Canon.YGraphModel.insertionBrackets_subset_yGraphFiltration`
-/

noncomputable section

namespace Canon.YGraphModel

open BraidGroup

/-- Brackets of `d` Borromean insertions lie in the degree-`d` term of the Y-graph filtration. -/
theorem insertionBrackets_subset_yGraphFiltration (d : ℕ) :
    insertionBrackets d ⊆ yGraphFiltration ℚ d := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := exists_boxModel
  exact h.insertionBrackets_subset_yGraphFiltration isStandardYGraphTubes_standardTubes d

end Canon.YGraphModel
