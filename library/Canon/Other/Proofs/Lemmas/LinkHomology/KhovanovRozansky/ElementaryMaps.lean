import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.LocalRows
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# The chain `1` in no row

The values of the chain from which the maps of births, deaths and saddles are given.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- The value of the chain `1` in no row. -/
lemma baseChain_apply (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) :
    μ.baseChain s S = if s = ∅ ∧ S = ∅ then 1 else 0 := by
  simp only [baseChain, Pi.single_apply]
  by_cases hs : s = ∅ <;> simp [hs, Pi.single_apply]

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky
