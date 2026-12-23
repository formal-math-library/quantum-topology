import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.TraceValue
import Canon.Models.QuantumSlTwoWeights

noncomputable section

namespace SlTwoCablingModel

open QuantumGroup QuantumGroup.TraceValue
open scoped Matrix
open SlTwoQuasiRModel (sl2 gram_sl2)

/-- At `sl₂` the twist is `-α`: `twist (2) = -1` (the `K_{-α}` of the print's `µ`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem twist_sl2 : twist (Matrix.of sl2.pairing) = fun _ => -1 := by
  funext j
  simp [twist, Matrix.adjugate_subsingleton, Matrix.mulVec, dotProduct, gram_sl2]

end SlTwoCablingModel
