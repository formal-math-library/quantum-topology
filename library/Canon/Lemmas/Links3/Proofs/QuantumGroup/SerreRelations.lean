import Canon.Lemmas.Links3.Proofs.QuantumGroup.NegativeHalf
import Canon.Published3.QuantumGroup.PositiveHalf

/-!
# The quantum Serre relations of a Cartan datum

The relations that present the negative half of a quantum group over `ℚ(q)` are the official quantum
Serre relations at the unit `q`.

## Main results

* `Published3.Links.cartanDatum_serreRel`
-/

noncomputable section

namespace Published3.Links

/-- The relations `D.SerreRel` of a Cartan datum `D` are the quantum Serre relations over the field
`ℚ(q)` at the unit `q`, for the same Cartan matrix and the same symmetrizers. -/
theorem cartanDatum_serreRel {I : Type*} (D : Canon.CartanDatum I) :
    D.SerreRel = Published3.QuantumGroup.SerreRelation (RatFunc ℚ)
      (_root_.QuantumGroup.genericParameter ℚ) (RootDatum.cartanDatum D) :=
  NegativeHalf.serreRel_eq D

end Published3.Links
