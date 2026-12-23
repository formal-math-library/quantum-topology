import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.ParameterChange
import Canon.Published3.QuantumGroup.ComparisonMaps

/-!
# Change of the ground field of a quantum group

A homomorphism of fields that carries one parameter to another one gives a homomorphism of the
quantum groups.  The isomorphism of the quantum group of the proofs with the official one carries
it to the official change of the ground field.

## Main results

* `Published3.Links.FieldChange.quantumGroupEquiv_mapParameter`: the two homomorphisms agree.
-/

namespace Published3.Links.FieldChange

open _root_.QuantumGroup RootDatum

/-- **The change of the ground field** in the proofs is the official one. -/
theorem quantumGroupEquiv_mapParameter {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I}
    (R : Canon.RootDatum D X) {k k' : Type*} [Field k] [Field k'] {q : kˣ} {q' : k'ˣ}
    (f : k →+* k') (hf : f (q : k) = (q' : k')) (x : Canon.QuantumGroup R q) :
    quantumGroupEquiv R q' (Canon.QuantumGroup.mapParameter f hf x) =
      changeGroundField f (Units.ext hf) (latticeDatum R) (quantumGroupEquiv R q x) := by
  induction x using Canon.QuantumGroup.induction_generators with
  | algebraMap r =>
    rw [Canon.QuantumGroup.mapParameter_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, changeGroundField,
      Uq.fieldChange_smul, map_one]
  | E i =>
    rw [Canon.QuantumGroup.mapParameter_E, quantumGroupEquiv_E, quantumGroupEquiv_E,
      changeGroundField, Uq.fieldChange_E]
  | F i =>
    rw [Canon.QuantumGroup.mapParameter_F, quantumGroupEquiv_F, quantumGroupEquiv_F,
      changeGroundField, Uq.fieldChange_F]
  | K γ =>
    rw [Canon.QuantumGroup.mapParameter_K, quantumGroupEquiv_K, quantumGroupEquiv_K,
      changeGroundField, Uq.fieldChange_K]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

end Published3.Links.FieldChange
