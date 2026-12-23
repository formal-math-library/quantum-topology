/-
The space of highest weight vectors of a given weight consists of the highest weight vectors.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.EndomorphismTrace

/-!
# Highest weight vectors of a module of a quantum group

For a module `V` of `U_q(𝔤)` and a weight `wt`, the subspace `QuantumGroup.highestSpace q R V wt`
consists of `0` and the official highest weight vectors `QuantumGroup.IsHighestWeightVector` of
weight `wt`.

## Main results

* `Published3.Links.HighestWeightVectors.isHighestWeightVector_iff`: the highest weight vectors are
  the vectors of the subspace other than `0`.
* `Published3.Links.HighestWeightVectors.coe_highestSpace`: the subspace as a set.
-/

open QuantumGroup

namespace Published3.Links.HighestWeightVectors

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : LatticeDatum C Λ) (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V] (wt : Λ →+ ℤ)

/-- **Highest weight vectors**: the official highest weight vectors of weight `wt` are the vectors
other than `0` of the subspace `QuantumGroup.highestSpace`. -/
theorem isHighestWeightVector_iff (v : V) :
    IsHighestWeightVector q R V wt v ↔ v ≠ 0 ∧ v ∈ highestSpace q R V wt :=
  and_congr_right fun _ => mem_highestSpace.symm

/-- The subspace `QuantumGroup.highestSpace` consists of `0` and the official highest weight
vectors. -/
theorem coe_highestSpace :
    (highestSpace q R V wt : Set V) = insert 0 {v | IsHighestWeightVector q R V wt v} := by
  ext v
  rw [Set.mem_insert_iff, Set.mem_ofPred_eq, isHighestWeightVector_iff]
  refine ⟨fun h => or_iff_not_imp_left.2 fun h0 => ⟨h0, h⟩, ?_⟩
  rintro (rfl | h)
  exacts [zero_mem _, h.2]

end Published3.Links.HighestWeightVectors
