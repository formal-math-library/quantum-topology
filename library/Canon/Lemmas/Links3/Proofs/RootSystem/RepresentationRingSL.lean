/-
The representation ring of `SL(n)` and its basis of irreducible characters.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LevelCharacter
import Canon.Other.Proofs.QuantumGroup.RepresentationRingSL.Basis
import Canon.Published3.RootSystem.CharacterBasis
import Canon.RootSystem.SlPartition

/-!
# The representation ring of `SL(n)`

Both parts of the library take the invariants of the Weyl group in the group ring of the weight lattice, the
proofs for `SL(n)` alone, and both give them the basis of the Weyl characters.

## Main results

* `Published3.Links.RepresentationRingSL.representationRingSL_eq`: the rings are equal.
* `Published3.Links.RepresentationRingSL.coe_basis`: the bases have the same elements.
-/

namespace Published3.Links.RepresentationRingSL

open QuantumGroup

/-- **The representation ring of `SL(n)`** of the proofs is the character ring of the Cartan datum
of `sl(n)`. -/
theorem representationRingSL_eq (n : ℕ) :
    Canon.representationRingSL n = characterRing (slDatum n) := by
  ext f
  rw [Canon.mem_representationRingSL, mem_characterRing, Subtype.forall,
    ← LevelCharacter.weylGroup_toOther]
  rfl

/-- **The basis of the irreducible characters** of the proofs has the elements of the official
one, each at the same highest weight. -/
theorem coe_basis {n : ℕ} (hC : (slDatum n).IsFiniteType) (l : Canon.DominantWeightSL n) :
    (Canon.representationRingSL.basis n l : AddMonoidAlgebra ℤ (Fin (n - 1) → ℤ)) =
      characterBasis hC ⟨l.1, l.2⟩ := by
  have h := LevelCharacter.weylCharacter_toOther hC fun i => (l.1 i).toNat
  rw [show (fun i => ((l.1 i).toNat : ℤ)) = l.1 from
    funext fun i => Int.toNat_of_nonneg (l.2 i)] at h
  rw [Canon.representationRingSL.basis_apply,
    ← (Canon.representationRingSL.isWeylCharacter n l).weylCharacter_eq, characterBasis,
    Module.Basis.mk_apply]
  exact h

end Published3.Links.RepresentationRingSL
