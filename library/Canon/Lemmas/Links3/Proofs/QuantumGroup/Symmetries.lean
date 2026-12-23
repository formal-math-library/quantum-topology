import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Coproduct
import Canon.Published3.QuantumGroup.Symmetries

/-!
# The antiinvolution and the rescalings of a quantum group

The proofs on the braid group action use the linear map `Canon.QuantumGroup.revMap`, which reverses
products, fixes `E_i` and `F_i` and inverts the `K_γ`, and the algebra maps
`Canon.QuantumGroup.rescaleGenerators`, which multiply `E_i` by `c_i` and `F_i` by `c_i⁻¹`.  Along
the isomorphism of the quantum groups that keeps the generators, these are the official
antiinvolution and the official rescalings.

## Main results

* `Published3.Links.revMap_agreement`: the antiinvolutions agree.
* `Published3.Links.rescaleGenerators_agreement`: the rescalings agree.
-/

namespace Published3.Links

open _root_.QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

/-- **The antiinvolution.**  For every root datum `R`, field and unit `q`, the isomorphism of the
quantum group of the proofs with the official one carries the map that reverses products, fixes the
`E_i` and the `F_i` and inverts the `K_γ` to the official antiinvolution. -/
theorem revMap_agreement (x : Canon.QuantumGroup R q) :
    RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.revMap R q x) =
      QuantumGroup.sigma k q (RootDatum.latticeDatum R) (RootDatum.quantumGroupEquiv R q x) := by
  change _ = Uq.sigma k q _ _
  induction (Canon.QuantumGroup.adjoin_generators (R := R) (q := q)).ge (Algebra.mem_top (x := x))
    using Algebra.adjoin_induction with
  | mem x hx => rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩ <;> simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => simp [ha, hb]
  | mul a b _ _ ha hb => simp [ha, hb, Uq.sigma_mul]

/-- **The rescalings.**  For every root datum `R`, field, unit `q` and family `c` of units, the
isomorphism of the quantum group of the proofs with the official one carries the map with
`E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i` and `K_γ ↦ K_γ` to the official rescaling. -/
theorem rescaleGenerators_agreement (c : I → kˣ) (x : Canon.QuantumGroup R q) :
    RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.rescaleGenerators q R c x) =
      QuantumGroup.rescale k q (RootDatum.latticeDatum R) c
        (RootDatum.quantumGroupEquiv R q x) := by
  change _ = QuantumGroup.rescaleHom k q _ c _
  induction (Canon.QuantumGroup.adjoin_generators (R := R) (q := q)).ge (Algebra.mem_top (x := x))
    using Algebra.adjoin_induction with
  | mem x hx => rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩ <;> simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => simp [ha, hb]
  | mul a b _ _ ha hb => simp [ha, hb]

end Published3.Links
