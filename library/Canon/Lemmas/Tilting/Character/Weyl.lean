/-
The formal character of a Weyl module of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Character.Basic
import Canon.Lemmas.Tilting.Character.WeylBasis

/-!
# The character of a Weyl module

For a Cartan datum of finite type, at every unit `ζ` of a field, the formal character of the
Weyl module of a dominant highest weight `x` of the restricted quantum group is the Weyl
character of `x`: the module has a basis of weight vectors coming from the canonical basis of
its lattice, whose weights are counted by the Weyl character
(`Tilting.exists_basis_weylModule_mem_weightSpace`).

* `Tilting.character_weylModule`: the formal character of a Weyl module.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (ζ : kˣ)

/-- **The character of a Weyl module.**  For a Cartan datum of finite type, at every unit `ζ`
of a field, the dimensions of the weight spaces of the Weyl module of a dominant highest weight
`x` are the coefficients of the Weyl character of `x`. -/
theorem character_weylModule (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x) :
    RestrictedUq.character (WeylModule.action C k ζ x) = C.weylCharacter x := by
  classical
  obtain ⟨ι, _, b, wt, hb, hcount⟩ := exists_basis_weylModule_mem_weightSpace C hC k ζ hx
  rw [RestrictedUq.character_eq_sum_of_basis _ b wt hb]
  apply AddMonoidAlgebra.coeff_injective
  ext z
  rw [hcount z, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Tilting
