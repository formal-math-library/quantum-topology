/-
The formal character of a tensor product of representations of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Character.Basic
import Canon.Lemmas.Tilting.Ribbon.HighestWeightTensor
import Canon.Tilting.Category

/-!
# The formal character of a tensor product

The formal character of the tensor product of two finite-dimensional representations of type 1
of the restricted quantum group is the product of their formal characters in the group ring of
the weight lattice.

* `QuantumGroup.RestrictedUq.character_tensorRep`: the statement for `Hopf.tensorRep`.
* `Tilting.character_tensorObj`: the statement for the tensor product of the monoidal category
  of finite-dimensional representations.

Both factors have bases of weight vectors; the tensors of two basis vectors form a basis of the
tensor product, and the tensor of two weight vectors is a weight vector whose weight is the sum
of the two weights.
-/

universe u

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')

/-- The formal character of a tensor product of finite-dimensional representations of type 1
is the product of the formal characters. -/
theorem character_tensorRep [Module.Finite k V] [Module.Finite k V'] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) :
    character (Hopf.tensorRep ρ σ) = character ρ * character σ := by
  obtain ⟨n, b, y, hb⟩ := hρ.exists_basis_mem_weightSpace
  obtain ⟨m, c, y', hc⟩ := hσ.exists_basis_mem_weightSpace
  rw [character_eq_sum_of_basis ρ b y hb, character_eq_sum_of_basis σ c y' hc,
    character_eq_sum_of_basis (Hopf.tensorRep ρ σ) (b.tensorProduct c)
      (fun p => y p.1 + y' p.2) fun p => by
        rw [Module.Basis.tensorProduct_apply]
        exact tmul_mem_weightSpace (hb p.1) (hc p.2),
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The formal character of the tensor product of two finite-dimensional representations of
type 1 of the restricted quantum group, in particular of two tilting modules, is the product of
the formal characters. -/
theorem character_tensorObj (M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hM : RestrictedUq.IsTypeOne M.ρ) (hN : RestrictedUq.IsTypeOne N.ρ) :
    RestrictedUq.character (M ⊗ N).ρ =
      RestrictedUq.character M.ρ * RestrictedUq.character N.ρ :=
  RestrictedUq.character_tensorRep M.ρ N.ρ hM hN

end Tilting
