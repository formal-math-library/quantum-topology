import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Other.Proofs.QuantumGroup.WeightModule

/-!
# The formal character of a module of the quantum group

`Canon.QuantumGroup.formalCharacter` records a weight by its coordinates in the fundamental weights,
the official `QuantumGroup.character` by the additive map `QuantumGroup.CartanDatum.weight` of the
root lattice. For a finite-dimensional module, and a parameter that is not a root of unity, the two
characters are equal after this change of the exponents.

## Main results

* `Published3.Links.weightSpace_eq`: the weight spaces are the same.
* `Published3.Links.exists_eq_weight`: every weight of a finite-dimensional module has integral
  coordinates in the fundamental weights.
* `Published3.Links.mapDomain_formalCharacter`: the characters agree.
-/

open QuantumGroup

namespace Published3.Links

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]

/-- A weight of a finite-dimensional module is the additive map of integral coordinates in the
fundamental weights, if the parameter is not a root of unity. -/
theorem exists_eq_weight [Module.Finite k V] (hq : ¬ IsOfFinOrder q) {wt : (I →₀ ℤ) →+ ℤ}
    (hwt : weightSpace q (RootDatum.rootLattice C) V wt ≠ ⊥) : ∃ x : I → ℤ, wt = C.weight x := by
  refine C.exists_weight_eq fun i => ?_
  have hq' : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1 := fun m hm h =>
    hq (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩)
  have hp := Uq.zpow_ne_one_of_not_root (C := C) hq' i
  have hp' : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := fun n hn => by
    simpa using hp n (by exact_mod_cast hn)
  have h := Uq.isQuantumSl2Triple (q := q) (R := RootDatum.rootLattice C) (V := V) i
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hwt
  obtain ⟨m, hm⟩ := h.sq_eigenvalue hp
    (fun x => (h.isNilpotent_E hp').imp fun N hN => by rw [hN, LinearMap.zero_apply])
    (fun x => (h.isNilpotent_F hp').imp fun N hN => by rw [hN, LinearMap.zero_apply])
    hv0 (hv ((RootDatum.rootLattice C).root i))
  refine ⟨m, ?_⟩
  have e : q ^ (2 * (wt (Finsupp.single i 1) - (C.d i : ℤ) * m)) = 1 := by
    rw [mul_sub, zpow_sub, mul_inv_eq_one]
    apply Units.ext
    rw [two_mul, zpow_add, Units.val_mul, ← pow_two]
    refine hm.trans ?_
    rw [← zpow_natCast, ← zpow_mul, mul_left_comm]
  by_contra hne
  exact hq' _ (mul_ne_zero two_ne_zero (sub_ne_zero.2 hne)) e

variable [Module (Canon.QuantumGroup C.toOther.rootLattice q) V]
  [IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V]
  (h : ∀ (u : Uq k q (RootDatum.rootLattice C)) (v : V), Uq.otherEquiv C q u • v = u • v)

include h

/-- On a space on which the two forms of the quantum group act alike, the weight spaces agree. -/
theorem weightSpace_eq (x : I → ℤ) : Canon.QuantumGroup.weightSpace C.toOther q V x =
    weightSpace q (RootDatum.rootLattice C) V (C.weight x) := by
  ext v
  rw [Canon.QuantumGroup.mem_weightSpace, mem_weightSpace_rootLattice_iff]
  refine forall_congr' fun i => ?_
  rw [← h, Uq.otherEquiv_K, CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]
  rfl

/-- The formal characters of a finite-dimensional module agree, for a parameter that is not a root
of unity: `Canon.QuantumGroup.formalCharacter`, with every exponent replaced by its additive map on
the root lattice, is `QuantumGroup.character`. -/
theorem mapDomain_formalCharacter [Module.Finite k V] (hq : ¬ IsOfFinOrder q) :
    (Canon.QuantumGroup.formalCharacter C.toOther q V).mapDomain C.weight =
      character q (RootDatum.rootLattice C) V := by
  let f : AddMonoidAlgebra ℤ (I → ℤ) →+ AddMonoidAlgebra ℤ ((I →₀ ℤ) →+ ℤ) :=
    { toFun := AddMonoidAlgebra.mapDomain C.weight
      map_zero' := AddMonoidAlgebra.mapDomain_zero _
      map_add' := AddMonoidAlgebra.mapDomain_add _ }
  have hf : Function.Injective f := AddMonoidAlgebra.mapDomain_injective C.weight_injective
  calc f (Canon.QuantumGroup.formalCharacter C.toOther q V) = ∑ᶠ x : I → ℤ,
        AddMonoidAlgebra.single (C.weight x)
          (Module.finrank k (weightSpace q (RootDatum.rootLattice C) V (C.weight x)) : ℤ) := by
        rw [Canon.QuantumGroup.formalCharacter, f.map_finsum_of_injective hf]
        refine finsum_congr fun x => ?_
        rw [← weightSpace_eq C q h]
        exact AddMonoidAlgebra.mapDomain_single
    _ = character q (RootDatum.rootLattice C) V := by
        rw [← finsum_mem_range (f := fun wt => AddMonoidAlgebra.single wt (Module.finrank k
          (weightSpace q (RootDatum.rootLattice C) V wt) : ℤ)) C.weight_injective, character]
        classical
        refine finsum_congr fun wt => ?_
        rw [finsum_eq_if]
        refine ite_eq_left_iff.2 fun hwt => ?_
        have h₀ : weightSpace q (RootDatum.rootLattice C) V wt = ⊥ := by
          by_contra hne
          obtain ⟨x, hx⟩ := exists_eq_weight C q hq hne
          exact hwt ⟨x, hx.symm⟩
        rw [h₀, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]

end Published3.Links
