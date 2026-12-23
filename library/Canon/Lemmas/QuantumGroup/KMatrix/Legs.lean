/-
Exchanging and twisting the legs of elements of the completed tensor square.
-/
import Canon.QuantumGroup.UniversalKMatrix

/-!
# The legs of operators on tensor products

The elements `X₂₁` and `X^φ = (φ ⊗ id) X` are given by their operators on tensor products of objects
of `O_int`.  On a tensor `a ⊗ b` of elements of `U_q(𝔤)` they are `b ⊗ a` and `φ a ⊗ b`.

## Main results

* `QuantumGroup.OIntRep.flipTwo_tmul`: the exchange of the legs.
* `QuantumGroup.OIntRep.twistTwo_tmul`: an automorphism on the first leg.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k]
  [Fact C.IsFiniteType] {q : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The exchange of the legs takes the operators of `a ⊗ b` to those of `b ⊗ a`. -/
theorem flipTwo_tmul (a b : Uq k q (RootDatum.rootLattice C)) :
    flipTwo (fun M N : OIntRep C q => TensorProduct.map (M.ρ a) (N.ρ b)) =
      fun M N => TensorProduct.map (M.ρ b) (N.ρ a) :=
  funext fun _ => funext fun _ => TensorProduct.ext' fun _ _ => rfl

/-- The twist by an automorphism `φ` takes the operators of `a ⊗ b` to those of `φ a ⊗ b`. -/
theorem twistTwo_tmul
    (φ : Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C))
    (a b : Uq k q (RootDatum.rootLattice C)) :
    twistTwo φ (fun M N : OIntRep C q => TensorProduct.map (M.ρ a) (N.ρ b)) =
      fun M N => TensorProduct.map (M.ρ (φ a)) (N.ρ b) :=
  rfl

end QuantumGroup.OIntRep
