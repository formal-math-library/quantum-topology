import Canon.Lemmas.MainEquivalence.Frame.PoissonBracket

/-!
# Derivations of one factor of a product

A derivation of an algebra `A` acts on `A ⊗ R`, and on polynomials over `A ⊗ R`. Polynomials over
`R` are constants.

## Main definition

* `Derivation.tensorRight`: the derivation of `A ⊗ R`.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace Derivation

/-- An additive map that satisfies the rule of Leibniz as a derivation. -/
private def ofAdditive {S : Type*} [CommRing S] (d : S →+ S)
    (h : ∀ x y, d (x * y) = x * d y + y * d x) : Derivation ℤ S S :=
  Derivation.mk' d.toIntLinearMap h

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (d : Derivation k A A) (R : Type*)
  [CommRing R] [Algebra k R]

/-- **The derivation of `A ⊗ R`** that a derivation of `A` induces. -/
def tensorRight :=
  ofAdditive (S := A ⊗[k] R) (d.toLinearMap.rTensor R).toAddMonoidHom fun x y => by
    change d.toLinearMap.rTensor R (x * y) =
      x * d.toLinearMap.rTensor R y + y * d.toLinearMap.rTensor R x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_mul, mul_add, map_add, ha, hb]; abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [add_mul, mul_add, map_add, hc, hd]; abel
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm d b]

variable {R}

theorem tensorRight_tmul (a : A) (r : R) : d.tensorRight R (a ⊗ₜ[k] r) = d a ⊗ₜ[k] r := rfl

/-- Polynomials over the other factor are constants. -/
theorem coeffDerivation_tensorRight_map {σ : Type*} (t : MvPolynomial σ R) :
    coeffDerivation (d.tensorRight R)
      (map (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom t) = 0 := by
  induction t using MvPolynomial.induction_on with
  | C r =>
    rw [map_C, coeffDerivation_C]
    refine (congrArg C ?_).trans C_0
    exact (d.tensorRight_tmul 1 r).trans (by
      rw [Derivation.map_one_eq_zero, TensorProduct.zero_tmul])
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]
  | mul_X t l ht => rw [map_mul, Derivation.leibniz, ht, map_X, coeffDerivation_X, smul_zero,
      smul_zero, add_zero]

end Derivation
