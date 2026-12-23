/-
Ordered monomials in divided root vectors, in increasing and in decreasing order.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.SerreLadder
import Canon.Lemmas.QuantumGroup.VermaTypeATwo
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.QuantumGroup.PBW

/-!
# Ordered monomials in divided root vectors: increasing and decreasing order

The monomials `Canon.QuantumGroup.rMatrixMonomialE` and `Canon.LusztigSpecialisation.formMonomialF`
of the R-matrix multiply the divided powers of the root vectors of a word in the order of the word.
`QuantumGroup.Uq.posDividedMonomial` and `QuantumGroup.Uq.negDividedMonomial` multiply the same
factors in the opposite order, and `QuantumGroup.Uq.posPBWMonomial` multiplies undivided powers in
the order of the word.

## Main results

* `Published3.Links.IncreasingMonomial.rMatrixMonomialE_eq`: the monomial in the `E_γ` is
  `posPBWMonomial` divided by the quantum factorials.
* `Published3.Links.IncreasingMonomial.rMatrixMonomialE_eq_pbwMonomialE`: the same for a root datum
  with any lattice.
* `Published3.Links.IncreasingMonomial.rMatrixMonomialE_eq_prod`,
  `Published3.Links.IncreasingMonomial.formMonomialF_eq_prod`: the factors are those of
  `posDividedMonomial` and `negDividedMonomial`.
* `Published3.Links.IncreasingMonomial.rMatrixMonomialE_ne`,
  `Published3.Links.IncreasingMonomial.formMonomialF_ne`: in type `A₂` the order matters.
-/

namespace Published3.Links.IncreasingMonomial

open QuantumGroup

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)
  (w : List I) (m : Fin w.length → ℕ)

/-- The monomial `E₁^(m₁) ⋯ Eₜ^(mₜ)` is the product in increasing order of the factors of
`posDividedMonomial`, which multiplies them in decreasing order. -/
theorem rMatrixMonomialE_eq_prod :
    Canon.QuantumGroup.rMatrixMonomialE C.toOther.rootLattice q w m =
      Uq.otherEquiv C q (List.ofFn fun r =>
        dividedPowerB (q ^ C.d (w.get r)) (Uq.posRootVector k q C w r) (m r)).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, RootVector.otherEquiv_dividedPower,
    RootVector.otherEquiv_posRootVector]
  rfl

/-- The monomial `E₁^(m₁) ⋯ Eₜ^(mₜ)` in divided powers is the monomial in powers, in the same
order, divided by the quantum factorials. -/
theorem rMatrixMonomialE_eq :
    Canon.QuantumGroup.rMatrixMonomialE C.toOther.rootLattice q w m =
      (∏ r, (qFactorial (q ^ C.d (w.get r)) (m r))⁻¹) •
        Uq.otherEquiv C q (Uq.posPBWMonomial k q C w m) := by
  simp only [Uq.posPBWMonomial, map_list_prod, List.map_ofFn, Function.comp_def, map_pow,
    RootVector.otherEquiv_posRootVector, ← Canon.prod_ofFn_smul, ← otherQFactorial_eq]
  rfl

/-- For a root datum with any lattice, the monomial `E₁^(m₁) ⋯ Eₜ^(mₜ)` is the monomial in powers
for the generators `E_i`, `F_i`, `K_α`, `K_{-α}`, divided by the quantum factorials. -/
theorem rMatrixMonomialE_eq_pbwMonomialE {X : Type*} [AddCommGroup X]
    (R : Canon.RootDatum C.toOther X) :
    Canon.QuantumGroup.rMatrixMonomialE R q w m =
      (∏ r, (qFactorial (q ^ C.d (w.get r)) (m r))⁻¹) •
        pbwMonomialE q C Canon.QuantumGroup.E Canon.QuantumGroup.F
          (fun i => Canon.QuantumGroup.K (R.root i)) (fun i => Canon.QuantumGroup.K (-R.root i))
          w m := by
  simp only [pbwMonomialE, ← RootVector.rootVectorE_eq, ← Canon.prod_ofFn_smul,
    ← otherQFactorial_eq]
  rfl

/-- The monomial `F₁^(m₁) ⋯ Fₜ^(mₜ)` is the product in increasing order of the factors of
`negDividedMonomial`, which multiplies them in decreasing order. -/
theorem rMatrixMonomialF_eq_prod :
    Canon.QuantumGroup.rMatrixMonomialF C.toOther.rootLattice q w m =
      Uq.otherEquiv C q (List.ofFn fun r =>
        dividedPowerB (q ^ C.d (w.get r)) (Uq.negRootVector k q C w r) (m r)).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, RootVector.otherEquiv_dividedPower,
    RootVector.otherEquiv_negRootVector]
  rfl

/-- The monomial `F₁^(m₁) ⋯ Fₜ^(mₜ)` of Lusztig's form, over `ℚ(q)`, is the product in increasing
order of the factors of `negDividedMonomial`. -/
theorem formMonomialF_eq_prod :
    (Canon.LusztigSpecialisation.formMonomialF C.toOther w m :
        Canon.GenericQuantumGroup C.toOther) =
      Uq.genericEquiv C (List.ofFn fun r => dividedPowerB (genericParameter ℚ ^ C.d (w.get r))
        (Uq.negRootVector (RatFunc ℚ) (genericParameter ℚ) C w r) (m r)).prod :=
  rMatrixMonomialF_eq_prod C (genericParameter ℚ) w m

/-- In type `A₂` the monomials in the `E_γ` in increasing and in decreasing order differ: for the
word `[0, 1, 0]` and the exponents `1, 0, 1` they are `E₀ E₁` and `E₁ E₀`. -/
theorem rMatrixMonomialE_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Canon.QuantumGroup.rMatrixMonomialE (CartanDatum.typeA 2).toOther.rootLattice q [0, 1, 0]
        ![1, 0, 1] ≠
      Uq.otherEquiv (CartanDatum.typeA 2) q
        (Uq.posDividedMonomial k q (CartanDatum.typeA 2) [0, 1, 0] ![1, 0, 1]) := by
  rw [rMatrixMonomialE_eq_prod, (Uq.otherEquiv _ q).injective.ne_iff, Uq.posDividedMonomial]
  have h := Uq.E_mul_E_ne_of_cartan_ne_zero (k := k) (q := q)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) (i := 0) (j := 1) (by decide) (by decide)
  have h0 := VermaModuleB.typeATwo_posRootVector_zero k q
  have h2 := VermaModuleB.typeATwo_posRootVector_two hq
  simpa [List.ofFn_succ, dividedPower_zero, dividedPower_one, h0, h2] using h

/-- In type `A₂` the monomials in the `F_γ` in increasing and in decreasing order differ: for the
word `[0, 1, 0]` and the exponents `1, 0, 1` they are `F₀ F₁` and `F₁ F₀`. -/
theorem formMonomialF_ne :
    (Canon.LusztigSpecialisation.formMonomialF (CartanDatum.typeA 2).toOther [0, 1, 0]
        ![1, 0, 1] : Canon.GenericQuantumGroup (CartanDatum.typeA 2).toOther) ≠
      Uq.genericEquiv (CartanDatum.typeA 2) (Uq.negDividedMonomial (RatFunc ℚ)
        (genericParameter ℚ) (CartanDatum.typeA 2) [0, 1, 0] ![1, 0, 1]) := by
  rw [formMonomialF_eq_prod, (Uq.genericEquiv _).injective.ne_iff, Uq.negDividedMonomial]
  have h := Uq.F_mul_F_ne_of_cartan_ne_zero (k := RatFunc ℚ) (q := genericParameter ℚ)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) (i := 0) (j := 1) (by decide) (by decide)
  have h0 := VermaModuleB.typeATwo_negRootVector_zero (RatFunc ℚ) (genericParameter ℚ)
  have h2 := VermaModuleB.typeATwo_negRootVector_two (k := RatFunc ℚ) (q := genericParameter ℚ)
    fun n hn => Canon.NegativeHalf.qVar_pow_ne_one n (Nat.pos_of_ne_zero hn)
  simpa [List.ofFn_succ, dividedPower_zero, dividedPower_one, h0, h2] using h

end Published3.Links.IncreasingMonomial
