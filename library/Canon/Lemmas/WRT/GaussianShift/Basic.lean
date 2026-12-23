/-
Alternating shifts and the radial derivative of polynomials in several variables.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Pi

/-!
# Alternating shifts and radial derivatives

The alternating shift of a polynomial is the sum over the signs `ε` of `∏ εᵢ` times the
polynomial shifted by `ε`: the product over the variables of the central differences. The radial
derivative multiplies a monomial of exponent `e` by `∏ (eᵢ + 1)`: it is the product over the
variables of the operators `p ↦ ∂ (X p)`. A polynomial in dimensions whose alternating shift is
`2 ^ m` times the radial derivative of the average over spheres is the trace of a symmetrised
product of operators of spins.

## Main definitions

* `MvPolynomial.alternatingShift`
* `MvPolynomial.radialDerivative`
-/

noncomputable section

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [CommRing K]

/-- The substitution `Xᵢ ↦ Xᵢ + εᵢ`. -/
def signShift (ε : σ → ℤˣ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => X i + C ((ε i : ℤ) : K)

/-- The product over the variables of the central differences. -/
def alternatingShift [DecidableEq σ] : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  ∑ ε : σ → ℤˣ, ((∏ i, (ε i : ℤ) : ℤ) : K) • (signShift ε).toLinearMap

/-- The operator `∏ᵢ (∂ᵢ Xᵢ)`: a monomial of exponent `e` is multiplied by `∏ (eᵢ + 1)`. -/
def radialDerivative : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  (basisMonomials σ K).constr K fun e => monomial e ((∏ i, (e i + 1) : ℕ) : K)

/-- The radial derivative of a monomial. -/
theorem radialDerivative_monomial (e : σ →₀ ℕ) (a : K) :
    radialDerivative (monomial e a) = monomial e (a * ((∏ i, (e i + 1) : ℕ) : K)) := by
  have h : monomial e a = a • basisMonomials σ K e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [radialDerivative, h, map_smul, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

omit [Fintype σ] in
/-- The value of the shifted polynomial is the value at the shifted point. -/
theorem eval_signShift (ε : σ → ℤˣ) (v : σ → K) (p : MvPolynomial σ K) :
    eval v (signShift ε p) = eval (fun i => v i + ((ε i : ℤ) : K)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [signShift]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [signShift, map_mul] at hp ⊢; simp [hp]

/-- The value of the alternating shift is the alternating sum of the values at the shifted
points. -/
theorem eval_alternatingShift [DecidableEq σ] (v : σ → K) (p : MvPolynomial σ K) :
    eval v (alternatingShift p) =
      ∑ ε : σ → ℤˣ, ((∏ i, (ε i : ℤ) : ℤ) : K) * eval (fun i => v i + ((ε i : ℤ) : K)) p := by
  simp [alternatingShift, eval_signShift]

end MvPolynomial

end
