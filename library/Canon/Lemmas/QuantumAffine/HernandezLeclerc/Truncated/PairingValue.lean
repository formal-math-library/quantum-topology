/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The value of a word of raising currents on a word of lowering currents

A polynomial in the variables of a list stands for the combination of the words of lowering modes
on a highest vector with these exponents.  A raising current removes one variable of its node: the
Cartan series left at its place is moved to the highest vector, picking up one linear fractional
factor for each later variable.  Repeating this gives the coefficient of the highest vector.

## Main definitions

* `QuantumAffine.currentFactor`: the series `(t - x u) / (1 - t x u)`.
* `QuantumAffine.modeFunctional`: the pairing of a polynomial with the modes of a Cartan series.
* `QuantumAffine.wordSeries`: the Cartan series moved through the variables of a list.
* `QuantumAffine.removeVariable`: the effect of removing one variable.
* `QuantumAffine.pairingValue`: the coefficient of the highest vector.
-/

open scoped Polynomial

namespace QuantumAffine

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The expansion of `(t - x u) / (1 - t x u)` at `u = 0`. -/
noncomputable def currentFactor (t : K) (x : R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    if n = 0 then algebraMap K R t else algebraMap K R (t ^ (n + 1) - t ^ (n - 1)) * x ^ n

/-- The defining equation of `currentFactor`. -/
theorem currentFactor_mul (t : K) (x : R) :
    currentFactor t x * (1 - PowerSeries.C (algebraMap K R t * x) * PowerSeries.X) =
      PowerSeries.C (algebraMap K R t) - PowerSeries.C x * PowerSeries.X := by
  rw [mul_sub, mul_one, ← mul_assoc]
  refine PowerSeries.ext fun n => ?_
  rcases n with - | n
  · simp [currentFactor]
  rw [map_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, if_neg n.succ_ne_zero, PowerSeries.coeff_C]
  simp only [currentFactor, PowerSeries.coeff_mk, if_neg n.succ_ne_zero, zero_sub]
  rcases n with - | n
  · simp only [if_pos, map_sub, map_pow, pow_zero, zero_add, map_one, Nat.sub_self]
    ring
  · simp only [if_neg n.succ_ne_zero, map_sub, map_pow, Nat.add_sub_cancel]
    ring

/-- A morphism carries factors to factors. -/
theorem map_currentFactor {S : Type*} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (t : K) (x : R) :
    PowerSeries.map (f : R →+* S) (currentFactor t x) = currentFactor t (f x) := by
  refine PowerSeries.ext fun n => ?_
  simp only [currentFactor, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- `P ↦ ∑ P_n s_n - P_0 s'`: the pairing with the modes `s n` of the series at infinity and the
zero mode `s'` of the series at zero. -/
noncomputable def modeFunctional (s : PowerSeries R) (s' : R) : R[X] →ₗ[R] R :=
  Polynomial.lsum (fun n => LinearMap.mulRight R (PowerSeries.coeff n s)) -
    s' • Polynomial.lcoeff R 0

/-- The value of `modeFunctional`. -/
theorem modeFunctional_apply (s : PowerSeries R) (s' : R) (P : R[X]) :
    modeFunctional s s' P = (P.sum fun n r => r * PowerSeries.coeff n s) - s' * P.coeff 0 :=
  rfl

/-- A morphism carries the pairing to the pairing. -/
theorem map_modeFunctional {S : Type*} [CommRing S] (f : R →+* S) (s : PowerSeries R) (s' : R)
    (P : R[X]) : f (modeFunctional s s' P) =
      modeFunctional (PowerSeries.map f s) (f s') (P.map f) := by
  rw [modeFunctional_apply, modeFunctional_apply, map_sub, map_mul, Polynomial.coeff_map]
  congr 1
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.map_add, Polynomial.sum_add_index _ _ _ (fun n => zero_mul _)
      fun n x y => add_mul x y _, Polynomial.sum_add_index _ _ _ (fun n => zero_mul _)
      fun n x y => add_mul x y _, map_add, hP, hQ]
  | monomial n r =>
    rw [Polynomial.map_monomial]
    refine (congrArg f (Polynomial.sum_monomial_index r _ (zero_mul _))).trans
      (Eq.trans ?_ (Polynomial.sum_monomial_index (f r) _ (zero_mul _)).symm)
    rw [map_mul, PowerSeries.coeff_map]

variable {I σ : Type*} [DecidableEq σ]

/-- Reading a polynomial as a polynomial in the variable `a`. -/
noncomputable def splitVariable (a : σ) : MvPolynomial σ K →ₐ[K] (MvPolynomial σ K)[X] :=
  MvPolynomial.aeval fun b => if b = a then Polynomial.X else Polynomial.C (MvPolynomial.X b)

variable (node : σ → I) (t : I → I → K)

/-- The series of the node `j` moved through the variables of `l` to a vector on which it is
`ψ j`. -/
noncomputable def wordSeries (ψ : I → PowerSeries K) (j : I) (l : List σ) :
    PowerSeries (MvPolynomial σ K) :=
  PowerSeries.map MvPolynomial.C (ψ j) *
    (l.map fun b => currentFactor (t j (node b)) (MvPolynomial.X b : MvPolynomial σ K)).prod

/-- The zero mode of the series at zero moved through the variables of `l`. -/
noncomputable def wordZeroMode (ψ' : I → K) (j : I) (l : List σ) : MvPolynomial σ K :=
  MvPolynomial.C (ψ' j * (l.map fun b => (t j (node b))⁻¹).prod)

variable (ψ : I → PowerSeries K) (ψ' : I → K)

/-- The effect of the raising current with polynomial `P` at node `j` on the variable `a` which is
followed by the variables `after`. -/
noncomputable def removeVariable (j : I) (after : List σ) (a : σ) (P : K[X]) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  ((modeFunctional (wordSeries node t ψ j after) (wordZeroMode node t ψ' j after)).restrictScalars
      K) ∘ₗ LinearMap.mulLeft K (P.map MvPolynomial.C) ∘ₗ (splitVariable a).toLinearMap

variable [DecidableEq I] {M : Type*} [AddCommGroup M] [Module K M]

/-- The sum over the variables of the node `j` of the list after `before` that can be removed. -/
noncomputable def removeSum (j : I) (P : K[X]) (δ : K)
    (g : List σ → MvPolynomial σ K →ₗ[K] M) :
    List σ → List σ → MvPolynomial σ K →ₗ[K] M
  | _, [] => 0
  | before, a :: after =>
    (if node a = j then
        δ • (g (before ++ after) ∘ₗ removeVariable node t ψ ψ' j after a P) else 0) +
      removeSum j P δ g (before ++ [a]) after

/-- The coefficient of the highest vector in a word of raising currents, the first entry acting
first, on the combination of words given by the variables of a list and a polynomial. -/
noncomputable def pairingValue (δ : I → K) :
    List (I × K[X]) → List σ → MvPolynomial σ K →ₗ[K] K
  | [], _ => (MvPolynomial.aeval fun _ => (1 : K)).toLinearMap
  | (j, P) :: ys, l => removeSum node t ψ ψ' j P (δ j) (pairingValue δ ys) [] l

end QuantumAffine
