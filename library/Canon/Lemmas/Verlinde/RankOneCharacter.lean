/-
The Weyl characters of a Cartan datum of rank one and their values on the maximal torus.
-/
import Canon.QuantumGroup.WeylCharacter
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.RootSystem.WeylCharacter
import Canon.Lemmas.Verlinde.TypeA1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weyl characters in rank one

For a Cartan datum of rank one the Weyl character of the weight `n ≥ 0` is
`e^n + e^(n - 2) + ⋯ + e^(-n)`.  A sum over its monomials, weighted by the coefficients, is
therefore a sum of `n + 1` terms, and its value at the point `e^(i x)` of the torus is
`sin ((n + 1) x) / sin x`.  This file also gives the determinant of the Cartan matrix and the
form on the weights of the Cartan datum `QuantumGroup.CartanDatum.typeA 1` of `sl₂`.
-/

namespace Verlinde

open Finset QuantumGroup QuantumGroup.CartanDatum

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one the alternant of `x` is `e^x - e^(-x)`. -/
theorem weylAlternant_eq_sub_of_unique (x : I → ℤ) :
    C.weylAlternant x = AddMonoidAlgebra.single x 1 - AddMonoidAlgebra.single (-x) 1 := by
  rw [weylAlternant, C.finsum_weylGroup_of_unique]
  simp [det_neg_of_unique, sub_eq_add_neg, AddMonoidAlgebra.single_neg]

/-- In rank one the character of the weight `n ≥ 0` is the sum of the `e^(x - j α)` for
`0 ≤ j ≤ n`. -/
theorem weylCharacter_eq_sum_of_unique (x : I → ℤ) (n : ℕ) (hx : x default = n) :
    C.weylCharacter x = ∑ j ∈ range (n + 1),
      AddMonoidAlgebra.single (x - j • C.simpleRoot default) (1 : ℤ) := by
  have hα : ∀ j : ℕ, -C.rho + (x - j • C.simpleRoot default) =
      x + C.rho - (j + 1) • C.simpleRoot default := by
    intro j
    funext i
    rw [Unique.eq_default i]
    simp [simpleRoot, rho, C.cartan_diag]
    ring
  have hlast : x + C.rho - (n + 1) • C.simpleRoot default = -(x + C.rho) := by
    funext i
    rw [Unique.eq_default i]
    simp [simpleRoot, rho, C.cartan_diag, hx]
    ring
  have hρ : C.weylAlternant C.rho ≠ 0 := by
    rw [weylAlternant_eq_sub_of_unique, sub_ne_zero]
    intro h
    have h1 := AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h
    have h2 := congrFun h1 default
    simp [rho] at h2
  refine weylCharacter_eq_of_weylAlternant_mul_eq C hρ ?_
  have hterm : ∀ j : ℕ, (AddMonoidAlgebra.single C.rho 1 - AddMonoidAlgebra.single (-C.rho) 1) *
      AddMonoidAlgebra.single (x - j • C.simpleRoot default) (1 : ℤ) =
      AddMonoidAlgebra.single (x + C.rho - j • C.simpleRoot default) (1 : ℤ) -
        AddMonoidAlgebra.single (x + C.rho - (j + 1) • C.simpleRoot default) (1 : ℤ) := by
    intro j
    rw [sub_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one,
      hα j]
    congr 2
    abel
  rw [weylAlternant_eq_sub_of_unique, weylAlternant_eq_sub_of_unique, mul_sum,
    sum_congr rfl fun j _ => hterm j,
    sum_range_sub' (fun j : ℕ =>
      AddMonoidAlgebra.single (x + C.rho - j • C.simpleRoot default) (1 : ℤ)),
    hlast, zero_smul, sub_zero]

/-- In rank one a sum over the monomials `e^μ` of the character of the weight `n ≥ 0`, weighted
by their coefficients, is the sum of the values at the `n + 1` weights `x - j α`. -/
theorem sum_coeff_weylCharacter_of_unique {R : Type*} [Ring R] (F : (I → ℤ) → R) (x : I → ℤ)
    (n : ℕ) (hx : x default = n) :
    ((C.weylCharacter x).coeff.sum fun μ m => (m : R) * F μ) =
      ∑ j ∈ range (n + 1), F (x - j • C.simpleRoot default) := by
  rw [weylCharacter_eq_sum_of_unique C x n hx, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun μ => by rw [Int.cast_zero, zero_mul])
      (fun μ a b => by rw [Int.cast_add, add_mul])]
  refine sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [Int.cast_zero, zero_mul]),
    Int.cast_one, one_mul]

end RankOne

namespace TypeA1

/-- The determinant of the Cartan matrix of type `A₁` is `2`. -/
theorem index_eq : (typeA 1).index = 2 :=
  det_cartan

/-- For type `A₁` the integer form on the weights is the product of the coordinates. -/
theorem scaledWeightForm_eq (x y : Fin 1 → ℤ) : (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
  simp [scaledWeightForm, dotProduct, Matrix.mulVec, Matrix.adjugate_subsingleton, d_apply]

/-- For `sl₂` a sum over the monomials of the character of the weight `n ≥ 0`, weighted by
their coefficients, is the sum of the values at the weights `n, n - 2, …, -n`. -/
theorem sum_coeff_weylCharacter {R : Type*} [Ring R] (F : (Fin 1 → ℤ) → R) (n : ℕ) :
    (((typeA 1).weylCharacter fun _ => (n : ℤ)).coeff.sum fun μ m => (m : R) * F μ) =
      ∑ j ∈ range (n + 1), F fun _ => (n : ℤ) - 2 * j := by
  rw [sum_coeff_weylCharacter_of_unique (typeA 1) F (fun _ => (n : ℤ)) n rfl]
  refine sum_congr rfl fun j _ => congrArg F ?_
  funext i
  rw [Pi.sub_apply, Pi.smul_apply, simpleRoot_apply, nsmul_eq_mul]
  ring

end TypeA1

/-- The character of the representation of dimension `n + 1` of `SL₂` at the point `e^z` of the
torus: `(e^z - e^(-z)) * ∑ j ≤ n, e^((n - 2 j) z) = e^((n + 1) z) - e^(-(n + 1) z)`. -/
theorem exp_sub_exp_neg_mul_sum_exp (z : ℂ) (n : ℕ) :
    (Complex.exp z - Complex.exp (-z)) * ∑ j ∈ range (n + 1), Complex.exp (((n : ℂ) - 2 * j) * z) =
      Complex.exp (((n : ℂ) + 1) * z) - Complex.exp (-(((n : ℂ) + 1) * z)) := by
  have hterm : ∀ j : ℕ, (Complex.exp z - Complex.exp (-z)) * Complex.exp (((n : ℂ) - 2 * j) * z) =
      Complex.exp (((n : ℂ) + 1 - 2 * j) * z) -
        Complex.exp (((n : ℂ) + 1 - 2 * ((j + 1 : ℕ) : ℂ)) * z) := by
    intro j
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    · ring
    · push_cast
      ring
  rw [mul_sum, sum_congr rfl fun j _ => hterm j,
    sum_range_sub' (fun j : ℕ => Complex.exp (((n : ℂ) + 1 - 2 * (j : ℂ)) * z))]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

/-- The character of the representation of dimension `n + 1` of `SL₂` at the point `e^(i x)` of
the torus is `sin ((n + 1) x) / sin x`, when `sin x` is not zero. -/
theorem sum_exp_eq_sin_div_sin (x : ℝ) (hx : Real.sin x ≠ 0) (n : ℕ) :
    ∑ j ∈ range (n + 1), Complex.exp (((n : ℂ) - 2 * j) * (x * Complex.I)) =
      ((Real.sin (((n : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ) := by
  have h := exp_sub_exp_neg_mul_sum_exp (x * Complex.I) n
  have h1 : ∀ y : ℝ, Complex.exp (y * Complex.I) - Complex.exp (-(y * Complex.I)) =
      2 * Complex.I * (Real.sin y : ℂ) := by
    intro y
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  have h2 : ((n : ℂ) + 1) * (x * Complex.I) = (((n : ℝ) + 1) * x : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h2, h1, h1] at h
  have hx' : (Real.sin x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [Complex.ofReal_div, eq_div_iff hx']
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  linear_combination h

end Verlinde
