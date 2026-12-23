/-
Root data, characters and torus values of the Cartan datum of type `A₂`.
-/
import Canon.Verlinde.Basic
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.WeylCharacter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The root system of type `A₂` and the characters of the fundamental weights

Values of the root system notions of `Canon.RootSystem` on the Cartan datum
`QuantumGroup.CartanDatum.typeA 2` of `sl₃`: the pairing of the root lattice with the weight
lattice is `(β, x) = β₁ x₁ + β₂ x₂`, the highest root `α₁ + α₂` has square length `2`, the
weights `x` with `⟨x + ρ, θ^∨⟩ < m` are the pairs of integers `0 ≤ x₁, x₂` with
`x₁ + x₂ + 2 < m`, the positive roots are `α₁ + α₂`, `α₂` and `α₁`, the Cartan matrix has
determinant `3`, and three times the form on the weights is
`2 x₁ y₁ + x₁ y₂ + x₂ y₁ + 2 x₂ y₂`.  The characters of the two fundamental weights have three
monomials each, and the value of `e^μ` at the point `t_σ` of the maximal torus at level `k` is
`exp (2 π i · 3 (μ, σ + ρ) / (3 (k + 3)))`.
-/

namespace Verlinde

namespace TypeA2

open QuantumGroup QuantumGroup.CartanDatum

/-- The Cartan matrix of type `A₂`. -/
theorem cartan_eq : (typeA 2).cartan = !![2, -1; -1, 2] := by
  decide

/-- The symmetrizers of type `A₂` are `1`. -/
theorem d_apply (i : Fin 2) : (typeA 2).d i = 1 := rfl

/-- The pairing of a root-lattice vector with a weight in type `A₂`. -/
theorem form_eq (β x : Fin 2 → ℤ) : (typeA 2).form β x = β 0 * x 0 + β 1 * x 1 := by
  simp [form, Fin.sum_univ_two, d_apply]

/-- The highest root of type `A₂` has square length `2`. -/
theorem rootNorm_highestRoot : (typeA 2).rootNorm (typeA 2).highestRoot = 2 := by
  rw [typeA2_highestRoot]
  decide

/-- Pairing a weight of type `A₂` with the coroot of the highest root returns the sum of its
coordinates. -/
theorem corootPairing_highestRoot (x : Fin 2 → ℤ) :
    (typeA 2).corootPairing (typeA 2).highestRoot x = x 0 + x 1 := by
  rw [corootPairing, rootNorm_highestRoot, typeA2_highestRoot, form_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- In type `A₂` the dominant weights `x` with `⟨x + ρ, θ^∨⟩ < m` are the pairs of integers
`0 ≤ x₁, x₂` with `x₁ + x₂ + 2 < m`. -/
theorem mem_alcoveLong (m : ℕ) (x : Fin 2 → ℤ) :
    x ∈ (typeA 2).alcoveLong m ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 + 2 < m := by
  simp only [alcoveLong, alcoveOf, Set.mem_ofPred_eq, corootPairing_highestRoot, IsDominant,
    Pi.add_apply, rho, Fin.forall_fin_two]
  constructor
  · rintro ⟨-, -, ⟨h0, h1⟩, h2⟩
    exact ⟨h0, h1, by omega⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨typeA2_isFiniteType_and_isIndecomposable.1,
      typeA2_isFiniteType_and_isIndecomposable.2, ⟨h0, h1⟩, by omega⟩

/-- The alcove sets of type `A₂` are finite. -/
theorem alcoveLong_finite (m : ℕ) : ((typeA 2).alcoveLong m).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) m).prod (Set.finite_Icc (0 : ℤ) m)).image
    (fun p : ℤ × ℤ => ![p.1, p.2]) |>.subset ?_
  intro x hx
  obtain ⟨h0, h1, h2⟩ := (mem_alcoveLong m x).1 hx
  refine ⟨(x 0, x 1), ⟨⟨h0, by omega⟩, ⟨h1, by omega⟩⟩, ?_⟩
  funext j
  fin_cases j <;> rfl

/-- A product over the positive roots of type `A₂` has three factors. -/
theorem finprod_mem_positiveRoots {M : Type*} [CommMonoid M] (F : (Fin 2 → ℤ) → M) :
    ∏ᶠ β ∈ (typeA 2).positiveRoots, F β = F ![1, 1] * F ![0, 1] * F ![1, 0] := by
  rw [positiveRoots_typeA2, finprod_mem_coe_finset, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]

/-- The Cartan matrix of type `A₂` has determinant `3`. -/
theorem det_cartan : (typeA 2).cartan.det = 3 := by
  rw [Matrix.det_fin_two]
  decide

/-- The index of the root lattice of type `A₂` in the weight lattice is `3`. -/
theorem index_eq : (typeA 2).index = 3 :=
  det_cartan

/-- For type `A₂` three times the form on the weights is
`2 x₁ y₁ + x₁ y₂ + x₂ y₁ + 2 x₂ y₂`. -/
theorem scaledWeightForm_eq (x y : Fin 2 → ℤ) :
    (typeA 2).scaledWeightForm x y = 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
  rw [scaledWeightForm, cartan_eq, Matrix.adjugate_fin_two_of]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, d_apply, Matrix.mul_apply, Matrix.diagonal]
  ring

/-- A sum over the monomials of the character of the first fundamental weight of `sl₃`, weighted
by their coefficients, is the sum of the values at the three weights of the vector
representation. -/
theorem sum_coeff_weylCharacter_fundamental {R : Type*} [Ring R] (F : (Fin 2 → ℤ) → R) :
    (((typeA 2).weylCharacter ![1, 0]).coeff.sum fun μ m => (m : R) * F μ) =
      F ![1, 0] + F ![-1, 1] + F ![0, -1] := by
  have h0 : ∀ μ : Fin 2 → ℤ, ((0 : ℤ) : R) * F μ = 0 := fun μ => by rw [Int.cast_zero, zero_mul]
  have hadd : ∀ (μ : Fin 2 → ℤ) (a b : ℤ),
      ((a + b : ℤ) : R) * F μ = (a : R) * F μ + (b : R) * F μ :=
    fun μ a b => by rw [Int.cast_add, add_mul]
  rw [weylCharacter_fundamental_of_typeA2 _ cartan_eq, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' h0 hadd, Finsupp.sum_add_index' h0 hadd,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _), Int.cast_one, one_mul, one_mul, one_mul]

/-- A sum over the monomials of the character of the second fundamental weight of `sl₃`,
weighted by their coefficients, is the sum of the values at the three weights of the dual of the
vector representation. -/
theorem sum_coeff_weylCharacter_fundamental_dual {R : Type*} [Ring R] (F : (Fin 2 → ℤ) → R) :
    (((typeA 2).weylCharacter ![0, 1]).coeff.sum fun μ m => (m : R) * F μ) =
      F ![0, 1] + F ![1, -1] + F ![-1, 0] := by
  have h0 : ∀ μ : Fin 2 → ℤ, ((0 : ℤ) : R) * F μ = 0 := fun μ => by rw [Int.cast_zero, zero_mul]
  have hadd : ∀ (μ : Fin 2 → ℤ) (a b : ℤ),
      ((a + b : ℤ) : R) * F μ = (a : R) * F μ + (b : R) * F μ :=
    fun μ a b => by rw [Int.cast_add, add_mul]
  rw [weylCharacter_fundamental_dual_of_typeA2 _ cartan_eq, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' h0 hadd, Finsupp.sum_add_index' h0 hadd,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _), Int.cast_one, one_mul, one_mul, one_mul]

/-- The value of the character `e^μ` at the point `t_σ` of the maximal torus of `sl₃` at level
`k`: the exponent is `2 π i` times `3 (μ, σ + ρ) / (3 (k + 3))`. -/
theorem torusCharacter_eq (k : ℕ) (μ σ : Fin 2 → ℤ) :
    torusCharacter (typeA 2) k μ σ = Complex.exp (2 * Real.pi * Complex.I *
      ((2 * μ 0 * (σ 0 + 1) + μ 0 * (σ 1 + 1) + μ 1 * (σ 0 + 1) + 2 * μ 1 * (σ 1 + 1) : ℤ) : ℂ) /
        (3 * ((k : ℂ) + 3))) := by
  rw [torusCharacter, scaledWeightForm_eq, index_eq, rootNorm_highestRoot,
    typeA2_dualCoxeterNumber]
  congr 1
  simp only [Pi.add_apply, rho]
  have hk : ((k : ℂ) + 3) ≠ 0 := by
    have : ((k : ℂ) + 3) = ((k + 3 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  push_cast
  field_simp

/-- Two exponentials whose exponents differ by `π i` cancel. -/
theorem exp_add_exp_eq_zero {a b : ℂ} (h : a = b + Real.pi * Complex.I) :
    Complex.exp a + Complex.exp b = 0 := by
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Two twelfth roots of unity whose exponents differ by `6` cancel. -/
theorem exp_twelfth_add_eq_zero (m n : ℤ) (h : m = n + 6) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (3 * (((1 : ℕ) : ℂ) + 3))) +
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (3 * (((1 : ℕ) : ℂ) + 3))) = 0 := by
  apply exp_add_exp_eq_zero
  rw [h]
  push_cast
  ring

/-- The twelfth root of unity of exponent `4 n` is the third root of unity of exponent `n`. -/
theorem exp_twelfth_eq (m n : ℤ) (h : m = 4 * n) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (3 * (((1 : ℕ) : ℂ) + 3))) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 3) := by
  rw [h]
  congr 1
  push_cast
  ring

/-- The two primitive third roots of unity have sum `-1`. -/
theorem exp_third_add_exp_third :
    Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 3) +
      Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / 3) = -1 := by
  have h1 : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / 3 =
      -((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      2 * Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) := by
    rw [Complex.cos]
    ring
  rw [h1, h2, hcos, ← Complex.ofReal_cos, hc]
  push_cast
  ring

end TypeA2

end Verlinde
