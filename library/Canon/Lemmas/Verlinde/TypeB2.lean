/-
Root data, characters and roots of unity of the Cartan datum of type `B₂`.
-/
import Canon.RootSystem.Alcove
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.WeylCharacterB2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The root system of type `B₂` and the characters of the fundamental weights

Values of the root system notions of `Canon.RootSystem` on the Cartan datum
`QuantumGroup.CartanDatum.typeB2` of `so₅`, whose first simple root is the short one: the
pairing of the root lattice with the weight lattice is `(β, x) = β₁ x₁ + 2 β₂ x₂`, the highest
root `2 α₁ + α₂` has square length `4`, the weights `x` with `⟨x + ρ, θ^∨⟩ < m` are the pairs of
integers `0 ≤ x₁, x₂` with `x₁ + x₂ + 2 < m`, the positive roots are `2 α₁ + α₂`, `α₁ + α₂`,
`α₂` and `α₁`, and the Cartan matrix has determinant `2`.  The sines of the multiples of `π / 8`
that occur for `so₅` at level `1` are governed by `sin² (π / 8) cos² (π / 8) = 1 / 8`.

Twice the form on the weights for which the short roots have square length `2` is
`2 x₁ y₁ + 2 x₁ y₂ + 2 x₂ y₁ + 4 x₂ y₂`.  The character of the first fundamental weight, that of
the spin representation, has four monomials, and the character of the second, that of the vector
representation, has five.  The values of the characters at the points of the maximal torus at
level `1` are sums of eighth roots of unity, which come in pairs `e^(i x) + e^(-i x) = 2 cos x`
with `x` a multiple of `π / 4`.
-/

namespace Verlinde

namespace TypeB2

open QuantumGroup QuantumGroup.CartanDatum

/-- The pairing of a root-lattice vector with a weight in type `B₂`. -/
theorem form_eq (β x : Fin 2 → ℤ) : typeB2.form β x = β 0 * x 0 + 2 * (β 1 * x 1) := by
  simp [form, Fin.sum_univ_two, typeB2]
  ring

/-- The highest root of type `B₂` has square length `4`. -/
theorem rootNorm_highestRoot : typeB2.rootNorm typeB2.highestRoot = 4 := by
  rw [typeB2_highestRoot]
  decide

/-- Pairing a weight of type `B₂` with the coroot of the highest root returns the sum of its
coordinates. -/
theorem corootPairing_highestRoot (x : Fin 2 → ℤ) :
    typeB2.corootPairing typeB2.highestRoot x = x 0 + x 1 := by
  rw [corootPairing, rootNorm_highestRoot, typeB2_highestRoot, form_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- In type `B₂` the dominant weights `x` with `⟨x + ρ, θ^∨⟩ < m` are the pairs of integers
`0 ≤ x₁, x₂` with `x₁ + x₂ + 2 < m`. -/
theorem mem_alcoveLong (m : ℕ) (x : Fin 2 → ℤ) :
    x ∈ typeB2.alcoveLong m ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 + 2 < m := by
  simp only [alcoveLong, alcoveOf, Set.mem_ofPred_eq, corootPairing_highestRoot, IsDominant,
    Pi.add_apply, rho, Fin.forall_fin_two]
  constructor
  · rintro ⟨-, -, ⟨h0, h1⟩, h2⟩
    exact ⟨h0, h1, by omega⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨typeB2_isFiniteType_and_isIndecomposable.1,
      typeB2_isFiniteType_and_isIndecomposable.2, ⟨h0, h1⟩, by omega⟩

/-- The alcove sets of type `B₂` are finite. -/
theorem alcoveLong_finite (m : ℕ) : (typeB2.alcoveLong m).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) m).prod (Set.finite_Icc (0 : ℤ) m)).image
    (fun p : ℤ × ℤ => ![p.1, p.2]) |>.subset ?_
  intro x hx
  obtain ⟨h0, h1, h2⟩ := (mem_alcoveLong m x).1 hx
  refine ⟨(x 0, x 1), ⟨⟨h0, by omega⟩, ⟨h1, by omega⟩⟩, ?_⟩
  funext j
  fin_cases j <;> rfl

/-- A product over the positive roots of type `B₂` has four factors. -/
theorem finprod_mem_positiveRoots {M : Type*} [CommMonoid M] (F : (Fin 2 → ℤ) → M) :
    ∏ᶠ β ∈ typeB2.positiveRoots, F β = F ![2, 1] * F ![1, 1] * F ![0, 1] * F ![1, 0] := by
  rw [positiveRoots_typeB2, finprod_mem_coe_finset, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]

/-- The Cartan matrix of type `B₂` has determinant `2`. -/
theorem det_cartan : typeB2.cartan.det = 2 := by
  rw [Matrix.det_fin_two]
  decide

/-- `sin (π / 8) ^ 2 * cos (π / 8) ^ 2 = 1 / 8`. -/
theorem sin_sq_mul_cos_sq_pi_div_eight :
    Real.sin (Real.pi / 8) ^ 2 * Real.cos (Real.pi / 8) ^ 2 = 1 / 8 := by
  have h : Real.sin (Real.pi / 4) = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have h2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h] at h2
  linarith [h2]

/-- `(2 sin (π / 4)) ^ 2 = 2`. -/
theorem two_mul_sin_pi_div_four_sq : (2 * Real.sin (Real.pi / 4)) ^ 2 = 2 := by
  rw [Real.sin_pi_div_four, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact Real.sq_sqrt (by norm_num)

/-- The Cartan matrix of type `B₂`. -/
theorem cartan_eq : typeB2.cartan = !![2, -2; -1, 2] := by
  decide

/-- The symmetrizers of type `B₂` are `1` and `2`. -/
theorem d_eq : typeB2.d = ![1, 2] := rfl

/-- The determinant of the Cartan matrix of type `B₂`, the index of the root lattice in the
weight lattice, is `2`. -/
theorem index_eq : typeB2.index = 2 :=
  det_cartan

/-- For type `B₂` twice the form on the weights for which the short roots have square length `2`
is `2 x₁ y₁ + 2 x₁ y₂ + 2 x₂ y₁ + 4 x₂ y₂`. -/
theorem scaledWeightForm_eq (x y : Fin 2 → ℤ) :
    typeB2.scaledWeightForm x y =
      2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 + 4 * x 1 * y 1 := by
  rw [scaledWeightForm, cartan_eq, Matrix.adjugate_fin_two_of, d_eq]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal]
  ring

/-- A sum over the monomials of the character of the first fundamental weight of `so₅`, weighted
by their coefficients, is the sum of the values at the four weights of the spin
representation. -/
theorem sum_coeff_weylCharacter_spin {R : Type*} [Ring R] (F : (Fin 2 → ℤ) → R) :
    ((typeB2.weylCharacter ![1, 0]).coeff.sum fun μ m => (m : R) * F μ) =
      F ![1, 0] + F ![-1, 1] + F ![1, -1] + F ![-1, 0] := by
  have h0 : ∀ μ : Fin 2 → ℤ, ((0 : ℤ) : R) * F μ = 0 := fun μ => by rw [Int.cast_zero, zero_mul]
  have hadd : ∀ (μ : Fin 2 → ℤ) (a b : ℤ),
      ((a + b : ℤ) : R) * F μ = (a : R) * F μ + (b : R) * F μ :=
    fun μ a b => by rw [Int.cast_add, add_mul]
  rw [weylCharacter_spin_of_typeB2 _ cartan_eq, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' h0 hadd,
    Finsupp.sum_add_index' h0 hadd, Finsupp.sum_add_index' h0 hadd,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _), Int.cast_one, one_mul, one_mul, one_mul, one_mul]

/-- A sum over the monomials of the character of the second fundamental weight of `so₅`,
weighted by their coefficients, is the sum of the values at the five weights of the vector
representation. -/
theorem sum_coeff_weylCharacter_vector {R : Type*} [Ring R] (F : (Fin 2 → ℤ) → R) :
    ((typeB2.weylCharacter ![0, 1]).coeff.sum fun μ m => (m : R) * F μ) =
      F ![0, 1] + F ![2, -1] + F ![0, 0] + F ![-2, 1] + F ![0, -1] := by
  have h0 : ∀ μ : Fin 2 → ℤ, ((0 : ℤ) : R) * F μ = 0 := fun μ => by rw [Int.cast_zero, zero_mul]
  have hadd : ∀ (μ : Fin 2 → ℤ) (a b : ℤ),
      ((a + b : ℤ) : R) * F μ = (a : R) * F μ + (b : R) * F μ :=
    fun μ a b => by rw [Int.cast_add, add_mul]
  rw [weylCharacter_vector_of_typeB2 _ cartan_eq, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' h0 hadd, Finsupp.sum_add_index' h0 hadd,
    Finsupp.sum_add_index' h0 hadd, Finsupp.sum_add_index' h0 hadd,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _), Int.cast_one, one_mul, one_mul, one_mul, one_mul, one_mul]

/-- Two exponentials with opposite imaginary exponents: `e^(i x) + e^(-i x) = 2 cos x`. -/
theorem exp_add_exp_neg (a b : ℂ) (x : ℝ) (ha : a = (x : ℂ) * Complex.I)
    (hb : b = -((x : ℂ) * Complex.I)) :
    Complex.exp a + Complex.exp b = 2 * (Real.cos x : ℂ) := by
  rw [ha, hb, Complex.ofReal_cos, Complex.cos, neg_mul_eq_neg_mul]
  ring

/-- `cos (3 π / 4) = -√2 / 2`. -/
theorem cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]

/-- `cos (5 π / 4) = -√2 / 2`. -/
theorem cos_five_pi_div_four : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  have h : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_four]

end TypeB2

end Verlinde
