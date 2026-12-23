/-
Roots of unity `exp (π i a)` and the numbers of the Cartan data of small rank.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.Highest

/-!
# Roots of unity `exp (π i a)` and determinants of small Cartan matrices

* `QuantumGroup.exp_pi_mul_I_mul_eq_iff`: `exp (π i a) = exp (π i b)` for real `a`, `b` exactly
  when `a - b` is an even integer.
* `QuantumGroup.isPrimitiveRoot_exp_pi_mul_I_div`: `exp (π i / N)` is a primitive root of unity
  of order `2 N`.
* `CartanDatum.typeA1_index`, `typeA2_index`, `typeB2_index`, `typeG2_index`: the determinants
  `2`, `3`, `2`, `1` of the Cartan matrices of the types `A₁`, `A₂`, `B₂`, `G₂`.
* `CartanDatum.typeA_lacingNumber`: the lacing number of the type `A_n`, `n ≥ 1`, is `1`.
-/

namespace QuantumGroup

/-- For real numbers `a` and `b`, the complex numbers `exp (π i a)` and `exp (π i b)` are equal
exactly when `a - b` is an even integer. -/
theorem exp_pi_mul_I_mul_eq_iff (a b : ℝ) :
    Complex.exp (Real.pi * Complex.I * a) = Complex.exp (Real.pi * Complex.I * b) ↔
      ∃ n : ℤ, a = b + 2 * n := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  constructor
  · intro h
    have h' : (Real.pi : ℂ) * Complex.I * a = Real.pi * Complex.I * ((b + 2 * n : ℝ) : ℂ) := by
      rw [h]
      push_cast
      ring
    exact_mod_cast mul_left_cancel₀ hpi h'
  · intro h
    rw [h]
    push_cast
    ring

/-- For a positive natural number `N`, the complex number `exp (π i / N)` is a primitive root of
unity of order `2 N`. -/
theorem isPrimitiveRoot_exp_pi_mul_I_div {N : ℕ} (hN : N ≠ 0) :
    IsPrimitiveRoot (Complex.exp (Real.pi * Complex.I / N)) (2 * N) := by
  have h := Complex.isPrimitiveRoot_exp (2 * N) (Nat.mul_ne_zero two_ne_zero hN)
  have e : 2 * (Real.pi : ℂ) * Complex.I / ((2 * N : ℕ) : ℂ) = Real.pi * Complex.I / N := by
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
    push_cast
    field_simp
  rwa [e] at h

namespace CartanDatum

/-- The determinant of the Cartan matrix of type `A₁` is `2`. -/
theorem typeA1_index : (typeA 1).index = 2 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  simp [index, hc]

/-- The determinant of the Cartan matrix of type `A₂` is `3`. -/
theorem typeA2_index : (typeA 2).index = 3 := by
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  simp [index, hc, Matrix.det_fin_two]

/-- The determinant of the Cartan matrix of type `B₂` is `2`. -/
theorem typeB2_index : typeB2.index = 2 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  simp [index, hc, Matrix.det_fin_two]

/-- The determinant of the Cartan matrix of type `G₂` is `1`. -/
theorem typeG2_index : typeG2.index = 1 :=
  CartanMatrix.G₂_det

/-- The lacing number of type `A_n`, for `n ≥ 1`, is `1`. -/
theorem typeA_lacingNumber {n : ℕ} (hn : 1 ≤ n) : (typeA n).lacingNumber = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (isIndecomposable_of_cartan_eq_A rfl).lacingNumber_of_isSymm
    (CartanMatrix.A_isSymm (m + 1))

end CartanDatum

end QuantumGroup
