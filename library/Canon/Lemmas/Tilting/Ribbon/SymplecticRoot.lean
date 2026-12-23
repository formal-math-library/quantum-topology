import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.QuantumInvariant.WeightForm
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The form on the weights of `sp(4)` and roots of a sixteenth root of unity

The invariant form of `sp(4)`, for which the short roots have square length `2`, is integral on
weights, although the determinant of the Cartan matrix is `2`.  So the powers `q^(x, y)` in the
braiding of a quantum group of this type need no root of `q`.  A field that contains `q` need not
contain a square root of it: the field of sixteenth roots of unity has none of a primitive one.

## Main results

* `Tilting.SymplecticRoot.index_dvd_scaledWeightForm`: the form is integral on weights.
* `Tilting.SymplecticRoot.zpow_index_ne`: a primitive sixteenth root of unity is not a power
  `s ^ det C` in the field that it generates over `ℚ`.
-/

namespace Tilting.SymplecticRoot

open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.CartanDatum.FiniteTypes

/-- The determinant of the Cartan matrix of `sp(4)` is `2`. -/
theorem index_typeC_two : (typeC 2).index = 2 := by
  simp [CartanDatum.index, typeC, Matrix.det_fin_two, CartanMatrix.C]

/-- The invariant form of `sp(4)` is integral on weights: its values are
`x₀ (y₀ + y₁) + x₁ (y₀ + 2 y₁)` in the coordinates of the fundamental weights. -/
theorem scaledWeightForm_typeC_two (x y : Fin 2 → ℤ) :
    (typeC 2).scaledWeightForm x y =
      (typeC 2).index * (x 0 * (y 0 + y 1) + x 1 * (y 0 + 2 * y 1)) := by
  rw [index_typeC_two]
  simp [scaledWeightForm, typeC, Matrix.adjugate_fin_two, Fin.sum_univ_two, CartanMatrix.C,
    dotProduct, Matrix.mulVec, Matrix.diagonal_mul]
  ring

/-- The invariant form of `sp(4)` is integral on weights. -/
theorem index_dvd_scaledWeightForm (x y : Fin 2 → ℤ) :
    (typeC 2).index ∣ (typeC 2).scaledWeightForm x y :=
  ⟨_, scaledWeightForm_typeC_two x y⟩

/-- In the field of sixteenth roots of unity a primitive sixteenth root of unity `q` is not of the
form `s ^ D`, where `D = 2` is the determinant of the Cartan matrix of `sp(4)`: such an `s` would
be a primitive root of unity of order `32`. -/
theorem zpow_index_ne {k : Type*} [Field k] [Algebra ℚ k] [IsCyclotomicExtension {16} ℚ k] {q : kˣ}
    (hq : IsPrimitiveRoot q 16) (s : kˣ) : s ^ (typeC 2).index ≠ q := by
  rintro rfl
  rw [index_typeC_two, zpow_ofNat] at hq
  have h32 : IsPrimitiveRoot (s : k) 32 := by
    refine IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2
      (orderOf_eq_prime_pow (p := 2) (n := 4) (fun h => ?_) ?_))
    · exact hq.pow_ne_one_of_pos_of_lt (l := 8) (by decide) (by decide) (by rwa [← pow_mul])
    · have h := hq.pow_eq_one
      rwa [← pow_mul] at h
  have := IsCyclotomicExtension.finiteDimensional {16} ℚ k
  have h := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) h32 h32
    (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [IsCyclotomicExtension.finrank (n := 16) k
    (Polynomial.cyclotomic.irreducible_rat (by decide))] at h
  revert h
  decide

end Tilting.SymplecticRoot
