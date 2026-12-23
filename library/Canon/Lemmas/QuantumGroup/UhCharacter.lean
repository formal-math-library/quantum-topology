/-
The algebra homomorphisms from the h-adic quantum group to its ground ring.
-/
import Canon.Lemmas.QuantumGroup.UhSl2Rep

/-!
# The characters of `U_h(𝔤)`

A homomorphism of `k⟦X⟧`-algebras from `QuantumGroup.UhB k C t` to `k⟦X⟧` vanishes on the
generators `E_i`, `F_i` and `H_i`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The value at an element `c` of `k⟦X⟧` of the series `sinh(X T s) / sinh(X s)` vanishes only
for `c = 0`. -/
theorem eq_zero_of_cartanEval_cartanSeries_eq_zero (s c : k⟦X⟧)
    (h : cartanEval k c (cartanSeries k s) = 0) : c = 0 := by
  have hu1 : IsUnit ((sinhc (Polynomial k)).subst (cartanArg k s)) :=
    isUnit_iff_constantCoeff.2
      (by rw [constantCoeff_sinhc_subst (constantCoeff_cartanArg k s)]; exact isUnit_one)
  have hu2 : IsUnit (PowerSeries.map Polynomial.C (invOfUnit ((sinhc k).subst (X * s)) 1)) := by
    refine IsUnit.map _ (IsUnit.of_mul_eq_one ((sinhc k).subst (X * s)) ?_)
    rw [mul_comm]
    exact mul_invOfUnit _ 1 (constantCoeff_sinhc_subst (by simp))
  rw [cartanSeries, map_mul, map_mul, cartanEval, Hadic.seriesEval_C, polyHom_X] at h
  exact (((hu2.map (Hadic.seriesEval (X : k⟦X⟧) (polyHom k c))).mul_left_eq_zero).1 h |>
    ((hu1.map (Hadic.seriesEval (X : k⟦X⟧) (polyHom k c))).mul_left_eq_zero).1)

/-- An algebra map `φ : U_h(𝔤) → k⟦X⟧` has `φ(E_i) = 0`. -/
theorem algHom_E_eq_zero (φ : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (i : I) : φ (E k C t i) = 0 := by
  have h2 : IsUnit (2 : k⟦X⟧) := (map_ofNat (algebraMap ℚ k⟦X⟧) 2) ▸
    (isUnit_iff_ne_zero.2 two_ne_zero).map (algebraMap ℚ k⟦X⟧)
  have h := congrArg φ (H_mul_E_sub k C t i i)
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self, C.cartan_diag, map_zsmul] at h
  exact (h2.mul_right_eq_zero).1 (by rw [h]; simp)

/-- An algebra map `φ : U_h(𝔤) → k⟦X⟧` has `φ(F_i) = 0`. -/
theorem algHom_F_eq_zero (φ : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (i : I) : φ (F k C t i) = 0 := by
  have h2 : IsUnit (2 : k⟦X⟧) := (map_ofNat (algebraMap ℚ k⟦X⟧) 2) ▸
    (isUnit_iff_ne_zero.2 two_ne_zero).map (algebraMap ℚ k⟦X⟧)
  have h := congrArg φ (H_mul_F_sub k C t i i)
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self, C.cartan_diag, map_neg, map_zsmul,
    eq_comm, neg_eq_zero] at h
  exact (h2.mul_right_eq_zero).1 (by rw [← h]; simp)

/-- An algebra map `φ : U_h(𝔤) → k⟦X⟧` has `φ(H_i) = 0`. -/
theorem algHom_H_eq_zero (φ : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (i : I) : φ (H k C t i) = 0 := by
  have h := congrArg φ (E_mul_F_sub k C t i)
  rw [map_sub, map_mul, map_mul, algHom_E_eq_zero, zero_mul, mul_zero, sub_zero,
    cartan_eq_cartanEval, map_cartanEval] at h
  exact eq_zero_of_cartanEval_cartanSeries_eq_zero k _ _ h.symm

end UhB

end QuantumGroup
