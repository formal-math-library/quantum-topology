import Canon.Lemmas.MainEquivalence.Contraction.PolynomialCoordinates
import Canon.Lemmas.MainEquivalence.Scaling.SmoothScaling

/-!
# Scalings of polynomials

An algebra map from polynomials `B` over `S` to `B[T, T⁻¹]` may multiply each variable by a positive
power of the parameter `T`. Then the Euler operator of these weights is the derivation along `T`.

## Main results

* `DerivedGeometry.CoordinateSystem.conj_scaling`
-/

noncomputable section

open LaurentPolynomial

namespace DerivedGeometry.CoordinateSystem

variable {k S B B' : Type*} [Field k] [CommRing S] [CommRing B] [CommRing B'] [Algebra k S]
  [Algebra k B] [Algebra k B'] [Algebra S B] [IsScalarTower k S B] {m n : ℕ}
  (c : CoordinateSystem k S (Fin m)) (e : MvPolynomial (Fin n) S ≃ₐ[S] B)
  (E : B[T;T⁻¹] ≃ₐ[k] B') {φ : B →ₐ[k] B'} {w : Fin n → ℕ}
  (hC : ∀ s : S, φ (algebraMap S B s) = E (C (algebraMap S B s)))
  (hX : ∀ j, φ (e (MvPolynomial.X j)) = E (.single (w j) (e (MvPolynomial.X j))))

include hC hX

/-- A scaling of the variables on the coordinates of the polynomials. -/
theorem scaling_coord (i : Fin (m + n)) : φ ((c.polynomial e).coord i) =
    E (.single (Fin.addCases (fun _ => 0) (fun j => (w j : ℤ)) i) ((c.polynomial e).coord i)) := by
  induction i using Fin.addCases with
  | left i =>
    rw [c.polynomial_coord_castAdd, Fin.addCases_left, hC]
    rfl
  | right j => rw [c.polynomial_coord_natAdd, Fin.addCases_right, hX]

omit [Algebra k S] [IsScalarTower k S B] in
/-- The value of a scaling at one is the identity. -/
theorem eval₂_scaling (r : B) : eval₂ (.id _) 1 (E.symm (φ r)) = r := by
  obtain ⟨p, rfl⟩ := e.surjective r
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : e (MvPolynomial.C a) = algebraMap S B a := e.commutes a
    rw [this, hC, AlgEquiv.symm_apply_apply, eval₂_C, RingHom.id_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, hX, AlgEquiv.symm_apply_apply,
      single_eq_C_mul_T, map_mul, eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one,
      RingHom.id_apply]

/-- **The Euler operator of a scaling** is the derivation along the parameter. -/
theorem conj_scaling [CharZero k] (hw : ∀ j, 0 < w j) (r : B) :
    (extendDerivation (0 : Derivation k B B) 1).conj E (φ r) =
      φ (((c.positiveCoordinates e w hw).euler : Module.End k B) r) := by
  let z := c.polynomial e
  refine (z.deriv_algHom (fun i j => z.deriv_coord i j) _ φ r).trans ?_
  have hδ (i : Fin (m + n)) : (extendDerivation (0 : Derivation k B B) 1).conj E (φ (z.coord i)) =
      (Fin.addCases (fun _ => 0) (fun j => (w j : ℤ)) i : ℤ) • φ (z.coord i) := by
    rw [c.scaling_coord e E hC hX, Derivation.conj_apply, extendDerivation_single, ← map_zsmul,
      one_mul, AddMonoidAlgebra.smul_single]
    simp
  let ev : differentialOperators k B →+ B :=
    AddMonoidHom.mk' (fun Q => (Q : Module.End k B) r) fun _ _ => rfl
  have hE : ev (c.positiveCoordinates e w hw).euler =
      ∑ j, w j • (e (MvPolynomial.X j) * z.deriv (Fin.natAdd m j) r) := by
    rw [DifferentialFrame.PositiveCoordinates.euler, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul ev _ _
  refine Eq.trans ?_ (congrArg φ hE).symm
  rw [Fin.sum_univ_add, Finset.sum_eq_zero, zero_add, map_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hδ, Fin.addCases_right, c.polynomial_coord_natAdd, map_nsmul, map_mul, natCast_zsmul,
      mul_smul_comm, mul_comm]
  · intro i _
    rw [hδ, Fin.addCases_left, zero_smul, mul_zero]

end DerivedGeometry.CoordinateSystem

end
