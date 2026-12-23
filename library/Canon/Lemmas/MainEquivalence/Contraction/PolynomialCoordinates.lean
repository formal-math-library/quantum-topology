import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.MainEquivalence.Contraction.PositiveCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates

/-!
# Polynomials over an algebra with coordinates

Coordinates of an algebra `S` and the variables are coordinates of an algebra `B` of polynomials
over `S`. Positive weights of the variables make them coordinates of positive weights of the
operators on `B`.

## Main definitions and results

* `DerivedGeometry.CoordinateSystem.polynomial`: the coordinates.
* `DerivedGeometry.CoordinateSystem.positiveCoordinates`: the variables with their weights.
* `DerivedGeometry.CoordinateSystem.exists_eq_sum_mul_derivOperator`: the operators that vanish on
  `S`.
-/

noncomputable section

open MvPolynomial SatakeTheory.CoarseFunctor.Spencer

namespace DerivedGeometry.CoordinateSystem

section

variable {S B σ : Type*} [CommRing S] [CommRing B] [Algebra S B] (e : MvPolynomial σ S ≃ₐ[S] B)

theorem deriv_ofMvPolynomial (j : σ) (p : MvPolynomial σ S) :
    (ofMvPolynomial e).deriv j (e p) = e (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero]
    exact (congrArg _ (e.commutes a)).trans (Derivation.map_algebraMap _ a)
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have h := (ofMvPolynomial e).deriv_coord j i
    rw [ofMvPolynomial_coord] at h
    have h' : e (Pi.single (M := fun _ => MvPolynomial σ S) j 1 i) = if j = i then 1 else 0 := by
      rw [Pi.single_apply, apply_ite e, map_one, map_zero, if_congr eq_comm rfl rfl]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, h, pderiv_X, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h']

end

variable {k S B : Type*} [Field k] [CommRing S] [CommRing B] [Algebra k S]
  [Algebra k B] [Algebra S B] [IsScalarTower k S B] {m n : ℕ} (c : CoordinateSystem k S (Fin m))
  (e : MvPolynomial (Fin n) S ≃ₐ[S] B)

/-- The coordinates of an algebra of polynomials over one with coordinates. -/
def polynomial : CoordinateSystem k B (Fin (m + n)) :=
  have : Algebra.FormallySmooth S B := .of_equiv e
  (compCoordinates c (ofMvPolynomial e)).reindex finSumFinEquiv

theorem polynomial_coord_natAdd (j : Fin n) :
    (c.polynomial e).coord (Fin.natAdd m j) = e (X j) := by
  have : Algebra.FormallySmooth S B := .of_equiv e
  change Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd m j)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem polynomial_coord_castAdd (i : Fin m) :
    (c.polynomial e).coord (Fin.castAdd n i) = algebraMap S B (c.coord i) := by
  have : Algebra.FormallySmooth S B := .of_equiv e
  change Sum.elim _ _ (finSumFinEquiv.symm (Fin.castAdd n i)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem deriv_polynomial_natAdd (j : Fin n) (p : MvPolynomial (Fin n) S) :
    (c.polynomial e).deriv (Fin.natAdd m j) (e p) = e (pderiv j p) := by
  have : Algebra.FormallySmooth S B := .of_equiv e
  rw [polynomial, deriv_reindex, finSumFinEquiv_symm_apply_natAdd, deriv_compCoordinates_inr,
    deriv_ofMvPolynomial]

/-- **Variables of positive weights** are coordinates of positive weights. -/
def positiveCoordinates [CharZero k] (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) :
    (c.polynomial e).differentialFrame.PositiveCoordinates n where
  direction := Fin.natAddEmb m
  coord j := e (X j)
  weight := w
  weight_pos := hw
  der_coord i j := by
    rw [← c.polynomial_coord_natAdd e]
    exact (c.polynomial e).deriv_coord i _
  mem_closure f := by
    obtain ⟨p, rfl⟩ := e.surjective f
    induction p using MvPolynomial.induction_on' with
    | monomial α s =>
      refine AddSubgroup.subset_closure ⟨∑ j, w j * α j, ?_⟩
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change w j • (e (X j) * (c.polynomial e).deriv (Fin.natAdd m j) (e (monomial α s))) = _
      rw [c.deriv_polynomial_natAdd, ← map_mul, X_mul_pderiv_monomial, map_nsmul, mul_smul]
    | add p q hp hq => rw [map_add]; exact add_mem hp hq

theorem deriv_polynomial_algebraMap (j : Fin n) (s : S) :
    (c.polynomial e).deriv (Fin.natAdd m j) (algebraMap S B s) = 0 := by
  rw [← e.commutes s, c.deriv_polynomial_natAdd, algebraMap_eq, pderiv_C, map_zero]

variable [CharZero k]

/-- Operators that vanish on `S` are in the left ideal of the derivations along the variables. -/
theorem exists_eq_sum_mul_derivOperator {P : differentialOperators k B}
    (hP : ∀ s : S, P.1 (algebraMap S B s) = 0) : ∃ Q : Fin n → differentialOperators k B,
      P = ∑ j, Q j * (c.polynomial e).derivOperator (Fin.natAdd m j) := by
  have : Algebra.FormallySmooth S B := .of_equiv e
  let d := compCoordinates c (ofMvPolynomial e)
  obtain ⟨q, hq⟩ := d.mem_differentialOperators_iff.1 P.2
  obtain ⟨Q, rfl⟩ := exists_sum_mul_X_inr ((c.operator_comp_eq_zero_iff B d (fun _ => rfl) q).1
    (LinearMap.ext fun s => (congrArg (fun f => f (algebraMap S B s)) hq).trans (hP s)))
  refine ⟨fun l => ⟨d.operator (Q l), d.mem_differentialOperators_iff.2 ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
  rw [← hq, map_sum, AddSubmonoidClass.coe_finsetSum]
  simp only [CoordinateSystem.operator_mul_X]
  refine Finset.sum_congr rfl fun l _ => congrArg (d.operator (Q l) * ·) (LinearMap.ext fun b => ?_)
  change d.deriv (.inr l) b = (c.polynomial e).deriv (Fin.natAdd m l) b
  rw [polynomial, deriv_reindex, finSumFinEquiv_symm_apply_natAdd]

end DerivedGeometry.CoordinateSystem

end
