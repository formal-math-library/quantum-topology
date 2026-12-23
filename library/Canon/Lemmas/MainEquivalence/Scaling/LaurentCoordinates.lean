import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.MainEquivalence.Scaling.SmoothScaling
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates

/-!
# Coordinates of Laurent polynomials

The variable extends coordinates of an algebra to coordinates of its Laurent polynomials.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_laurentCoordinates`.
-/

noncomputable section

universe u

open LaurentPolynomial SatakeTheory.CoarseFunctor.Spencer

namespace DerivedGeometry.CoordinateSystem

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}

/-- **Coordinates of Laurent polynomials**: those of the coefficients and the variable. -/
theorem exists_laurentCoordinates (c : CoordinateSystem k R (Fin n)) :
    ∃ c' : CoordinateSystem k R[T;T⁻¹] (Fin (n + 1)),
      (∀ j, c'.coord j.castSucc = algebraMap R R[T;T⁻¹] (c.coord j)) ∧
        c'.coord (Fin.last n) = T 1 := by
  have : IsScalarTower R (Polynomial R) R[T;T⁻¹] :=
    .of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
  have : Algebra.FormallySmooth R R[T;T⁻¹] := (smooth_laurentPolynomial R).formallySmooth
  let d : CoordinateSystem R R[T;T⁻¹] PUnit.{u + 1} :=
    (CoordinateSystem.ofMvPolynomial (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1})).localization
      (Submonoid.powers (Polynomial.X : Polynomial R)) R[T;T⁻¹]
  let e : Fin n ⊕ PUnit.{u + 1} ≃ Fin (n + 1) :=
    (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquivLast (n := n)).symm
  refine ⟨(compCoordinates c d).reindex e, fun j => ?_, ?_⟩
  · have h : e.symm j.castSucc = Sum.inl j := by simp [e]
    rw [reindex_coord, h]
    rfl
  · have h : e.symm (Fin.last n) = Sum.inr PUnit.unit := by simp [e]
    rw [reindex_coord, h]
    change algebraMap (Polynomial R) R[T;T⁻¹]
      (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1} (MvPolynomial.X _)) = _
    have h : MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1} (MvPolynomial.X default) = Polynomial.X :=
      MvPolynomial.eval₂_X _ _ _
    exact (congrArg (algebraMap (Polynomial R) R[T;T⁻¹]) h).trans Polynomial.toLaurent_X

end DerivedGeometry.CoordinateSystem

end
