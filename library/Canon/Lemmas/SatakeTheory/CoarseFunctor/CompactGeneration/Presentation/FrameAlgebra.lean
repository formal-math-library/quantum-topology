import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Invertible matrices and units

The pairs of an invertible matrix and a unit over the algebras over a ring `S` are represented by
an algebra over `S`: the polynomials in the entries of a matrix with the determinant inverted, over
the Laurent polynomials over `S`.

## Main definitions

* `SatakeTheory.CoarseFunctor.Presentation.FrameAlgebra`: the algebra, with the universal matrix
  `SatakeTheory.CoarseFunctor.Presentation.FrameAlgebra.matrix` and the universal unit
  `SatakeTheory.CoarseFunctor.Presentation.FrameAlgebra.unit`.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.FrameAlgebra.existsUnique_algHom`: the maps out of it.
-/

noncomputable section

universe u

open scoped LaurentPolynomial

namespace SatakeTheory.CoarseFunctor.Presentation

variable (S : Type u) [CommRing S] (a : ℕ)

/-- The determinant of the matrix of variables. -/
def variableDet : MvPolynomial (Fin a × Fin a) S[T;T⁻¹] :=
  (Matrix.mvPolynomialX (Fin a) (Fin a) S[T;T⁻¹]).det

/-- The functions on the invertible matrices of size `a` and the units over `S`. -/
def FrameAlgebra : Type u := Localization.Away (variableDet S a)

namespace FrameAlgebra

instance : CommRing (FrameAlgebra S a) := inferInstanceAs (CommRing (Localization.Away _))

variable {S a} in
instance {K : Type*} [CommSemiring K] [Algebra K (MvPolynomial (Fin a × Fin a) S[T;T⁻¹])] :
    Algebra K (FrameAlgebra S a) :=
  inferInstanceAs (Algebra K (Localization.Away (variableDet S a)))

instance : IsLocalization.Away (variableDet S a) (FrameAlgebra S a) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (variableDet S a)))

variable {S a} in
instance {K K' : Type*} [CommSemiring K] [CommSemiring K'] [Algebra K K']
    [Algebra K (MvPolynomial (Fin a × Fin a) S[T;T⁻¹])]
    [Algebra K' (MvPolynomial (Fin a × Fin a) S[T;T⁻¹])]
    [IsScalarTower K K' (MvPolynomial (Fin a × Fin a) S[T;T⁻¹])] :
    IsScalarTower K K' (FrameAlgebra S a) :=
  inferInstanceAs (IsScalarTower K K' (Localization.Away (variableDet S a)))

/-- The universal unit. -/
def unit : (FrameAlgebra S a)ˣ :=
  Units.map (algebraMap S[T;T⁻¹] (FrameAlgebra S a)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit

/-- The universal invertible matrix. -/
def matrix : (Matrix (Fin a) (Fin a) (FrameAlgebra S a))ˣ :=
  Matrix.nonsingInvUnit ((algebraMap (MvPolynomial (Fin a × Fin a) S[T;T⁻¹])
      (FrameAlgebra S a)).mapMatrix (Matrix.mvPolynomialX (Fin a) (Fin a) S[T;T⁻¹])) <| by
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit (variableDet S a)

variable {S a} {k : Type*} [CommRing k] [Algebra k S] {B : Type*} [CommRing B] [Algebra k B]

/-- Maps out of the algebra are determined on the base, the matrix and the unit. -/
theorem algHom_ext {φ φ' : FrameAlgebra S a →ₐ[k] B}
    (h : φ.comp (IsScalarTower.toAlgHom k S _) = φ'.comp (IsScalarTower.toAlgHom k S _))
    (hU : (matrix S a : Matrix (Fin a) (Fin a) (FrameAlgebra S a)).map φ =
      (matrix S a : Matrix (Fin a) (Fin a) (FrameAlgebra S a)).map φ')
    (ht : φ (unit S a) = φ' (unit S a)) : φ = φ' := by
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
    (Submonoid.powers (variableDet S a))
    (MvPolynomial.ringHom_ext' (IsLocalization.ringHom_ext
      (Submonoid.powers (Polynomial.X : Polynomial S))
      (Polynomial.ringHom_ext (fun r ↦ ?_) ?_)) fun p ↦ congrFun (congrFun hU p.1) p.2))
  · simpa [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin a × Fin a) S[T;T⁻¹])
      (FrameAlgebra S a), MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_apply] using
        AlgHom.congr_fun h r
  · simpa [unit, IsScalarTower.algebraMap_apply S[T;T⁻¹] (MvPolynomial (Fin a × Fin a) S[T;T⁻¹])
      (FrameAlgebra S a), MvPolynomial.algebraMap_eq] using ht

/-- **The maps out of the algebra** are the invertible matrices and the units. -/
theorem existsUnique_algHom (χ : S →ₐ[k] B) (U : (Matrix (Fin a) (Fin a) B)ˣ) (t : Bˣ) :
    ∃! φ : FrameAlgebra S a →ₐ[k] B, φ.comp (IsScalarTower.toAlgHom k S _) = χ ∧
      (matrix S a : Matrix (Fin a) (Fin a) (FrameAlgebra S a)).map φ = U ∧ φ (unit S a) = t := by
  let e₁ : S[T;T⁻¹] →+* B := LaurentPolynomial.eval₂ χ.toRingHom t
  let e₂ : MvPolynomial (Fin a × Fin a) S[T;T⁻¹] →+* B :=
    MvPolynomial.eval₂Hom e₁ fun p ↦ (U : Matrix (Fin a) (Fin a) B) p.1 p.2
  have hdet : e₂ (variableDet S a) = (U : Matrix (Fin a) (Fin a) B).det := by
    rw [variableDet, RingHom.map_det]
    exact congrArg Matrix.det (Matrix.mvPolynomialX_map_eval₂ e₁ _)
  have hu : IsUnit (e₂ (variableDet S a)) := hdet ▸ (Matrix.isUnit_iff_isUnit_det _).1 U.isUnit
  let φ : FrameAlgebra S a →+* B := IsLocalization.Away.lift (variableDet S a) hu
  have hφ : ∀ x, φ (algebraMap _ _ x) = e₂ x := fun x ↦ IsLocalization.Away.lift_eq _ hu x
  have hS : ∀ r, φ (algebraMap S _ r) = χ r := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin a × Fin a) S[T;T⁻¹]), hφ]
    simp [e₁, e₂, MvPolynomial.algebraMap_apply]
  let ψ : FrameAlgebra S a →ₐ[k] B :=
    { φ with
      commutes' := fun r ↦ (congrArg φ (IsScalarTower.algebraMap_apply k S _ r)).trans
        ((hS _).trans (χ.commutes r)) }
  have h₁ : ψ.comp (IsScalarTower.toAlgHom k S _) = χ := AlgHom.ext hS
  have h₂ : (matrix S a : Matrix (Fin a) (Fin a) (FrameAlgebra S a)).map ψ = U :=
    Matrix.ext fun i j ↦ (hφ _).trans (MvPolynomial.eval₂_X _ _ (i, j))
  have h₃ : ψ (unit S a) = t := by
    change φ (algebraMap S[T;T⁻¹] _ (LaurentPolynomial.T 1)) = t
    rw [IsScalarTower.algebraMap_apply S[T;T⁻¹] (MvPolynomial (Fin a × Fin a) S[T;T⁻¹]), hφ]
    simp [e₁, e₂, MvPolynomial.algebraMap_eq]
  exact ⟨ψ, ⟨h₁, h₂, h₃⟩, fun ψ' h ↦
    algHom_ext (h.1.trans h₁.symm) (h.2.1.trans h₂.symm) (h.2.2.trans h₃.symm)⟩

end FrameAlgebra

end SatakeTheory.CoarseFunctor.Presentation

end
