import Canon.ClassicalLanglands.DModule.Transpose
import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameEquiv
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates
import Canon.Lemmas.SatakeTheory.DModuleFoundations.VectorFields

/-!
# Values of the transpose

On affine space a top form is a function times `dx₁ ⋯ dxₙ`, and the transpose of a vector field `θ`
takes `f dx` to `-(θ f + div(θ) f) dx`. No homomorphism of algebras has the values of the transpose
on functions and vector fields: it is an anti-homomorphism.

## Main results

* `ClassicalLanglands.exists_transpose_affineSpace`: the values on affine space.
* `ClassicalLanglands.not_exists_algHom_transpose`: it is no homomorphism.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- Where a homomorphism has the values of the transpose, derivatives of functions kill forms. -/
theorem smul_eq_zero_of_algHom {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
    (F : differentialOperatorsOn X U →ₐ[k] formOperatorsOn X U)
    (hmul : ∀ a, F (mulOn X U a) = formMulOn X U a)
    (hlie : ∀ θ : vectorFields X U, F θ.1 = -formLieOn X θ) (θ : vectorFields X U)
    (a : Γ(X.left, U)) (η : TopForm X U) : vectorFieldApply θ a • η = 0 := by
  have h : -formLieOn X θ * formMulOn X U a =
      formMulOn X U (vectorFieldApply θ a) + formMulOn X U a * -formLieOn X θ := by
    rw [← hlie, ← hmul, ← hmul, ← map_mul, vectorField_mul_mulOn, map_add, map_mul]
  have h' : -TopForm.lieDerivative θ (a • η) =
      vectorFieldApply θ a • η + a • -TopForm.lieDerivative θ η := by
    have e : -TopForm.lieDerivative θ (restrictSections X le_rfl a • η) =
        restrictSections X le_rfl (vectorFieldApply θ a) • η +
          restrictSections X le_rfl a • -TopForm.lieDerivative θ η :=
      congrArg (fun ψ : formOperatorsOn X U => ψ.1 ⟨U, le_rfl⟩ η) h
    rwa [restrictSections_self, restrictSections_self] at e
  rw [TopForm.lieDerivative_smul, smul_neg, neg_add, add_comm, add_left_inj,
    neg_eq_iff_add_eq_zero, ← two_smul k] at h'
  exact (smul_eq_zero.1 h').resolve_left two_ne_zero

/-- In a chart the transpose of a vector field `θ` takes `f dx` to `-(θ f + div(θ) f) dx`. -/
theorem formCoord_transpose_vectorField {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {W : X.left.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : CoordinateSystem k Γ(X.left, W) (Fin n))
    (hn : W ≤ dimensionLocus X n) (θ : vectorFields X W) (η : TopForm X W) :
    formCoord hW c hn le_rfl (transposeApply X θ.1 W le_rfl η) =
      -(vectorFieldApply θ (formCoord hW c hn le_rfl η) +
        (∑ i, c.deriv i (vectorFieldApply θ (c.coord i))) * formCoord hW c hn le_rfl η) := by
  have hL : transposeApply X θ.1 W le_rfl η = -TopForm.lieDerivative θ η :=
    congrArg (fun ψ => (MulOpposite.unop ψ).1 ⟨W, le_rfl⟩ η) (transpose_vectorField θ)
  have hd (i : Fin n) (a : Γ(X.left, W)) :
      vectorFieldApply (coordinateField hW c le_rfl i) a = c.deriv i a := by
    have h := vectorFieldApply_coordinateField hW c le_rfl i a
    rwa [restrictSections_self, restrictSections_self] at h
  have hc (i : Fin n) : coordinateOn c le_rfl i = c.coord i := restrictSections_self X W _
  have h := formCoord_lieDerivative hW c hn le_rfl θ η
  simp only [hd, hc] at h
  rw [hL, ← h]
  exact map_neg (formCoordEquiv hW c hn le_rfl) _

variable (k)

/-- On affine space top forms are the multiples of `dx₁ ⋯ dxₙ`, and the transpose of a vector field
`θ` takes `f dx` to `-(θ f + div(θ) f) dx`. -/
theorem exists_transpose_affineSpace (n : ℕ) :
    ∃ (_ : Smooth (affineSpaceOver k n).hom) (e : TopForm (affineSpaceOver k n) ⊤ ≃ₗ[
        Γ((affineSpaceOver k n).left, ⊤)] Γ((affineSpaceOver k n).left, ⊤)),
      ∀ (θ : vectorFields (affineSpaceOver k n) ⊤) (η : TopForm (affineSpaceOver k n) ⊤),
        e (transposeApply (affineSpaceOver k n) θ.1 ⊤ le_rfl η) =
          -(vectorFieldApply θ (e η) + (∑ i, (affineSpaceCoordinates k n).deriv i
            (vectorFieldApply θ ((affineSpaceCoordinates k n).coord i))) * e η) := by
  have : Smooth (affineSpaceOver k n).hom := SmoothOfRelativeDimension.smooth n _
  have hn : (⊤ : (affineSpaceOver k n).left.Opens) ≤ dimensionLocus (affineSpaceOver k n) n :=
    (LanglandsStatement.dimensionLocus_eq_top _ n).ge
  exact ⟨this, formCoordEquiv (isAffineOpen_top (Spec _)) (affineSpaceCoordinates k n) hn le_rfl,
    formCoord_transpose_vectorField _ _ hn⟩

/-- The transpose is no homomorphism: on affine space of positive dimension no homomorphism of
algebras has its values on functions and vector fields. -/
theorem not_exists_algHom_transpose (n : ℕ) [NeZero n] :
    ¬ ∃ F : differentialOperatorsOn (affineSpaceOver k n) ⊤ →ₐ[k]
        formOperatorsOn (affineSpaceOver k n) ⊤,
      (∀ a, F (mulOn _ ⊤ a) = formMulOn _ ⊤ a) ∧ ∀ θ, F (θ : vectorFields _ ⊤).1 =
        -formLieOn _ θ := by
  rintro ⟨F, hmul, hlie⟩
  obtain ⟨_, e, -⟩ := exists_transpose_affineSpace k n
  let c := affineSpaceCoordinates k n
  have hU : IsAffineOpen (⊤ : (affineSpaceOver k n).left.Opens) := isAffineOpen_top (Spec _)
  let θ := (vectorFieldsEquivDerivation hU).symm (c.deriv 0)
  have h := congrArg e (smul_eq_zero_of_algHom F hmul hlie θ (c.coord 0) (e.symm 1))
  have hθ : vectorFieldApply θ (c.coord 0) = 1 := by
    rw [← vectorFieldsEquivDerivation_apply hU, LinearEquiv.apply_symm_apply, c.deriv_coord,
      if_pos rfl]
  have : Nontrivial Γ((affineSpaceOver k n).left, ⊤) :=
    (functionsOnSpec k (MvPolynomial (Fin n) k)).injective.nontrivial
  rw [hθ, one_smul, e.apply_symm_apply, map_zero] at h
  exact one_ne_zero h

end ClassicalLanglands
