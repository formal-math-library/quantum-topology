import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf

/-!
# The coordinates of affine space

Affine space is smooth, and its variables are coordinates on it whose derivations are the partial
derivatives.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DerivedGeometry

open DifferentialOperatorSheafTests

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k] (n : ℕ)

/-- Affine space over a field. -/
abbrev affineSpaceOver : Over (Spec (CommRingCat.of k)) :=
  specOver k (MvPolynomial (Fin n) k)

instance smoothOfRelativeDimension_affineSpaceOver :
    SmoothOfRelativeDimension n (affineSpaceOver k n).hom := by
  have h : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom]
    have := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin n)
    rw [Nat.card_fin] at this
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 this)
  exact h

/-- The coordinates of affine space, among its functions. -/
def affineSpaceCoordinates : CoordinateSystem k Γ((affineSpaceOver k n).left, ⊤) (Fin n) :=
  .ofMvPolynomial (functionsOnSpec k _)

theorem affineSpaceCoordinates_coord (i : Fin n) :
    (affineSpaceCoordinates k n).coord i = functionsOnSpec k _ (MvPolynomial.X i) :=
  rfl

theorem affineSpaceCoordinates_deriv (i : Fin n) (p : MvPolynomial (Fin n) k) :
    (affineSpaceCoordinates k n).deriv i (functionsOnSpec k _ p) =
      functionsOnSpec k _ (MvPolynomial.pderiv i p) := by
  let σ := functionsOnSpec k (MvPolynomial (Fin n) k)
  let D : Derivation k Γ((affineSpaceOver k n).left, ⊤) Γ((affineSpaceOver k n).left, ⊤) :=
    Derivation.mk' (σ.toLinearMap ∘ₗ (MvPolynomial.pderiv i).toLinearMap ∘ₗ σ.symm.toLinearMap)
      fun a b => by simp
  have h : (affineSpaceCoordinates k n).deriv i = D :=
    (affineSpaceCoordinates k n).derivation_ext fun j => by
      rw [CoordinateSystem.deriv_coord]
      change _ = σ (MvPolynomial.pderiv i (σ.symm (σ (MvPolynomial.X j))))
      rw [σ.symm_apply_apply, MvPolynomial.pderiv_X]
      split_ifs with h <;> simp [h, eq_comm]
  rw [h]
  change σ (MvPolynomial.pderiv i (σ.symm (σ p))) = _
  rw [σ.symm_apply_apply]

end DerivedGeometry
