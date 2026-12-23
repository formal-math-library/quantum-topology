import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpacePoints
import Mathlib.LinearAlgebra.Lagrange

/-!
# Points of the affine line

Finitely many points of the affine line with coordinates in a field form a closed subscheme, smooth
of dimension zero.

## Main results

* `SatakeTheory.pointsInLine`: the points with given distinct coordinates.
* `SatakeTheory.isClosedImmersion_pointsInLine`: they are closed.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  DifferentialOperatorSheafTests

namespace SatakeTheory

variable {k : Type u} [Field k] {n : ℕ}

/-- Finitely many points are smooth of relative dimension zero. -/
instance smoothOfRelativeDimension_points :
    SmoothOfRelativeDimension 0 (specOver k (Fin n → k)).hom := by
  change SmoothOfRelativeDimension 0 (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 0), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
  have : Algebra.Etale k (Fin n → k) := inferInstance
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 this

instance smooth_points : Smooth (specOver k (Fin n → k)).hom :=
  SmoothOfRelativeDimension.smooth 0 _

/-- The points of the affine line with given distinct coordinates. -/
def pointsInLine (a : Fin n ↪ k) : specOver k (Fin n → k) ⟶ affineLineOver k :=
  specMapOver (MvPolynomial.aeval fun _ => a)

/-- Finitely many points are closed. -/
instance isClosedImmersion_pointsInLine (a : Fin n ↪ k) : IsClosedImmersion (pointsInLine a).left :=
  IsClosedImmersion.spec_of_surjective _ fun b => by
    refine ⟨Polynomial.aeval (MvPolynomial.X 0) (Lagrange.interpolate Finset.univ a b), ?_⟩
    change MvPolynomial.aeval (fun _ => (a : Fin n → k)) _ = b
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    refine funext fun i => ?_
    rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval,
      Lagrange.eval_interpolate_at_node b a.injective.injOn (Finset.mem_univ i)]

end SatakeTheory

end
