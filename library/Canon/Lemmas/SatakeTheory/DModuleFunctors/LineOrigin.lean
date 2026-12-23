import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart

/-!
# The origin of the affine line

## Main definitions

* `SatakeTheory.DModuleFunctors.lineOrigin`: the closed immersion of the origin into the affine line.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands

namespace SatakeTheory.DModuleFunctors

variable {k : Type u} [Field k]

/-- The origin of the affine line. -/
def lineOrigin (k : Type u) [Field k] : Point.point k ⟶ affineLineOver k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => (0 : k))))
    ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a =>
      MvPolynomial.eval_C a))).trans (Spec.map_id _)))

instance : IsClosedImmersion (lineOrigin k).left :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩

instance smooth_point : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))

/-- The affine line is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_affineLineOver :
    SmoothOfRelativeDimension 1 (affineLineOver k).hom :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))).2
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      (projectiveLine.isStandardSmooth_algebraMap k))

instance smooth_line : Smooth (affineLineOver k).hom :=
  have := smoothOfRelativeDimension_affineLineOver (k := k)
  SmoothOfRelativeDimension.smooth 1 _

end SatakeTheory.DModuleFunctors
