import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Affine schemes of finite type over a field

The structure map of the spectrum of an algebra over a field is affine and flat, and it is of
finite presentation if the algebra is of finite type.

## Main results

* `StatementNotions.isAffineHom_asOver`, `StatementNotions.flat_asOver`,
  `StatementNotions.locallyOfFinitePresentation_asOver`
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace StatementNotions

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- The spectrum of an algebra is affine over the base. -/
theorem isAffineHom_asOver :
    IsAffineHom ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))).hom :=
  inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k A))))

/-- The spectrum of an algebra over a field is flat. -/
theorem flat_asOver : Flat ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- The spectrum of an algebra of finite type over a field is of finite presentation. -/
theorem locallyOfFinitePresentation_asOver [Algebra.FiniteType k A] :
    LocallyOfFinitePresentation
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp ‹_›))

end StatementNotions
