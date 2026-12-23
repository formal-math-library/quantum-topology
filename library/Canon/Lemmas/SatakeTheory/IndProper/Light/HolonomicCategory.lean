import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison

/-!
# Holonomic complexes as a triangulated category

Bounded complexes with holonomic cohomology on a smooth variety form a triangulated category. No
duality is needed for this, so it is stated apart from the functors conjugated by duality.

## Main results

* `SatakeTheory.Hol`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

instance isTriangulated_holonomicComplexes : (holonomicComplexes X).IsTriangulated :=
  inferInstanceAs (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).IsTriangulated

instance isClosedUnderIsomorphisms_holonomicComplexes :
    (holonomicComplexes X).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).IsClosedUnderIsomorphisms

/-- The category of bounded complexes with holonomic cohomology on a smooth variety. -/
abbrev Hol {k : Type u} [Field k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (X : SmoothVariety k) :=
  (holonomicComplexes X.obj).FullSubcategory

end SatakeTheory

end
