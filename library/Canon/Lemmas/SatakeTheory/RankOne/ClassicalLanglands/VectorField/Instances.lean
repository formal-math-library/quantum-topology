import Canon.ClassicalLanglands.VectorFieldAlgebra

/-!
# The module of vector fields over their Lie ring

Vector fields on an open form a module over the functions. The instance here states it over the
additive group of their Lie ring, so that terms which mention both agree as written.

## Main results

* `vectorFieldsLieModule`: the module of vector fields over the additive group of their Lie ring.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry ClassicalLanglands

namespace SatakeTheory.RankOne

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens)

attribute [local instance] sectionsAlgebra

/-- The module of vector fields over the additive group of their Lie ring. -/
instance vectorFieldsLieModule : Module Γ(X.left, U) (vectorFields X U) :=
  vectorFieldsModule U

/-- The families of endomorphisms of the sections, as a non-associative semiring. -/
@[reducible] def nonAssocSemiringSectionwiseEnd : NonAssocSemiring (SectionwiseEnd X U) :=
  Semiring.toNonAssocSemiring

/-- The families of endomorphisms of the sections, as a non-associative ring. -/
@[reducible] def nonAssocRingSectionwiseEnd : NonAssocRing (SectionwiseEnd X U) :=
  Ring.toNonAssocRing

end SatakeTheory.RankOne
