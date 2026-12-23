import Canon.Lemmas.ClassicalLanglands.Connection.AbelianCommutative
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Spencer

/-!
# Induced D-modules generate on an abelian variety

The invariant vector fields of an abelian variety over an algebraically closed field of
characteristic zero form a commuting global frame, so complexes of induced D-modules generate
the derived category of quasi-coherent D-modules as a triangulated category.

## Main results

* `ClassicalLanglands.triangulatedGenerates_induced_abelianVariety`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] [Smooth A.hom]

/-- On an abelian variety complexes of induced D-modules generate the derived category of
quasi-coherent D-modules as a triangulated category. -/
theorem triangulatedGenerates_induced_abelianVariety [HasDerivedCategory.{w} (DModule A)] :
    ObjectProperty.TriangulatedGenerates
      (((induceQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).essImage) := by
  have := IsAbelianVariety.isCommMonObj A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  exact triangulatedGenerates_induced F.field F.bracket_eq_zero F.bijective

end SatakeTheory.RankOne.ClassicalLanglands

end
