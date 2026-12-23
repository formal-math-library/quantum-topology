import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.ExtendRange

/-!
# Sections of simple D-modules on affine opens

A submodule of the sections of a quasi-coherent D-module on an affine open `U` meeting every
affine open in a quasi-compact set extends to a quasi-coherent submodule on the whole scheme. So
the non-zero sections on `U` of a simple D-module form a simple module over the operators on `U`.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open AlgebraicGeometry CategoryTheory _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Restricting twice is restricting once. -/
theorem restrictModule_restrictModule {A B C : X.left.Opens} (h : B ≤ A) (h' : C ≤ B)
    (m : sectionsModule X M A) :
    restrictModule X M h' (restrictModule X M h m) = restrictModule X M (h'.trans h) m :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE h).op (homOfLE h').op m).symm

end SatakeTheory.RankOne.ClassicalLanglands
