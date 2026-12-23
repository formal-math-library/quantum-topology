import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Graded
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# Restriction of quasi-coherent D-modules is localisation along frames

For a quasi-coherent `D_X`-module, an affine open with coordinates and a function on it, the
restriction of sections to the basic open subset is a localisation along the frames, so
characteristic varieties of sections restrict.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The sections of a sheaf of `D_X`-modules on an open. -/
@[reducible]
def sectionsModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) :
    Type u :=
  M.val.obj (op U)

/-- Sections over `U` form a module over `D_X(U)`. -/
instance instModuleSectionsModule (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (U : X.left.Opens) : Module (differentialOperatorsOn X U) (sectionsModule X M U) :=
  inferInstanceAs (Module ((differentialOperatorSheaf X).obj.obj (op U)) (M.val.obj (op U)))

/-- Restriction of sections. -/
def restrictModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U V : X.left.Opens}
    (h : V ≤ U) : sectionsModule X M U →+ sectionsModule X M V where
  toFun s := M.val.map (homOfLE h).op s
  map_zero' := map_zero (M.val.map (homOfLE h).op).hom
  map_add' := map_add (M.val.map (homOfLE h).op).hom

theorem restrictModule_smul (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U V : X.left.Opens} (h : V ≤ U) (P : differentialOperatorsOn X U)
    (s : sectionsModule X M U) :
    restrictModule X M h (P • s) = restrictOperators X h P • restrictModule X M h s :=
  (M.val.map (homOfLE h).op).hom.map_smul P s

end SatakeTheory.RankOne.DerivedGeometry
