import Canon.DerivedGeometry.DModules
import Canon.Lemmas.SatakeTheory.RankOne.ScalarExtension
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Induction of D-modules

The sheaf `D_X` is a bimodule, with operators acting from the left and functions from the right.
Tensoring with it, `M ↦ D_X ⊗_O M`, is left adjoint to forgetting the action of the operators: a
map out of it is determined by its values on the classes of `1 ⊗ m`.

## Main results

* `ClassicalLanglands.induceAction`: induction from `O_X`-modules.
* `ClassicalLanglands.induceActionAdjunction`: it is left adjoint to `forgetAction`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- `D_X` as a bimodule, functions acting from the right. -/
def operatorBimodule :
    RelativeBimodule (𝟙 X.left.toTopCat) (differentialOperatorSheaf X).obj
      X.left.ringCatSheaf.obj :=
  SatakeTheory.RankOne.scalarBimodule (structureToDifferentialOperatorSheaf X)

/-- Induction of `O_X`-modules to sheaves of left `D_X`-modules. -/
def induceAction : X.left.Modules ⥤ SheafOfModules.{u} (differentialOperatorSheaf X) :=
  SheafOfModules.forget _ ⋙ (operatorBimodule X).tensor ⋙
    PresheafOfModules.sheafification (𝟙 (differentialOperatorSheaf X).obj)

/-- Induction is left adjoint to forgetting the action. -/
def induceActionAdjunction : induceAction X ⊣ forgetAction X :=
  SatakeTheory.RankOne.scalarAdjunction (structureToDifferentialOperatorSheaf X)

end SatakeTheory.RankOne.ClassicalLanglands

end
