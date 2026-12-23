/-
Maps of free modules that absorb the monodromy, in two presentations.
-/
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Braided
import Canon.Published5.AbsorbsMonodromy

/-!
# Maps of free modules that absorb the monodromy

Let `A` be an algebra of a braided monoidal category.  The maps between two free modules in the
category `Canon.FreeModule (centralOf A)` are the maps of right `A`-modules between them, and one
absorbs the monodromy in the sense of `Canon.FreeModule.AbsorbsMonodromy` exactly when it does in
the sense of `Published5.FreeModule.AbsorbsMonodromy`.

## Main definitions and results

* `Links5.freeHomEquiv X Y`: the two presentations of the maps between two free modules.
* `Links5.absorbsMonodromy_freeHomEquiv_iff`: the two notions agree.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Links5

open Canon Canon.CentralAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- The maps between two free modules are the maps of right modules between them. -/
def freeHomEquiv (X Y : FreeModule (centralOf A)) :
    (X ⟶ Y) ≃ (TensorCat.RightMod.free A X.of ⟶ TensorCat.RightMod.free A Y.of) where
  toFun f := ⟨f.map, (Category.assoc _ _ _).trans f.comm.symm⟩
  invFun f := ⟨f.1, f.2.symm.trans (Category.assoc _ _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The two notions of a map that absorbs the monodromy agree** on the maps between two free
modules. -/
theorem absorbsMonodromy_freeHomEquiv_iff {X Y : FreeModule (centralOf A)} (f : X ⟶ Y) :
    Published5.FreeModule.AbsorbsMonodromy (freeHomEquiv X Y f) ↔
      FreeModule.AbsorbsMonodromy f :=
  Iff.of_eq (congrArg (· = f.map) (Category.assoc _ _ _).symm)

end Links5
