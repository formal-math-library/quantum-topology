import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.GridCollage
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Reversed

/-!
# The pointed sets under the collage

The collage of partial grids and little discs lies over the nerve of the opposite of finite
pointed sets, by the occupied cells of the grids and the sets of discs.

## Main definitions

* `Canon.PartialGrid.collageBase`
* `Canon.PartialGrid.IsInertLeg`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.PartialGrid

variable (n : ℕ)

/-- The pointed sets under the collage. -/
noncomputable def collageBase : (collage n : SSet.{0}) ⟶ nerve SegalGammaᵒᵖ :=
  (collage n).ι ≫ fst _ _ ≫ toGammaOp n

theorem gridsIncl_collageBase : gridsIncl n ≫ collageBase n = nerveMap (occupied n).op :=
  ofNerve_toGammaOp n

theorem levelsIncl_collageBase :
    levelsIncl n ≫ collageBase n = nerveMap (CategoryTheory.Prod.fst _ _ ⋙ (occupied n).op) :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_toGammaOp n) m)
      (c ⋙ CategoryTheory.Prod.fst _ _)

variable {n}

/-- An edge from a partial grid to discs over an inert map of pointed sets. -/
def IsInertLeg (e : (collage n : SSet.{0}) _⦋1⦌) : Prop :=
  (e.1.2 : ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) 1).obj 0 ≠ WithTerminal.star ∧
    (e.1.2 : ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) 1).obj 1 = WithTerminal.star ∧
      SegalGamma.IsInert ((collageBase n).app _ e : ComposableArrows SegalGammaᵒᵖ 1).hom.unop

end Canon.PartialGrid
