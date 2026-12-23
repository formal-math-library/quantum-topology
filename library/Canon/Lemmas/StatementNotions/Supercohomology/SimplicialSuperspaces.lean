import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Involutive

/-!
# Superspaces from simplicial categories

The nerves of the levels of a simplicial category with an involution of the identity functors form a
simplicial superspace, whose diagonal is a superspace.

## Main definitions

* `HigherFusion.Superspace.diagonal`: the diagonal of a simplicial superspace.
* `FurtherProofs.MultifusionClassification.InvolutiveCat.superspace`: the nerve of a category with
  an involution, as a functor to superspaces.

## Main results

* `HigherFusion.Superspace.isEquivariantWeakEquivalence_diagonal_map`: the diagonal preserves
  levelwise weak equivalences.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram.Bisimplicial (diag isWeakEquivalence_diag_map)

namespace HigherFusion.Superspace

/-- Maps of superspaces commute with the action on simplices. -/
theorem hom_smulApp {Y Z : Superspace.{u}} (g : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (z : BZTwo.{u}.X.obj n) (y : Y.X.obj n) :
    g.hom.app n (smulApp BZTwo.X Y.X z y) = smulApp BZTwo.X Z.X z (g.hom.app n y) :=
  congrArg (fun f => f.app n (z, y)) (IsModHom.smul_hom (A := BZTwo.{u}.X) (f := g.hom))

/-- The diagonal of a simplicial superspace, with the action on each level. -/
noncomputable def diagonalObj (W : SimplexCategoryᵒᵖ ⥤ Superspace.{u}) : Superspace.{u} where
  X := diag.obj (W ⋙ Mod.forget _)
  mod :=
    { smul :=
        { app := fun n => ↾fun x => smulApp BZTwo.X (W.obj n).X x.1 x.2
          naturality := fun n m θ => by
            ext x
            exact ((congrArg ((W.obj m).X.map θ) (hom_smulApp (W.map θ) x.1 x.2)).trans
              (map_smulApp BZTwo.X (W.obj m).X θ x.1 _)).symm }
      one_smul := by
        ext n x
        exact oneApp_smulApp BZTwo.X (W.obj n).X x.2
      mul_smul := by
        ext n x
        exact mulApp_smulApp BZTwo.X (W.obj n).X x.1.1 x.1.2 x.2 }

/-- The diagonal of simplicial superspaces, as a functor. -/
noncomputable def diagonal : (SimplexCategoryᵒᵖ ⥤ Superspace.{u}) ⥤ Superspace.{u} where
  obj := diagonalObj
  map {V W} α :=
    { hom := diag.map (Functor.whiskerRight α (Mod.forget _))
      isModHom := ⟨by
        ext n x
        exact hom_smulApp (α.app n) x.1 x.2⟩ }

/-- The diagonal of a map that is a weak equivalence on each level is a weak equivalence. -/
theorem isEquivariantWeakEquivalence_diagonal_map {V W : SimplexCategoryᵒᵖ ⥤ Superspace.{u}}
    (α : V ⟶ W) (h : ∀ n, IsEquivariantWeakEquivalence (α.app n)) :
    IsEquivariantWeakEquivalence (diagonal.map α) :=
  isWeakEquivalence_diag_map _ h

end HigherFusion.Superspace

namespace FurtherProofs.MultifusionClassification.InvolutiveCat

open HigherFusion

/-- The nerve of a category with an involution, as a functor to superspaces. -/
noncomputable def superspace : InvolutiveCat.{u} ⥤ Superspace.{u} where
  obj C := C.involution.superspace
  map F := IdInvolution.superspaceMap F.1 F.2

end FurtherProofs.MultifusionClassification.InvolutiveCat
