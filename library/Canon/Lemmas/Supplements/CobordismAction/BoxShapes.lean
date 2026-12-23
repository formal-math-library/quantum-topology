import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.HigherFusion.Ribbon.BoxParam

/-!
# The shapes of boxes

A box has a multi-index, its numbers of intervals in the three directions, and a simplex of
parameters.  Its shape is the 3-uple simplicial space that the two represent together: a map from
it to a 3-fold Segal space is a grid of composable cells over the parameters.  The cells are
2-endomorphisms of an object when the grid is constant with this value on the looped part of the
shape, where one of the first two directions is constant.

## Main definitions

* `Supplements.boxShape`: the shapes of boxes.
* `Supplements.loopedShape`: their looped parts.
* `Supplements.paramShape`: the simplices of their parameters.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion
open CobordismSingularities (UnitPart)

noncomputable section

namespace Supplements

/-- The looped part of a cell: the maps to a multi-index that are constant in one of the first two
directions. -/
def loopedCell : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj c :=
    { obj K := {φ : K.unop ⟶ c // (UnitPart.looped 2 c).Mem φ}
      map θ := ↾fun φ => ⟨θ.unop ≫ φ.1, UnitPart.comp _ _ φ.2⟩
      map_id _ := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (Category.id_comp φ.1)
      map_comp _ _ := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (Category.assoc _ _ φ.1) }
  map {c d} e :=
    { app K := ↾fun φ => ⟨φ.1 ≫ e, by
        obtain ⟨i, hi, a, ha⟩ := φ.2
        exact ⟨i, hi, (e i).toOrderHom a, fun x => congrArg (e i).toOrderHom (ha x)⟩⟩
      naturality _ _ _ := rfl }
  map_id _ := NatTrans.ext <| funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (Category.comp_id φ.1)
  map_comp _ _ := NatTrans.ext <| funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (Category.assoc φ.1 _ _).symm

/-- The looped part of a cell in the cell. -/
def loopedCell.ι : loopedCell ⟶ yoneda where
  app _ := { app _ := ↾fun φ => φ.1, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The simplices of the parameters of boxes, in every multi-index. -/
def paramShape : BoxCell ⥤ NUpleSimplicialSpace.{0} 3 :=
  boxParam ⋙ SSet.stdSimplex ⋙ Functor.const _

/-- The shapes of boxes: a simplex of the shape is a cell of the multi-index of the box with a
simplex of its parameters. -/
def boxShape : BoxCell ⥤ NUpleSimplicialSpace.{0} 3 :=
  (BoxCell.toIndex ⋙ yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const _)) ⊗
    paramShape

/-- The looped parts of the shapes of boxes. -/
def loopedShape : BoxCell ⥤ NUpleSimplicialSpace.{0} 3 :=
  (BoxCell.toIndex ⋙ loopedCell ⋙
    (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const _)) ⊗ paramShape

/-- The looped part of a shape in the shape. -/
def loopedShape.ι : loopedShape ⟶ boxShape :=
  Functor.whiskerLeft _ (Functor.whiskerRight loopedCell.ι _) ▷ paramShape

/-- The parameters of the simplices of a shape. -/
def boxShape.param : boxShape ⟶ paramShape :=
  snd _ _

end Supplements

end
