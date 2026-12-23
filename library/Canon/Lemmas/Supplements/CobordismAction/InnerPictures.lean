import Canon.Lemmas.Supplements.CobordismAction.InnerBoxes
import Canon.Lemmas.Supplements.CobordismAction.PictureBase

/-!
# The pictures of the boxes inside a cell

Every box inside a cell is a framed bordism with a picture to the cell.  This is natural in the
operators of cells, and the picture is empty if the box lies over the looped part of the shape of
the cell.  So a theory of framed bordisms with pictures has values on the boxes inside cells.

## Main definitions

* `Supplements.outerBoxes`: all boxes over the parameters of cells, and `outerBoxes.bord`, the
  framed bordisms that they are.
* `Supplements.innerBoxes.picture`: the boxes inside cells as framed bordisms with pictures.

## Main results

* `Supplements.innerBoxes.looped_picture`, `Supplements.innerBoxes.outer_bord`: the pictures are
  empty on the looped part, and the bordisms under them are the boxes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The values at `⟨1⟩` of diagrams on Segal's category and the multi-indices. -/
abbrev pointSlice : (SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤
    NUpleSimplicialSpace.{0} 3 :=
  (Functor.whiskeringLeft _ _ _).obj
    (CategoryTheory.Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin 3 → SimplexCategory)ᵒᵖ)

/-- All boxes over the parameters of the cells. -/
def outerBoxes : BoxCell ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const _).obj (IntN 3) ⊗ paramShape

/-- The boxes over the parameters of the cells as framed bordisms. -/
def outerBoxes.bord :
    outerBoxes ⟶ (BoxCell.toPicture ⋙ baseBord ⋙ Functor.uncurry) ⋙ pointSlice where
  app J :=
    { app K :=
        { app L := ↾fun q : (∀ i : Fin 3, IntSimplex (K.unop i).len L.unop.len) ×
              (Δ[J.cell.dim] : SSet.{0}).obj L =>
            ((framedBox q.1, q.2) : FamilySimplex J.cell.dim 1 K L)
          naturality _ _ f := by
            ext q
            exact Prod.ext (framedBox_spatial f.unop.toOrderHom q.1).symm rfl }
      naturality _ _ g := by
        ext L q
        exact Prod.ext ((framedBox_reindex (fun i => (g.unop i).toOrderHom) q.1).symm.trans
          (congrArg (StableStrTuple.reindex fun i => (g.unop i).toOrderHom)
            (StableStrTuple.gamma_id (framedBox q.1)).symm)) rfl }
  naturality _ _ _ := by
    ext K L q
    exact Prod.ext (StableStrTuple.rotate_one (framedBox q.1)).symm rfl

namespace innerBoxes

variable {Y : BoxCell ⥤ NUpleSimplicialSpace.{0} 3} (y : Y ⟶ boxShape)

/-- The intervals of the boxes inside cells. -/
def intervals : innerBoxes y ⟶ (Functor.const _).obj (IntN 3) where
  app J :=
    { app K := { app _ := ↾fun q : InnerBox y J K _ => q.1.1, naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The boxes inside cells among all boxes over the parameters. -/
def outer : innerBoxes y ⟶ outerBoxes :=
  lift (intervals y) (shape y ≫ y ≫ boxShape.param)

/-- The boxes over the looped part of the shapes of cells among all boxes inside them. -/
def looped : innerBoxes loopedShape.ι ⟶ innerBoxes (𝟙 boxShape) where
  app J :=
    { app K :=
        { app L := ↾fun q : InnerBox loopedShape.ι J K L =>
            (⟨(q.1.1, ((loopedShape.ι.app J).app K).app L q.shape), q.2⟩ :
              InnerBox (𝟙 boxShape) J K L)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The boxes inside cells as framed bordisms with pictures to the cells. -/
def picture : innerBoxes (𝟙 boxShape) ⟶
    (BoxCell.toPicture ⋙ pictureBord ⋙ Functor.uncurry) ⋙ pointSlice where
  app J :=
    { app K :=
        { app L := ↾fun q : InnerBox (𝟙 boxShape) J K L => boxPicture q.2
          naturality _ _ f := by
            ext q
            exact (boxPicture_spatial q.2 f.unop.toOrderHom).symm }
      naturality _ _ g := by
        ext L q
        exact (boxPicture_reindex q.2 fun i => (g.unop i).toOrderHom).symm.trans
          (congrArg (PictureTuple.reindex fun i => (g.unop i).toOrderHom)
            (PictureTuple.gamma_id (boxPicture q.2)).symm) }
  naturality _ _ e := by
    ext K L q
    exact (boxPicture_push q.2 e).symm

/-- The pictures of the boxes over the looped part are empty. -/
theorem looped_picture : looped ≫ picture = (outer loopedShape.ι ≫ outerBoxes.bord) ≫
    Functor.whiskerRight (Functor.whiskerLeft BoxCell.toPicture
      (Functor.whiskerRight emptyPicture Functor.uncurry)) pointSlice := by
  ext J K L (q : InnerBox loopedShape.ι J K L)
  refine boxPicture_eq_empty (J := J.cell) q.2 ?_
  obtain ⟨i, hi, a, ha⟩ := q.shape.1.2
  have h : ∀ x x', boxShape.indices (((loopedShape.ι.app J).app K).app L q.shape) i x =
      boxShape.indices (((loopedShape.ι.app J).app K).app L q.shape) i x' :=
    fun x x' => (ha x).trans (ha x').symm
  fin_cases i
  · exact .inl (h _ _)
  · exact .inr (h _ _)
  · exact absurd hi (by decide)

/-- The bordisms under the pictures are the boxes. -/
theorem outer_bord : outer (𝟙 boxShape) ≫ outerBoxes.bord = picture ≫
    Functor.whiskerRight (Functor.whiskerLeft BoxCell.toPicture
      (Functor.whiskerRight forgetPicture Functor.uncurry)) pointSlice := by
  ext J K L q
  rfl

end innerBoxes

end Supplements

end
