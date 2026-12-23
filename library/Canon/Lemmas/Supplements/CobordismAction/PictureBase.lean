import Canon.Lemmas.Supplements.CobordismAction.PictureFunctor

/-!
# The framed bordisms under framed bordisms with pictures

The framed bordisms in families over the parameters of the cells are a functor on the pictures of
cells: a picture moves the parameters and turns the framings by its rotations.  They lie under the
bordisms with pictures, and include in them with the empty pictures.

## Main definitions

* `Supplements.baseBord`: the framed bordisms over the parameters of the cells.
* `Supplements.emptyPicture`: the bordisms with the empty pictures.
* `Supplements.forgetPicture`: the bordisms under the bordisms with pictures.
-/

open scoped Simplicial
open CategoryTheory HigherBord HigherFusion HigherCat MonoidalCategory

noncomputable section

namespace Supplements

/-- The framed bordisms of dimension three in families over the simplex of dimension `d`. -/
def familyGamma (d : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  PBordFrGamma 3 3 ⋙ (Functor.whiskeringRight _ _ _).obj (tensorRight (Δ[d] : SSet.{0}))

/-- A simplex of the families of framed bordisms: bordisms and an operator. -/
abbrev FamilySimplex (d m : ℕ) (P : (Fin 3 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) : Type :=
  FramedTuple m (fun i => (P.unop i).len) L.unop.len × (Δ[d] : SSet.{0}).obj L

/-- The operator of a simplex of a standard simplex. -/
def baseOperator {d : ℕ} {L : SimplexCategoryᵒᵖ} (s : (Δ[d] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) →o Fin (d + 1) :=
  (SSet.stdSimplex.objEquiv s).toOrderHom

/-- The framed bordisms in families over the simplex of a cell, as a functor on the pictures. -/
def baseBord : PictureCell ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 where
  obj J := familyGamma J.cell.dim
  map {J K} f :=
    { app := fun m =>
        { app := fun P =>
            { app := fun L => TypeCat.ofHom fun q : FamilySimplex J.cell.dim m P L =>
                ((q.1.rotate (turnBy f (baseOperator q.2)),
                  (SSet.stdSimplex.map (SimplexCategory.mkHom f.tube.param)).app L q.2) :
                    FamilySimplex K.cell.dim m P L)
              naturality := fun L L' e => by
                ext q : 3
                exact Prod.ext (congrArg (fun q => q.1.2.1) (PictureTuple.push_spatial f
                  e.unop.toOrderHom (.empty J.cell (baseOperator q.2) q.1))).symm rfl }
          naturality := fun P P' g => by
            ext L q : 4
            exact Prod.ext (congrArg (fun q => q.1.2.1) (PictureTuple.push_reindex f
              (fun i => (g.unop i).toOrderHom)
                (.empty J.cell (baseOperator q.2) q.1))).symm rfl }
      naturality := fun m m' g => by
        ext P L q : 6
        exact Prod.ext (congrArg (fun q => q.1.2.1) (PictureTuple.push_gamma f g.hom.toFun
          (.empty J.cell (baseOperator q.2) q.1))).symm rfl }
  map_id J := by
    ext m P L q : 8
    exact Prod.ext (congrArg (fun q => q.1.2.1) (PictureTuple.push_id
      (.empty J.cell (baseOperator q.2) q.1)))
        (congrArg (fun g => g.app L q.2) (SSet.stdSimplex.map_id ⦋J.cell.dim⦌))
  map_comp {J K N} f g := by
    ext m P L q : 8
    exact Prod.ext (congrArg (fun q => q.1.2.1) (PictureTuple.push_comp f g
      (.empty J.cell (baseOperator q.2) q.1))) rfl

/-- The framed bordisms with the empty pictures. -/
def emptyPicture : baseBord ⟶ pictureBord where
  app J :=
    { app := fun m =>
        { app := fun P =>
            { app := fun L => TypeCat.ofHom fun q : FamilySimplex J.cell.dim m P L =>
                PictureTuple.empty J.cell (baseOperator q.2) q.1
              naturality := fun L L' e => by
                ext q : 3
                exact (PictureTuple.spatial_empty (baseOperator q.2) q.1
                  e.unop.toOrderHom).symm }
          naturality := fun P P' g => by
            ext L q : 4
            exact (PictureTuple.reindex_empty (baseOperator q.2) q.1
              fun i => (g.unop i).toOrderHom).symm }
      naturality := fun m m' g => by
        ext P L q : 6
        exact (PictureTuple.gamma_empty (baseOperator q.2) q.1 g.hom.toFun).symm }
  naturality J K f := by
    ext m P L q : 8
    exact (PictureTuple.push_empty f (baseOperator q.2) q.1).symm

/-- The bordisms under the bordisms with pictures. -/
def forgetPicture : pictureBord ⟶ baseBord where
  app J :=
    { app := fun m =>
        { app := fun P =>
            { app := fun L => TypeCat.ofHom fun q : PictureTuple J.cell m
                  (fun i => (P.unop i).len) L.unop.len =>
                ((q.1.2.1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom q.1.1)) :
                  FamilySimplex J.cell.dim m P L)
              naturality := fun L L' e => by
                ext q : 3
                rfl }
          naturality := fun P P' g => by
            ext L q : 4
            rfl }
      naturality := fun m m' g => by
        ext P L q : 6
        rfl }
  naturality J K f := by
    ext m P L q : 8
    rfl

/-- The bordisms with the empty pictures have the given bordisms under them. -/
theorem emptyPicture_forgetPicture : emptyPicture ≫ forgetPicture = 𝟙 baseBord := by
  ext J m P L q : 10
  rfl

end Supplements
