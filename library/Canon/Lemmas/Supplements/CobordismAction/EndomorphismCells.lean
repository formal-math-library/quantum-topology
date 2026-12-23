import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Supplements.CobordismAction.BoxShapes
import Canon.Lemmas.Supplements.CobordismAction.FramedTheories
import Canon.Lemmas.Supplements.CobordismAction.LiftSpace

/-!
# The 2-endomorphisms of objects

Let `π` be a symmetric monoidal functor from `E` to `D`.  The 2-endomorphisms of an object `x` of
`E` that lie over the identity of `π x` are a braided monoidal (∞,1)-category, given by its double
delooping.  For a space of objects its cells form a functor on the boxes with a family of objects
over their parameters.  The rotations act on the space of framed theories, whose objects are the
values at the point.

## Main definitions

* `Supplements.objectFamilies C`: the families of objects of `C` over the parameters of boxes.
* `Supplements.endomorphismCellsOf v π`: the cells of the 2-endomorphisms of a space of objects.
* `Supplements.endomorphismCells π`: the same for the values of framed theories at the point.
-/

universe u

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The objects of an `n`-uple simplicial space as degenerate cells of every multi-index. -/
def degenerateCells {n : ℕ} (C : NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.const n C.core ⟶ C where
  app K := C.map (toZero K.unop).op
  naturality K L f := by
    have h : (toZero L.unop).op = (toZero K.unop).op ≫ f :=
      Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
    exact (Category.id_comp _).trans ((congrArg C.map h).trans (C.map_comp _ f))

/-- A family of objects over the parameters of a box as a transformation that is constant in every
direction of the box. -/
def objectFamilies (C : NUpleSimplicialSpace.{0} 3) :
    boxParam.op ⋙ C.core ⟶ transformationVertices C paramShape where
  app _ := ↾fun x => coherentNat.ofNatTrans
    ((Functor.const _).map (SSet.yonedaEquiv.symm x) ≫ degenerateCells C)
  naturality J K f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg (fun y => coherentNat.ofNatTrans ((Functor.const _).map y ≫ degenerateCells C))
      (SSet.yonedaEquiv_symm_naturality_left (X := C.core) (boxParam.map f.unop) x).symm).trans
        (coherentNat.precomp_ofNatTrans _ _).symm

variable {X : SSet.{0}} [ModObj smallRotations X]

/-- The values of a map on the simplices of `X` over the parameters of boxes. -/
def boxValues {Y : SSet.{0}} (v : X ⟶ Y) :
    BoxCell.toPicture.op ⋙ pictureSimplices X ⟶ boxParam.op ⋙ Y where
  app _ := v.app _
  naturality J K f := by
    apply ConcreteCategory.hom_ext
    intro x
    change v.app _ (smulApp smallRotations X (invApp smallRotations (oneApp smallRotations _))
      (X.map _ x)) = _
    rw [invApp_oneApp, oneApp_smulApp]
    exact NatTrans.naturality_apply _ _ _

variable {E D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The cells of the 2-endomorphisms of the objects `v x` of `E` over the identities of their images
under `π`, for the simplices `x` of `X` over the parameters of boxes: the grids of cells of `E` that
are constant at `v x` where one of the first two directions is constant, and that `π` takes to the
constant grid. -/
def endomorphismCellsOf (v : X ⟶ (E.obj (1 : ℕ)).core) (π : E ⟶ D) :
    (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements ⥤ SSet.{0} :=
  CategoryOfElements.map (boxValues v ≫ objectFamilies (E.obj (1 : ℕ))) ⋙
    lifts (π.app (1 : ℕ)) loopedShape.ι boxShape.param

/-- The cells of the 2-endomorphisms of `Z(pt)` over the identity of `π(Z(pt))`, for the framed
theories `Z` with values in `E`. -/
abbrev endomorphismCells (π : E ⟶ D) :
    (BoxCell.toPicture.op ⋙ pictureSimplices (framedTheories E)).Elements ⥤ SSet.{0} :=
  endomorphismCellsOf (X := framedTheories E) (PBordFrGamma.evalPoint 3 E) π

end Supplements

end
