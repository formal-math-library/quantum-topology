import Canon.Lemmas.Supplements.CobordismAction.EndomorphismCells
import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction

/-!
# The 2-endomorphisms of a space of objects

Let `p` be a map of 3-uple simplicial spaces from `E` to `D`.  A simplex of the space of objects of
`E` is a family of objects.  The families of grids of cells that are constant with these values
where one of the first two directions is, and that `p` takes to constant grids, form a 3-uple
simplicial space, which is functorial in the simplex.  Over a vertex it is the double delooping of
the 2-endomorphisms of an object over the identity of its image.

## Main definitions

* `Supplements.familyShape`: the shapes of families of cells over a simplex.
* `Supplements.twoEndomorphismFamilies p`: the 2-endomorphisms of the objects of `E`, as a functor
  of the simplices of the space of objects.
* `Supplements.endomorphismFamilies v p`: the same for a space of objects `v`.
* `Supplements.boxSimplices X`: the boxes with a simplex of `X`, as simplices with multi-indices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- Presheaves of sets on multi-indices as diagrams of discrete spaces. -/
abbrev discreteCells : ((Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) ⥤ NUpleSimplicialSpace.{u} 3 :=
  (Functor.whiskeringRight _ _ _).obj (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))

/-- In the smallest universe the discrete spaces need no lift. -/
def discreteCells.downIso : discreteCells.{0} ≅
    (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const Type) :=
  (Functor.whiskeringRight _ _ _).mapIso
    (Functor.isoWhiskerRight uliftFunctorTrivial (SimplicialObject.const Type))

/-- The simplices over which families of cells are given. -/
abbrev familyParam : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{u} 3 :=
  CategoryTheory.Prod.snd _ _ ⋙ SSet.stdSimplex ⋙ Functor.const _

/-- The shapes of families of cells over a simplex. -/
def familyShape : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{u} 3 :=
  (CategoryTheory.Prod.fst _ _ ⋙ yoneda ⋙ discreteCells) ⊗ familyParam

/-- The looped parts of the shapes of families of cells. -/
def loopedFamilyShape : (Fin 3 → SimplexCategory) × SimplexCategory ⥤ NUpleSimplicialSpace.{u} 3 :=
  (CategoryTheory.Prod.fst _ _ ⋙ loopedCell ⋙ discreteCells) ⊗ familyParam

/-- The looped part of a shape in the shape. -/
def loopedFamilyShape.ι : loopedFamilyShape.{u} ⟶ familyShape :=
  Functor.whiskerLeft _ (Functor.whiskerRight loopedCell.ι _) ▷ familyParam

/-- The parameters of the simplices of a shape. -/
def familyShape.param : familyShape.{u} ⟶ familyParam :=
  snd _ _

/-- The families of objects with the multi-indices of cells, as transformations that are constant in
every direction of cells. -/
def familyCells (C : NUpleSimplicialSpace.{u} 3) :
    C.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ ⥤
      (transformationVertices C familyParam).Elements where
  obj a := ⟨op (a.2.unop, a.1.1.unop), coherentNat.ofNatTrans
    ((Functor.const _).map (SSet.yonedaEquiv.symm a.1.2) ≫ degenerateCells C)⟩
  map {a b} f := ⟨Quiver.Hom.op (f.2.unop, f.1.1.unop),
    (coherentNat.precomp_ofNatTrans _ _).trans (congrArg (fun y => coherentNat.ofNatTrans
      ((Functor.const _).map y ≫ degenerateCells C))
        ((SSet.yonedaEquiv_symm_naturality_left (X := C.core) f.1.1.unop a.1.2).trans
          (congrArg SSet.yonedaEquiv.symm f.1.2)))⟩

/-- The 2-endomorphisms of the objects of `E` over the identities of their images under `p`: the
double deloopings of families of 2-endomorphisms, for the simplices of the space of objects. -/
def twoEndomorphismFamilies {E D : NUpleSimplicialSpace.{u} 3} (p : E ⟶ D) :
    E.core.Elements ⥤ NUpleSimplicialSpace.{u} 3 :=
  Functor.curry.obj (familyCells E ⋙ lifts p loopedFamilyShape.ι familyShape.param)

/-- The 2-endomorphisms of a space of objects `v`, for its simplices. -/
abbrev endomorphismFamilies {X : SSet.{u}} {E D : NUpleSimplicialSpace.{u} 3} (v : X ⟶ E.core)
    (p : E ⟶ D) : X.Elements ⥤ NUpleSimplicialSpace.{u} 3 :=
  CategoryOfElements.map v ⋙ twoEndomorphismFamilies p

/-- The boxes with a simplex of `X` over their parameters, as simplices with multi-indices. -/
def boxSimplices (X : SSet.{0}) [ModObj smallRotations X] :
    (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements ⥤
      X.Elements × (Fin 3 → SimplexCategory)ᵒᵖ where
  obj a := (⟨op (boxParam.obj a.1.unop), a.2⟩, op (BoxCell.toIndex.obj a.1.unop))
  map {a b} f := (⟨(boxParam.map f.1.unop).op,
    ((boxValues (𝟙 X)).naturality_apply f.1 a.2).symm.trans f.2⟩, (BoxCell.toIndex.map f.1.unop).op)

end Supplements

end
