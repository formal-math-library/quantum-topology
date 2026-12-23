import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.Supplements.CobordismAction.FramedTheories
import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction
import Canon.Lemmas.Supplements.CobordismAction.ParameterFamilies
import Canon.Lemmas.Supplements.CobordismAction.PictureBase

/-!
# Theories of framed bordisms with pictures

Let `π` be a symmetric monoidal functor from `E` to `D`, and `Z` a family of framed theories with
values in `E` over the parameters of a box.  A theory of framed bordisms with pictures to the box is
an extension of `Z` if it is `Z` on the empty pictures, and lies over `Z` if `π` makes it forget the
pictures.  The spaces of such theories form a functor on the pictures: a picture composes with the
pictures of bordisms, moves the parameters, and turns the framings by its rotations.

## Main definitions

* `Supplements.familyTheories E`: families of framed theories as theories of framed bordisms over
  the parameters of boxes.
* `Supplements.theoryLifts π`: the spaces of theories of framed bordisms with pictures.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

section Diagram

variable {n : ℕ} (G : SSet.{0}) [GrpObj G] (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The diagram out of which the symmetric monoidal functors from `A` are the coherent
transformations. -/
abbrev functorSource : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))

/-- A product with a space, as a diagram with parameters. -/
def functorSource.ofTimes (L : SSet.{0}) :
    Functor.uncurry.obj (A ⋙ (Functor.whiskeringRight _ _ _).obj (tensorRight L)) ⟶
      timesSpace (functorSource A) L where
  app d := (symmMonoidalFun.pointCell A).app d ▷ L
  naturality d d' f := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((symmMonoidalFun.pointCell A).naturality f) c) x.1

variable [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A.map f).app k)]

/-- A group that acts on `A` acts on the diagram. -/
abbrev functorSource.modObj (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj G ((functorSource A).obj d) :=
  tensorLeftModObj G ((A.obj d.1).obj d.2) _

attribute [local instance] functorSource.modObj

/-- The maps of the diagram respect the action. -/
theorem functorSource.isModHom (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d') :
    IsModHom G ((functorSource A).map f) :=
  isModHom_tensorHom G _ ((A.map f.1).app d.2 ≫ (A.obj d'.1).map f.2) _

end Diagram

attribute [local instance] functorSource.modObj functorSource.isModHom

/-- The framed bordisms over the parameters of a box, as a diagram with parameters. -/
def baseBord.toFramed (J : PictureCell) : Functor.uncurry.obj (baseBord.obj J) ⟶
    timesSpace (functorSource (PBordFrGamma 3 3)) (SSet.stdSimplex.obj (pictureParam.obj J)) :=
  functorSource.ofTimes _ _

/-- The simplicial group of orthogonal transformations of `ℝ³`. -/
abbrev orthogonalSimplices : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ)

/-- The rotations of a picture, as a simplex of the orthogonal group. -/
def orthogonalSimplex {J K : PictureCell} (f : J ⟶ K) :
    orthogonalSimplices.obj (op (pictureParam.obj J)) :=
  (extSing.map (Matrix.rotationGroup.inclusion 3 :
    C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ))).app _ (rotationSimplex f)

/-- A picture moves the parameters of bordisms and turns their framings. -/
theorem baseBord.toFramed_naturality {J K : PictureCell} (f : J ⟶ K) :
    Functor.uncurry.map (baseBord.map f) ≫ baseBord.toFramed K =
      baseBord.toFramed J ≫ timesSpace.turn orthogonalSimplices
        (SSet.yonedaEquiv.symm (orthogonalSimplex f))
          (SSet.stdSimplex.map (pictureParam.map f)) := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext x
  rfl

/-- Families of framed theories over the parameters of boxes as theories of framed bordisms over
these parameters. -/
def familyTheories (E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    pictureSimplices (framedTheories E) ⟶
      transformationVertices (Functor.uncurry.obj E) (baseBord ⋙ Functor.uncurry) where
  app J := ↾fun Z => (coherentNat.precomp (baseBord.toFramed J.unop) (Functor.uncurry.obj E)).app _
    (overParameters Z)
  naturality J K f := by
    apply ConcreteCategory.hom_ext
    intro Z
    refine (congrArg ((coherentNat.precomp (baseBord.toFramed K.unop)
      (Functor.uncurry.obj E)).app _) (overParameters_smulApp orthogonalSimplices
        (E := Functor.uncurry.obj E) (F := functorSource (PBordFrGamma 3 3))
          (pictureParam.map f.unop) (orthogonalSimplex f.unop) Z)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((coherentNat.precomp_comp _ _ _).symm.trans
        ((congrArg (coherentNat.precomp · _) (baseBord.toFramed_naturality f.unop).symm).trans
          (coherentNat.precomp_comp _ _ _))) _) (overParameters Z)

variable {E D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (π : E ⟶ D)

/-- The spaces of theories of framed bordisms with pictures to a box, for families `Z` of framed
theories over the parameters of the box: the theories with values in `E` that are `Z` on the empty
pictures and that `π` makes forget the pictures. -/
def theoryLifts : (pictureSimplices (framedTheories E)).Elements ⥤ SSet.{0} :=
  CategoryOfElements.map (familyTheories E) ⋙ lifts (Functor.uncurry.map π)
    (Functor.whiskerRight emptyPicture Functor.uncurry)
    (Functor.whiskerRight forgetPicture Functor.uncurry)

/-- The spaces of theories with values in Kan complexes are Kan complexes. -/
theorem kanComplex_theoryLifts (hE : ∀ m k, SSet.KanComplex ((E.obj m).obj k))
    (hD : ∀ m k, SSet.KanComplex ((D.obj m).obj k))
    (x : (pictureSimplices (framedTheories E)).Elements) :
    SSet.KanComplex ((theoryLifts π).obj x) :=
  kanComplex_liftSpace _ (fun d => hE d.1 d.2) (fun d => hD d.1 d.2) _

end Supplements

end
