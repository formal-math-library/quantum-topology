import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction

/-!
# The simplices of a space on which the rotations act, over pictures

Let the rotations of `ℝ³` act on a space `X`.  A picture has an operator on the parameters of its
boxes and a family of rotations, and both act on the simplices of `X`, so that these form a presheaf
on pictures.  Every simplex of `X` is a map to it from the solidly framed boxes over the simplex.

## Main definitions

* `Supplements.pictureSimplices X`: the simplices of `X` over the parameters of boxes.
* `Supplements.pictureSimplices.ofSimplex`: a simplex of `X` as a map from solidly framed boxes.

## Main results

* `Supplements.pictureSimplices.ofSimplex_map`, `Supplements.pictureSimplices.ofSimplex_smul`:
  this map is natural in the simplex, and the rotations turn the framings.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The simplicial group of rotations of `ℝ³`, in the lowest universe. -/
abbrev smallRotations : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)

/-- The rotations of a picture, as a simplex of the group of rotations. -/
def rotationSimplex {J K : PictureCell} (f : J ⟶ K) :
    smallRotations.obj (op (pictureParam.obj J)) :=
  Picture.rot f

variable (X : SSet.{0}) [ModObj smallRotations X]

/-- The simplices of a space `X` with an action of the rotations, as a presheaf on pictures: over a
box they are the simplices of the dimension of its parameters.  A picture pulls them back along its
operator on the parameters and turns them by the inverses of its rotations, as it does with solid
framings. -/
def pictureSimplices : PictureCellᵒᵖ ⥤ Type where
  obj J := X.obj (op (pictureParam.obj J.unop))
  map f := ↾fun x => smulApp smallRotations X (invApp smallRotations (rotationSimplex f.unop))
    (X.map (pictureParam.map f.unop).op x)
  map_id J := by
    apply ConcreteCategory.hom_ext
    intro x
    change smulApp smallRotations X (invApp smallRotations (oneApp smallRotations _))
      (X.map (𝟙 _) x) = x
    rw [invApp_oneApp, oneApp_smulApp]
    exact ConcreteCategory.congr_hom (X.map_id _) x
  map_comp {L K J} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change smulApp smallRotations X (invApp smallRotations (mulApp smallRotations
        (smallRotations.map (pictureParam.map g.unop).op (rotationSimplex f.unop))
        (rotationSimplex g.unop))) (X.map ((pictureParam.map f.unop).op ≫
          (pictureParam.map g.unop).op) x) =
      smulApp smallRotations X (invApp smallRotations (rotationSimplex g.unop))
        (X.map (pictureParam.map g.unop).op (smulApp smallRotations X
          (invApp smallRotations (rotationSimplex f.unop)) (X.map (pictureParam.map f.unop).op x)))
    rw [invApp_mulApp_rev, mulApp_smulApp, map_smulApp, map_invApp]
    exact congrArg (fun y => smulApp smallRotations X _ (smulApp smallRotations X _ y))
      (ConcreteCategory.congr_hom (X.map_comp _ _) x)

namespace pictureSimplices

variable {X} {p q : SimplexCategory}

/-- The operator to a simplex that a solidly framed box over it has. -/
def operator {J : PictureCellᵒᵖ} (y : (solidFramings p).obj J) : pictureParam.obj J.unop ⟶ p :=
  SimplexCategory.Hom.mk y.2

/-- The framing of a solidly framed box, as a simplex of the group of rotations. -/
def framing {J : PictureCellᵒᵖ} (y : (solidFramings p).obj J) :
    smallRotations.obj (op (pictureParam.obj J.unop)) :=
  y.1

/-- A simplex of `X` as a map from the solidly framed boxes over it: an operator to the simplex
pulls it back, and a framing turns it. -/
def ofSimplex (x : X.obj (op p)) : solidFramings p ⟶ pictureSimplices X where
  app _ := ↾fun y => smulApp smallRotations X (framing y) (X.map (operator y).op x)
  naturality K J f := by
    apply ConcreteCategory.hom_ext
    intro y
    change smulApp smallRotations X (mulApp smallRotations
        (invApp smallRotations (rotationSimplex f.unop))
        (smallRotations.map (pictureParam.map f.unop).op (framing y)))
          (X.map ((operator y).op ≫ (pictureParam.map f.unop).op) x) =
      smulApp smallRotations X (invApp smallRotations (rotationSimplex f.unop))
        (X.map (pictureParam.map f.unop).op (smulApp smallRotations X (framing y)
          (X.map (operator y).op x)))
    rw [mulApp_smulApp, map_smulApp]
    exact congrArg (fun y => smulApp smallRotations X _ (smulApp smallRotations X _ y))
      (ConcreteCategory.congr_hom (X.map_comp _ _) x)

/-- The map of a simplex is natural in the simplex. -/
theorem ofSimplex_map (θ : p ⟶ q) (x : X.obj (op q)) :
    ofSimplex (X.map θ.op x) = solidFramings.map θ ≫ ofSimplex x :=
  NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro y
    exact congrArg (smulApp smallRotations X (framing y))
      (ConcreteCategory.congr_hom (X.map_comp _ _) x).symm

/-- Turning a simplex by a family of rotations turns the framings by it first. -/
theorem ofSimplex_smul (h : smallRotations.obj (op p)) (x : X.obj (op p)) :
    ofSimplex (smulApp smallRotations X h x) = solidFramings.turn h ≫ ofSimplex x :=
  NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro y
    change smulApp smallRotations X (framing y) (X.map (operator y).op
        (smulApp smallRotations X h x)) =
      smulApp smallRotations X (mulApp smallRotations (framing y)
        (smallRotations.map (operator y).op h)) (X.map (operator y).op x)
    rw [mulApp_smulApp, map_smulApp]

end pictureSimplices

end Supplements

end
