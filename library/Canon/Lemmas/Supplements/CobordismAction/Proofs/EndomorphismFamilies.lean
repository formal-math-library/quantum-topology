import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalentDiagrams
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.LiftComparison

/-!
# The 2-endomorphisms of a space of objects on boxes

The cells of the 2-endomorphisms of a space of objects `X` are the values of the functor of its
simplices that the 2-endomorphisms of its objects form.

## Main result

* `Supplements.areEquivalent_endomorphismFamilies`: the cells of 2-endomorphisms on boxes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

section Boxes

/-- The multi-index of a box with the simplex of its parameters. -/
def boxFamily : BoxCell ⥤ (Fin 3 → SimplexCategory) × SimplexCategory :=
  BoxCell.toIndex.prod' boxParam

/-- Families of cells over the parameters of a box have the shape of the box, for a functor `F` that
takes multi-indices to sets of cells. -/
def boxFamily.shapeIso (F : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) :
    boxFamily ⋙ ((CategoryTheory.Prod.fst _ _ ⋙ F ⋙ discreteCells) ⊗ familyParam) ≅
      (BoxCell.toIndex ⋙ F ⋙ (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const _)) ⊗
        paramShape :=
  whiskerRightIso (Functor.isoWhiskerLeft (BoxCell.toIndex ⋙ F) discreteCells.downIso) paramShape

/-- The looped parts are kept. -/
theorem boxFamily.ι_shapeIso (J : BoxCell) :
    loopedFamilyShape.ι.app (boxFamily.obj J) ≫ (boxFamily.shapeIso yoneda).hom.app J =
      (boxFamily.shapeIso loopedCell).hom.app J ≫ loopedShape.ι.app J :=
  rfl

/-- The parameters are kept. -/
theorem boxFamily.shapeIso_param (J : BoxCell) : familyShape.param.app (boxFamily.obj J) ≫ 𝟙 _ =
    (boxFamily.shapeIso yoneda).hom.app J ≫ boxShape.param.app J :=
  rfl

/-- Families of objects over the parameters of boxes as families over simplices. -/
def boxFamily.elements (E : NUpleSimplicialSpace.{0} 3) :
    (transformationVertices E paramShape).Elements ⥤
      (transformationVertices E familyParam).Elements where
  obj a := ⟨op (boxFamily.obj a.1.unop), a.2⟩
  map f := ⟨(boxFamily.map f.1.unop).op, f.2⟩

variable {E D : NUpleSimplicialSpace.{0} 3} (p : E ⟶ D)

/-- The cells over a box are the families of cells over its parameters. -/
def toFamilies : lifts p loopedShape.ι boxShape.param ⟶
    boxFamily.elements E ⋙ lifts p loopedFamilyShape.ι familyShape.param where
  app x := liftSpace.restrict p ((boxFamily.shapeIso loopedCell).hom.app x.1.unop)
    ((boxFamily.shapeIso yoneda).hom.app x.1.unop) (𝟙 _) (boxFamily.ι_shapeIso _)
    (boxFamily.shapeIso_param _) (precomp_id_apply _ _ _)
  naturality _ _ f :=
    liftSpace.restrict_square p (b₁ := paramShape.map f.1.unop) (b₂ := 𝟙 _) (d₁ := 𝟙 _)
      (d₂ := paramShape.map f.1.unop)
      ((boxFamily.shapeIso loopedCell).hom.naturality f.1.unop).symm
      ((boxFamily.shapeIso yoneda).hom.naturality f.1.unop).symm rfl
      (loopedShape.ι.naturality f.1.unop).symm (boxShape.param.naturality f.1.unop).symm
      (boxFamily.ι_shapeIso _) (boxFamily.shapeIso_param _) (boxFamily.ι_shapeIso _)
      (boxFamily.shapeIso_param _) (loopedFamilyShape.ι.naturality (boxFamily.map f.1.unop)).symm
      (familyShape.param.naturality (boxFamily.map f.1.unop)).symm f.2 (precomp_id_apply _ _ _)
      (precomp_id_apply _ _ _) f.2

/-- This is an equivalence. -/
theorem isWeakEquivalence_toFamilies (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (x) : IsWeakEquivalence ((toFamilies p).app x) :=
  have h (F) (k) : IsWeakEquivalence (((boxFamily.shapeIso F).hom.app x.1.unop).app k) :=
    isWeakEquivalence_of_isIso (((boxFamily.shapeIso F).app x.1.unop).app k).hom
  isWeakEquivalence_liftSpace_restrict p _ _ (𝟙 _) hE hD (h _) (h _) (boxFamily.ι_shapeIso _)
    (boxFamily.shapeIso_param _) (precomp_id_apply _ _ _)

/-- A functor of two variables after a functor in the first one. -/
def uncurryCompCurryIso {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    (F : A ⥤ B) (G : B × C ⥤ D) :
    Functor.uncurry.obj (F ⋙ Functor.curry.obj G) ≅ F.prod (𝟭 C) ⋙ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp [← G.map_comp]

end Boxes

variable {X : SSet.{0}} [ModObj smallRotations X]

/-- **The cells of 2-endomorphisms on boxes.**  Let `v` be a space of objects of a symmetric
monoidal (∞,3)-category.  Its cells of 2-endomorphisms on a box are the families of 2-endomorphisms
of objects over the parameters of the box. -/
theorem areEquivalent_endomorphismFamilies {E D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hE : ∀ k, SSet.KanComplex ((E.obj (1 : ℕ)).obj k))
    (hD : ∀ k, SSet.KanComplex ((D.obj (1 : ℕ)).obj k)) (v : X ⟶ (E.obj (1 : ℕ)).core)
    (π : E ⟶ D) : AreEquivalent (endomorphismCellsOf v π)
      (boxSimplices X ⋙ Functor.uncurry.obj (endomorphismFamilies v (π.app (1 : ℕ)))) :=
  have e := Functor.isoWhiskerLeft (boxSimplices X) (uncurryCompCurryIso (CategoryOfElements.map v)
    (familyCells _ ⋙ lifts (π.app (1 : ℕ)) loopedFamilyShape.ι familyShape.param))
  (AreEquivalent.of_isWeakEquivalence (fun _ => kanComplex_liftSpace _ hE hD _)
    (Functor.whiskerLeft (CategoryOfElements.map (boxValues v ≫ objectFamilies (E.obj (1 : ℕ))))
      (toFamilies (π.app (1 : ℕ)))) fun _ => isWeakEquivalence_toFamilies _ hE hD _).trans
    (AreEquivalent.of_iso (fun _ => kanComplex_liftSpace _ hE hD _) e).symm

end Supplements

end
