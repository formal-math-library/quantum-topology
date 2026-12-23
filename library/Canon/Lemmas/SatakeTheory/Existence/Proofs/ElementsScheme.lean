import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.NerveTrivialFibration
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsPoints

/-!
# Elements over a prestack that are the points of a scheme

Let `F` be a functor from the points of a prestack in groupoids to sets whose category of elements
is equivalent, over the algebras, to the category of points of a scheme `Y`.  Then the dg points of
the de Rham prestack with an element of `F` map by a trivial fibration to the dg points of `Y_dR`.

## Main definitions and results

* `SatakeTheory.elementsScheme`, with `SatakeTheory.elementsScheme_algebra`;
* `SatakeTheory.trivialFibrations_elementsScheme`, `SatakeTheory.elementsOverMap_elementsScheme`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry DerivedGeometry
open InfinityCat DerivedGeometry.ClassicalPrestack
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemePointOfDgPoint
  isPullback_schemePointOfDgPoint schemeDeRhamPrestackMap)

namespace SatakeTheory

variable {k : Type u} [Field k] (X : ClassicalPrestack k) {Y : Over (Spec (CommRingCat.of k))}
  {F : X.obj ⥤ Type (u + 1)}
  {Φ : F.Elements ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements}
  (hΦ : Φ ⋙ CategoryOfElements.π _ = CategoryOfElements.π F ⋙ X.p)

include hΦ in
/-- The dg points with an element lie over the points of the scheme. -/
theorem elementsScheme_condition :
    (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π F)) ≫ nerveMap Φ) ≫
        (schemePointsPrestack Y).pointsProjection =
      ((nerveElements (classicalPoints X) F).hom ≫ Prestack.dgPoints.algebra X.deRham) ≫
        ClosedSupport.dgReducedPiZero k := by
  have h : nerveMap Φ ≫ (schemePointsPrestack Y).pointsProjection =
      nerveMap (CategoryOfElements.π F) ≫ X.pointsProjection := congrArg nerveMap hΦ
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (isPullback_classicalPoints X).w).trans
        (Category.assoc _ _ _).symm)))))

/-- The dg points with an element, as dg points of the scheme. -/
def elementsScheme : (nerveElements (classicalPoints X) F).left ⟶
    (Prestack.dgPoints (schemeDeRham Y) : SSet.{u + 1}) :=
  (isPullback_schemePointOfDgPoint Y).lift _ _ (elementsScheme_condition X hΦ)

/-- It lies over the algebras. -/
theorem elementsScheme_algebra :
    elementsScheme X hΦ ≫ Prestack.dgPoints.algebra (schemeDeRham Y) =
      (nerveElements (classicalPoints X) F).hom ≫ Prestack.dgPoints.algebra X.deRham :=
  (isPullback_schemePointOfDgPoint Y).lift_snd _ _ _

/-- Its points of the scheme. -/
theorem elementsScheme_point :
    elementsScheme X hΦ ≫ schemePointOfDgPoint Y =
      pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π F)) ≫ nerveMap Φ :=
  (isPullback_schemePointOfDgPoint Y).lift_fst _ _ _

/-- **The dg points with an element are those of the scheme.** -/
theorem trivialFibrations_elementsScheme [Φ.Full] [Φ.Faithful] (hsurj : Function.Surjective Φ.obj) :
    SSet.trivialFibrations (elementsScheme X hΦ) := by
  have h₁ : IsPullback (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π F)))
      (elementsScheme X hΦ ≫ Prestack.dgPoints.algebra (schemeDeRham Y))
      (nerveMap Φ ≫ (schemePointsPrestack Y).pointsProjection)
      (ClosedSupport.dgReducedPiZero k) := by
    have h : nerveMap Φ ≫ (schemePointsPrestack Y).pointsProjection =
        nerveMap (CategoryOfElements.π F) ≫ X.pointsProjection := congrArg nerveMap hΦ
    rw [elementsScheme_algebra, h]
    exact (IsPullback.of_hasPullback _ _).flip.paste_vert (isPullback_classicalPoints X)
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (IsPullback.of_bot h₁ (elementsScheme_point X hΦ).symm (isPullback_schemePointOfDgPoint Y))
    (trivialFibrations_nerveMap Φ hsurj)

/-- The map to the points of a scheme is natural in the scheme. -/
theorem elementsOverMap_elementsScheme {F' : X.obj ⥤ Type (u + 1)}
    {Y' : Over (Spec (CommRingCat.of k))}
    {Φ' : F'.Elements ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj Y').Elements}
    (hΦ' : Φ' ⋙ CategoryOfElements.π _ = CategoryOfElements.π F' ⋙ X.p) (α : F' ⟶ F)
    (f : Y' ⟶ Y) (h : NatTrans.mapElements α ⋙ Φ =
      Φ' ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)) :
    (elementsOverMap (classicalPoints X) α).left ≫ elementsScheme X hΦ =
      elementsScheme X hΦ' ≫ Prestack.dgPointsMap (schemeDeRhamPrestackMap f) := by
  refine (isPullback_schemePointOfDgPoint Y).hom_ext ?_ ?_
  · have h' : Prestack.dgPointsMap (schemeDeRhamPrestackMap f) ≫ schemePointOfDgPoint Y =
        schemePointOfDgPoint Y' ≫ ClassicalPrestack.pointsMap
          (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)) := by
      ext d x
      rfl
    rw [Category.assoc, Category.assoc, h', elementsScheme_point,
      reassoc_of% (elementsScheme_point X hΦ')]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (elementsOverMap_snd _ _)).trans
      (Category.assoc _ _ _))).trans ((congrArg (pullback.snd _ _ ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm)
    exact congrArg nerveMap h
  · rw [Category.assoc, elementsScheme_algebra, Category.assoc, Prestack.dgPointsMap_algebra,
      elementsScheme_algebra, ← Category.assoc, Over.w]

end SatakeTheory

end
