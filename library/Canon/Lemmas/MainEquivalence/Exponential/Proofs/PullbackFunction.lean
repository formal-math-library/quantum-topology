import Canon.LanglandsStatement.ExtensionCharacter
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFrame
import Canon.Lemmas.MainEquivalence.Exponential.ResolvedClasses

/-!
# Values of a function at the points of an affine scheme

A function on a scheme is a map to the affine line, and so gives classes at the points of an affine
scheme over it. These are the reductions of its value on the affine scheme.

## Main definitions and results

* `LanglandsStatement.map_lineValue`: values are natural.
* `LanglandsStatement.specPoint`: the point that is a map from an affine scheme.
* `LanglandsStatement.exists_elementsLift_pullback`: the classes.
* `LanglandsStatement.liftsClass_of_aug_eq`: cycles over the value lift them.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals CommDGAlgCat AlgebraicGeometry
open DerivedGeometry.ReductionPoint (schemePointsPrestack toSchemePoint toSchemeDeRhamPoints)

namespace LanglandsStatement

section Line

variable {k : Type u} [Field k] {Y : ClassicalPrestack k}
  (χ : Y.toBasedCategory ⥤ᵇ (ClassicalPrestack.affineLine k).toBasedCategory)

/-- A point with given coordinate has this value. -/
theorem lineValue_eq {y : Y.obj} {x : Y.p.obj y}
    (h : χ.obj y = ClassicalPrestack.affineLine.point k (Y.p.obj y) x) : lineValue χ y = x := by
  have key : ∀ {o : (ClassicalPrestack.affineLine k).obj} {A : CommAlgCat.{u} k} {x : A}
      (_ : o = ClassicalPrestack.affineLine.point k A x)
      (hA : (ClassicalPrestack.affineLine k).p.obj o = A),
      (eqToHom hA).hom (ClassicalPrestack.affineLine.coord k o) = x := by
    rintro _ A x rfl hA
    rfl
  exact key h (χ.w_obj y)

/-- Values are natural. -/
theorem map_lineValue {y y' : Y.obj} (g : y ⟶ y') :
    (Y.p.map g).hom (lineValue χ y) = lineValue χ y' := by
  have key : ∀ {o o' : (ClassicalPrestack.affineLine k).obj} (f : o ⟶ o') {A A' : CommAlgCat.{u} k}
      (hA : (ClassicalPrestack.affineLine k).p.obj o = A)
      (hA' : (ClassicalPrestack.affineLine k).p.obj o' = A') {φ : A ⟶ A'}
      (_ : (ClassicalPrestack.affineLine k).p.map f = eqToHom hA ≫ φ ≫ eqToHom hA'.symm),
      φ.hom ((eqToHom hA).hom (ClassicalPrestack.affineLine.coord k o)) =
        (eqToHom hA').hom (ClassicalPrestack.affineLine.coord k o') := by
    rintro o o' f _ _ rfl rfl φ h
    obtain rfl : (ClassicalPrestack.affineLine k).p.map f = φ :=
      h.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact f.2
  exact key (χ.map g) (χ.w_obj y) (χ.w_obj y') (Functor.congr_hom χ.w g)

end Line

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)

/-- The classes of a map to the de Rham prestack of the line at the points. -/
theorem exists_elementsLift_pullback
    (c : schemeDeRham X ⟶ (ClassicalPrestack.affineLine k).deRham) :
    ∃ (x : ∀ z : (finiteTypePoints k R).FullSubcategory, (semifreeClasses k).obj
        (((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
          algebraConstantForms k).obj z))
      (hx : ∀ {z w : (finiteTypePoints k R).FullSubcategory} (g : z ⟶ w),
        (semifreeClasses k).map (((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
          algebraConstantForms k).map g) (x z) = x w),
      nerveMap (elementsLift ((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
          algebraConstantForms k) x hx) ≫ linePoints k =
        (nerveMap (ClassicalPoint.toReductionPoint p) ≫ toSchemeDeRhamPoints X) ≫
          Prestack.dgPointsMap c := by
  obtain ⟨f, hf, hf'⟩ := exists_hom_linePoints ((nerveMap (ClassicalPoint.toReductionPoint p) ≫
    toSchemeDeRhamPoints X) ≫ Prestack.dgPointsMap c) (nerveMap ((finiteTypePoints k R).ι ⋙
      (PointModels.standard k R).alg ⋙ algebraConstantForms k)) (by
    rw [Category.assoc, Prestack.dgPointsMap_algebra, ClassicalPoint.toSchemeDeRhamPoints_algebra]
    rfl)
  obtain ⟨Φ, rfl⟩ : ∃ Φ, nerveMap Φ = f := ⟨_, nerveMap_functorOfNerveMap f⟩
  obtain ⟨x, hx, rfl⟩ := exists_elementsLift_eq Φ (NerveCone.nerveMap_injective hf')
  exact ⟨x, hx, hf⟩

variable {p} {G : (schemePointsPrestack X).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.affineLine k).toBasedCategory}
  {x : ∀ z : (finiteTypePoints k R).FullSubcategory, (semifreeClasses k).obj
    (((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙ algebraConstantForms k).obj z)}
  {hx : ∀ {z w : (finiteTypePoints k R).FullSubcategory} (g : z ⟶ w),
    (semifreeClasses k).map (((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
      algebraConstantForms k).map g) (x z) = x w}
  (h : nerveMap (elementsLift ((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
      algebraConstantForms k) x hx) ≫ linePoints k =
    (nerveMap (ClassicalPoint.toReductionPoint p) ≫ toSchemeDeRhamPoints X) ≫
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G))

include h in
/-- The class of a function at a point is its value there. -/
theorem class_eq_lineValue (z : (finiteTypePoints k R).FullSubcategory) :
    x z = lineValue G ((toSchemePoint X).obj ((ClassicalPoint.toReductionPoint p).obj z)) := by
  let y : (schemePointsPrestack X).obj :=
    (toSchemePoint X).obj ((ClassicalPoint.toReductionPoint p).obj z)
  have h₁ : Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G) ≫
      ((Prestack.dgPoints _).ι ≫ fst _ _) ≫ (fibreProduct
        (ClassicalPrestack.affineLine k).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
          fst _ _ =
        ReductionPoint.schemePointOfDgPoint X ≫ ClassicalPrestack.pointsMap G := by
    ext d x
    rfl
  have h₂ : nerveMap (elementsLift ((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
        algebraConstantForms k) x hx) ≫ nerveMap (Functor.Elements.precomp
          (reducedSemifreePiZero k) (forget (CommAlgCat.{u} k))) =
      nerveMap (ClassicalPoint.toReductionPoint p) ≫ nerveMap (toSchemePoint X) ≫
        ClassicalPrestack.pointsMap G := by
    refine (congrArg (_ ≫ ·) (linePoints_classes k).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (ReductionPoint.toSchemeDeRhamPoints_point X))
  have e' : G.obj y = ClassicalPrestack.affineLine.point k ((schemePointsPrestack X).p.obj y)
      (x z) :=
    (congrArg (fun f => (f.app (op ⦋0⦌) (nerveEquiv.symm z) :
      ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) h₂).symm
  exact (lineValue_eq G e').symm

variable (p) in
/-- The point of a scheme given by a map from the spectrum of an algebra. -/
abbrev specPoint : (schemePointsPrestack X).obj :=
  Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj X) (CommAlgCat.of k R) p

omit hx h in
variable (p) in
/-- The points of the algebra lie over this point. -/
def specPointMap (z : (finiteTypePoints k R).FullSubcategory) :
    specPoint p ⟶ (show (schemePointsPrestack X).obj from
      (toSchemePoint X).obj ((ClassicalPoint.toReductionPoint p).obj z)) :=
  CategoryOfElements.homMk _ _
    (ClassicalPoint.reduced z.obj ≫ (resolvedReductionIso k).inv.app z.obj.alg)
    (Functor.map_comp_apply ((Scheme.schemePoints (CommRingCat.of k)).obj X) _ _ _)

include h in
/-- A cycle over the value of a function lifts its class. -/
theorem liftsClass_of_aug_eq (z : (finiteTypePoints k R).FullSubcategory)
    {a : zeroCycles ((PointModels.standard k R).alg.obj z.obj).1}
    (ha : (PointModels.standard k R).augClass z.obj (CommDGAlgCat.toZeroHomology _ a) =
      z.obj.pt (lineValue G (specPoint p))) :
    LiftsClass ((elementsLift ((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
      algebraConstantForms k) x hx).obj z) a := by
  let A := z.obj.alg
  let ψ : R := lineValue G (specPoint p)
  let i := (resolvedReductionIso k).app A
  have hi : Function.Injective i.hom.hom := fun b c hbc =>
    (congr($(i.hom_inv_id).hom b)).symm.trans
      ((congrArg i.inv.hom hbc).trans congr($(i.hom_inv_id).hom c))
  have hxz : x z = i.inv.hom ((ClassicalPoint.reduced z.obj).hom ψ) :=
    (class_eq_lineValue h z).trans (map_lineValue G (specPointMap p z)).symm
  refine hi ?_
  refine Eq.trans ?_ ((congrArg i.hom.hom hxz).trans
    congr($(i.inv_hom_id).hom ((ClassicalPoint.reduced z.obj).hom ψ))).symm
  refine Eq.trans ?_ (congrArg (Ideal.Quotient.mk (nilradical A)) ha)
  exact congrArg (Ideal.Quotient.mk (nilradical A)) (resolvedPiZeroIso_cycleClass A a)

end LanglandsStatement

end
