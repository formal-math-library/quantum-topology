import Canon.Lemmas.DerivedGeometry.RanContractible.ResolutionPiZero
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.CoordinateSheets
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartSectionsDeRham
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.DeRhamPoints

/-!
# The resolved points of a chart are the points of the line

The diagram of dg points of the de Rham prestack of a functor with a coordinate over the
resolutions of the algebras of finite type is, up to an equivalence over these algebras, the
nerve of any category equivalent to the elements of its reduced points, such as that of the points
of the line with sheets of the coordinate.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.LinePoint.sheetsAlgebras`: the algebras of finite type of the
  points with sheets.
* `DerivedGeometry.DeRhamLine.LinePoint.exists_resolvedIndex`,
  `DerivedGeometry.DeRhamLine.LinePoint.exists_sheetsIndex`: the equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat SatakeTheory.RankOne.InfinityCat
open LanglandsStatement.FormalLine (SheetsOf)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

/-- The nerve of a category moved to one universe higher is the nerve of the category. -/
def nerveAsSmallDownIso (C : Type (u + 1)) [Category.{u} C] :
    nerve (AsSmall.{u + 1} C) ≅ (nerve C : SSet.{u + 1}) where
  hom := { app := fun d => ↾fun x : ComposableArrows (AsSmall.{u + 1} C) d.unop.len =>
             x ⋙ AsSmall.down
           naturality := fun _ _ _ => rfl }
  inv := { app := fun d => ↾fun x : ComposableArrows C d.unop.len => x ⋙ AsSmall.up
           naturality := fun _ _ _ => rfl }

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

open _root_.DerivedGeometry

/-- The algebras of finite type of the points with sheets. -/
def sheetsAlgebras {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type u}
    {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
    (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
      c S (F.map f p) = f.hom (c R p)) : CoordinatePoints hmap ⥤ RanContractible.Algebras k :=
  finiteTypeProp.lift (CategoryOfElements.π _ ⋙ (finitePoints k).ι ⋙ forgetAlg)
    fun z => z.1.property

/-- The elements of the reduced classes of the resolutions of the algebras of finite type. -/
abbrev reducedResolution (k : Type u) [CommRing k] [Algebra ℚ k] :
    RanContractible.Algebras k ⥤ CommAlgCat.{u} k :=
  (RanContractible.resolution k ⋙ RanContractible.semifreePiZero k) ⋙
    CommAlgCat.nilradicalReduction k

variable {k : Type u} [CommRing k] [Algebra ℚ k] {F : CommAlgCat.{u} k ⥤ Type u}

/-- The resolved points are indexed by any category equivalent to the elements of the reduced
points over algebras of finite type. -/
theorem exists_resolvedIndex {C : Type (u + 1)} [Category.{u} C] (L₀ : C ⥤ ReducedElements F)
    [L₀.IsEquivalence] :
    ∃ φ : nerve (AsSmall.{u + 1} C) ⟶
        (Prestack.resolvedDiagram (ClassicalPrestack.ofFunctor F).deRham).left,
      InfinityCat.IsEquivalence φ ∧
        φ ≫ Prestack.resolvedDiagramBase _ =
          (nerveAsSmallDownIso _).hom ≫ nerveMap (L₀ ⋙ CategoryOfElements.π _) := by
  let Y := (ClassicalPrestack.ofFunctor F).deRham
  let N := ClassicalPrestack.ofFunctor F
  let T := reducedResolution k
  have hT : RanContractible.resolutionPoints k ≫ toAnimated k ≫
      animatedAlgebras.reducedPiZero k = nerveMap T :=
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k))
        (RanContractible.resolutionPoints_piZero k))
  have sq := ((IsPullback.of_hasPullback (Prestack.dgPoints.algebra Y)
    (RanContractible.resolutionPoints k)).flip.paste_vert
      (Prestack.isPullback_dgPoints Y).flip).paste_vert
      (isPullback_fibreProduct N.pointsProjection (animatedAlgebras.reducedPiZero k)).flip
  rw [Category.assoc, hT] at sq
  let j := (isPullback_nerveMap_elementsPre T F).flip.isoIsPullback _ _ sq
  let e : T ≅ finiteTypeProp.ι ⋙ CommAlgCat.nilradicalReduction k :=
    Functor.isoWhiskerRight (RanContractible.resolutionPiZeroIso k) _
  let L : C ⥤ (T ⋙ F).Elements := L₀ ⋙ CategoryOfElements.map (Functor.whiskerRight e.inv F)
  have : (CategoryOfElements.map (Functor.whiskerRight e.inv F)).IsEquivalence :=
    isEquivalence_elementsMap _
  have : L.IsEquivalence := inferInstance
  refine ⟨(nerveAsSmallDownIso _).hom ≫ nerveMap L ≫ j.hom, ?_, ?_⟩
  · exact InfinityCat.IsEquivalence.iso_comp_iso
      (CoherentNerve.isEquivalence_nerveMap L.asEquivalence) (nerveAsSmallDownIso _) j
  · refine (Category.assoc _ _ _).trans (congrArg ((nerveAsSmallDownIso _).hom ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (nerveMap _ ≫ ·)
      (IsPullback.isoIsPullback_hom_fst _ _ _ _)).trans ?_)
    rfl

/-- **The resolved points of a chart are the points of the line with sheets** of a coordinate. -/
theorem exists_sheetsIndex {k : Type u} [Field k] [Algebra ℚ k] {F : CommAlgCat.{u} k ⥤ Type u}
    {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
    (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
      c S (F.map f p) = f.hom (c R p)) :
    ∃ φ : nerve (SheetsOf (coordinateSheets hmap)) ⟶
        (Prestack.resolvedDiagram (ClassicalPrestack.ofFunctor F).deRham).left,
      InfinityCat.IsEquivalence φ ∧
        φ ≫ Prestack.resolvedDiagramBase _ =
          (nerveAsSmallDownIso _).hom ≫ nerveMap (sheetsAlgebras hmap) :=
  exists_resolvedIndex (sheetsElements hmap)

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

end
