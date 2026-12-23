import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Lemmas.InfinityCat.CatElements.Proofs.InitialElement
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.EmptyFamily
import Canon.Lemmas.InfinityCat.Proofs.CatInftyTimesColimits
import Canon.Lemmas.InfinityCat.Proofs.PointedObjectsInitial
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SmallObjects
import Canon.Lemmas.Supplements.PresentableMorita.Opposite

/-!
# Pointed small infinity-categories with their products

The families of small infinity-categories with points are the pointed objects of small
infinity-categories with their products.  They have good relative tensor products.  The points are
objects of the infinity-categories, also when the arrows are turned round.

## Main results

* `Supplements.isPointedObjects_pointedFamilies`
* `Supplements.hasGoodRelativeTensorProducts_pointedFamilies`
* `Supplements.exists_pointedFamilies_map`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace Supplements

/-- Small infinity-categories under product have good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_catInftyTimes {D : SSet.{1}} {r : D ⟶ NDelta.{1} 1}
    (hr : IsDeltaOfSymmetric CatInftyTimes.proj.{0} r) : HasGoodRelativeTensorProducts r :=
  hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
    CatInftyTimes.isCompatibleWithColimitsOfShape_nDelta_proj hr

section

variable {T : CatInfty.{1} ⟶ CatInfty.{1}}
  {D : SSet.uliftFunctor.{2}.obj CatInftyTimes.{0} ⟶ CatInfty.{1}}

/-- Among the objects of the members of families and their coCartesian arrows there is an initial
one, over the empty family. -/
theorem exists_isStronglyInitial_objects (hT : InfinityCat.IsEquivalence T)
    (hT' : ∀ c : CatInfty.{1} _⦋0⦌, (∀ n, Nonempty (Unique ((CatInfty.obj c).obj.obj n))) →
      ∃ (Z : SSet.{1}) (_ : ∀ n, Nonempty (Unique (Z.obj n)))
        (k : (CatInfty.obj (T.app _ c)).obj ⟶ Z), InfinityCat.IsEquivalence k)
    (hD : (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product) ≫ T = D) :
    ∃ i : (Straightening.leftPart (catElements.proj D) : SSet.{1}) _⦋0⦌,
      (catElements.proj D).app _ i.1 = CoherentNerve.vertexOf CatFamily.empty ∧
        IsStronglyInitial i := by
  have : Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{0}))
  let X : CatObj.{1} := kanToCat.obj (kanComplexNerve.point.{1}.obj ⟨⟨0⟩⟩)
  have : ∀ n, Unique (X.carrier.obj n) := fun _ => stdSimplex.objEquiv.unique
  have hX : ∀ n, Unique ((CatInfty.obj (CoherentNerve.vertexOf X)).obj.obj n) := this
  obtain ⟨Z, hZ, k, hk⟩ := hT' (CoherentNerve.vertexOf X) fun n => ⟨hX n⟩
  have (n : SimplexCategoryᵒᵖ) : Unique (Z.obj n) := (hZ n).some
  obtain ⟨η, hη⟩ := CatInftyTimes.exists_isUniversalArrow_raise hT (CoherentNerve.vertexOf X) hk hD
    (x := CoherentNerve.vertexOf CatFamily.empty) (ComposableArrows.ext₀ rfl)
  exact exists_isStronglyInitial_leftPart hη

end

/-- Forgetting the points is a left fibration. -/
theorem leftFibrations_leftPart (D : SSet.uliftFunctor.{2}.obj CatInftyTimes.{0} ⟶ CatInfty.{1}) :
    leftFibrations ((Straightening.leftPart (catElements.proj D)).ι ≫ catElements.proj D) := by
  have hw := isCoCartesianFibration_catElementsProj D
  exact leftFibrations_of_forall_isCoCartesianEdge
    (Straightening.isCoCartesianFibration_leftPart hw) (Straightening.isCoCartesianEdge_leftPart hw)

/-- There is an initial pointed family: the empty one. -/
theorem exists_isStronglyInitial_pointedFamilies : ∃ i : pointedFamilies _⦋0⦌,
    pointedFamiliesProj.app _ i = CoherentNerve.vertexOf CatFamily.empty ∧ IsStronglyInitial i := by
  have := Straightening.quasicategory_catInfty.{1}
  exact exists_isStronglyInitial_objects (T := 𝟙 _) (isEquivalence_of_isIso _)
    (fun c hc => ⟨(CatInfty.obj c).obj, hc, 𝟙 (CatInfty.obj c).obj,
      have := (CatInfty.obj c).property
      isEquivalence_of_isIso (𝟙 (CatInfty.obj c).obj)⟩)
      (Category.comp_id _)

/-- **Pointed small infinity-categories are the pointed objects** of small infinity-categories with
their products. -/
theorem isPointedObjects_pointedFamilies : IsPointedObjects CatInftyTimes.proj.{0}
    (pointedFamiliesProj ≫ CatInftyTimes.proj) pointedFamiliesProj := by
  obtain ⟨i, hi, hi'⟩ := exists_isStronglyInitial_pointedFamilies
  exact isPointedObjects_of_isStronglyInitial (leftFibrations_leftPart _) hi'
    ((congrArg (CatInftyTimes.proj.app _) hi).trans (ComposableArrows.ext₀ rfl))

/-- Pointed small infinity-categories have products. -/
theorem isSymmetricMonoidal_pointedFamilies :
    InfinityCat.IsSymmetricMonoidal (pointedFamiliesProj ≫ CatInftyTimes.proj) :=
  isPointedObjects_pointedFamilies.1

/-- **Pointed small infinity-categories have good relative tensor products.** -/
theorem hasGoodRelativeTensorProducts_pointedFamilies {D : SSet.{1}} {r : D ⟶ NDelta.{1} 1}
    (hr : IsDeltaOfSymmetric (pointedFamiliesProj ≫ CatInftyTimes.proj) r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨k₀, hk₀⟩ := exists_isStronglyInitial_nDelta.{1}
  have := isSymmetricMonoidal_pointedFamilies
  exact hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
    (isPointedObjects_pointedFamilies.isCompatibleWithColimitsOfShape hk₀
      CatInftyTimes.isCompatibleWithColimitsOfShape_nDelta_proj) hr

/-- **The points of small infinity-categories are objects of them**, also when the arrows are turned
round.  Every object of a member is such a point. -/
theorem exists_pointedFamilies_map {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T) :
    ∃ J : pointedFamilies ⟶ (Straightening.leftPart (smallObjectsProj T) : SSet.{1}),
      J ≫ (Straightening.leftPart (smallObjectsProj T)).ι ≫ smallObjectsProj T =
        pointedFamiliesProj ∧ InfinityCat.IsEquivalence J := by
  obtain ⟨i, hi, hi'⟩ := exists_isStronglyInitial_pointedFamilies
  obtain ⟨j, hj, hj'⟩ := exists_isStronglyInitial_objects (T := T)
    (D := CatInftyTimes.raise.{0} ≫ CatInftyTimes.product ≫ T) hT.isEquivalence (fun c hc => by
      obtain ⟨k, hk⟩ := hT.exists_value c
      exact ⟨SSet.opFunctor.obj (CatInfty.obj c).obj, fun n => hc _, k, hk⟩) (Category.assoc _ _ _)
  have hl := leftFibrations_leftPart (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product ≫ T)
  have hl' := leftFibrations_leftPart (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product)
  have : Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{0}))
  have := hl.innerFibration
  have := hl'.innerFibration
  have : Quasicategory pointedFamilies := quasicategory_of_innerFibration pointedFamiliesProj
  have : Quasicategory (Straightening.leftPart (smallObjectsProj T) : SSet.{1}) :=
    quasicategory_of_innerFibration
      ((Straightening.leftPart (smallObjectsProj T)).ι ≫ smallObjectsProj T)
  obtain ⟨J, hJ, hJi⟩ := hi'.exists_lift hl.isCoCartesianFibration hl.isCoCartesianEdge
    pointedFamiliesProj j (hj.trans hi.symm)
  exact ⟨J, hJ, isEquivalence_of_isStronglyInitial hl'.isCoCartesianFibration hl'.isCoCartesianEdge
    hl.isCoCartesianFibration hl.isCoCartesianEdge (isEquivalence_of_isIso (𝟙 _)) J
      (hJ.trans (Category.comp_id _).symm) hi' (hJi.symm ▸ hj')⟩

end Supplements

end
