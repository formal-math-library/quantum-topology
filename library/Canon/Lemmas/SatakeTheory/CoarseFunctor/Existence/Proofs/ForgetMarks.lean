import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.RanSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.LabelColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingAlong

/-!
# The colours of sheaves over the Ran space

A sheaf over the Ran space without marked points has values at the Hecke colours with one cluster.
They are those of its pullback to the Ran space with no marked points, at the colours for the new
labels of the module without labels.

## Main results

* `SatakeTheory.ColourMarks.toRan_toSpread`: points over finite subsets do not depend on marks.
* `SatakeTheory.ColourMarks.imagePointsMap_toRan`: they are natural in the category of colours.
* `SatakeTheory.colourReading_labelFiber`: the values of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral
open FurtherNotions (LabelSet)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {ι κ : Type u}
  {K : SSet.{u + 1}}

/-- **Without the marks** the dg points at finite subsets depend on the subsets alone. -/
theorem markedPoint_toSpread {P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    {z : K ⟶ (markedRan X ι).points} {y : K ⟶ (markedRan X κ).points} (hz : SeesSubset P z)
    (hy : SeesSubset P y) (e : z ≫ Prestack.Hom.points (markedRan.subset X ι) =
      y ≫ Prestack.Hom.points (markedRan.subset X κ)) :
    markedPoint P z hz ≫ Prestack.dgPointsMap (markedSpread.toSpread X W ι) =
      markedPoint P y hy ≫ Prestack.dgPointsMap (markedSpread.toSpread X W κ) := by
  have hp {ι : Type u} {z : K ⟶ (markedRan X ι).points} (h : SeesSubset P z) :
      (markedSystem P z h ≫ Prestack.Hom.points (markedSpread.toSpread X W ι)) ≫
        (ranSpread X W).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [Category.assoc, Prestack.Hom.points_proj, markedSystem_proj]
  refine (dgPointFamily_map _ _ _ _ (hp hz)).trans (Eq.trans ?_
    (dgPointFamily_map _ _ _ _ (hp hy)).symm)
  have e' : markedSystem P z hz ≫ Prestack.Hom.points (markedSpread.toSpread X W ι) =
      markedSystem P y hy ≫ Prestack.Hom.points (markedSpread.toSpread X W κ) :=
    (pullback.lift_fst _ _ _).trans ((restrictToGraphs_left_congr rfl e _ _ _ _ rfl).trans
      (pullback.lift_fst _ _ _).symm)
  congr 1

/-- The sets of entries of tuples do not depend on the marks. -/
theorem markedSubset_subset {C : Type (u + 1)} [Category.{0} C] {T : C ⥤ HeckeOperation.{u}}
    {c : K ⟶ nerve C} {q : K ⟶ (heckeTuples X).left}
    (h : c ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _) (m : OutputMarks T ι)
    (m' : OutputMarks T κ) (hT : KeepsAllLabels T) :
    markedSubset h m hT ≫ Prestack.Hom.points (markedRan.subset X ι) =
      markedSubset h m' hT ≫ Prestack.Hom.points (markedRan.subset X κ) := by
  refine (readDeRham_map (readSubsets X m hT) h _).trans (Eq.trans ?_
    (readDeRham_map (readSubsets X m' hT) h _).symm)
  exact congrArg (fun α => readDeRham α h) (NatTrans.ext (funext fun _ => rfl))

namespace ColourMarks

variable {D D' : Type (u + 1)} [Category.{0} D] [Category.{0} D']
  {g : D ⥤ FactorisationOperad.{u + 1}} (m : ColourMarks g ι) (hT : KeepsAllLabels (besideAlong g))
  (F : D' ⥤ D)

/-- **The points over finite subsets do not depend on the marks.** -/
theorem toRan_toSpread (m' : ColourMarks g κ) :
    m.toRan X W hT ≫ Prestack.dgPointsMap (markedSpread.toSpread X W ι) =
      m'.toRan X W hT ≫ Prestack.dgPointsMap (markedSpread.toSpread X W κ) :=
  markedPoint_toSpread _ _ (markedSubset_subset _ _ _ _)

/-- Marked labels of colours, along a functor. -/
def precomp : ColourMarks (F ⋙ g) ι where
  hasOnePosition := ⟨fun d => m.hasOnePosition.card (F.obj d), fun f s =>
    m.hasOnePosition.isSome (F.map f) s⟩
  isHecke d := m.isHecke (F.obj d)
  cluster d := m.cluster (F.obj d)
  mark d := m.mark (F.obj d)
  label_mark f := m.label_mark (F.map f)

/-- **The points over finite subsets with marks** are natural in the category of colours. -/
theorem imagePointsMap_toRan (hT' : KeepsAllLabels (besideAlong (F ⋙ g))) :
    imagePointsMap g (colourOperations X W) F ≫ m.toRan X W hT = (m.precomp F).toRan X W hT' := by
  let c := imagePointsMap g (colourOperations X W) F
  have hs : c ≫ imageSpectral g X W = imageSpectral (F ⋙ g) X W :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spectralPoint X W) (pullback.lift_snd _ _ _))
  have hc : c ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      nerveMap (Operation.along F (g ⋙ FactorisationOperad.toFinPtd)) := pullback.lift_fst _ _ _
  have h₀ := imageSpectral_operations (g := F ⋙ g) X W
  have h₁ : (c ≫ pullback.fst _ _) ≫ nerveMap (besideAlong g) =
      (c ≫ imageSpectral g X W ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (imageSpectral_operations X W)).trans
      (Category.assoc _ _ _).symm)
  have e : c ≫ markedSubset (imageSpectral_operations X W) m.outputMarks hT =
      markedSubset h₀ (m.precomp F).outputMarks hT' := by
    refine (comp_markedSubset _ _ _ c h₁).trans ((markedSubset_congr (T := besideAlong g) hc
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ dgPointTuples X W) hs)) _ h₀).trans ?_)
    exact readDeRham_precomp (Operation.along F (g ⋙ FactorisationOperad.toFinPtd)) _ h₀ h₀
  have h := (m.seesCluster.seesSubset (imageSpectral_operations X W) m.outputMarks hT).restrict c
  exact (markedPoint_comp _ _ _ c h).symm.trans (markedPoint_congr h _ hs e)

end ColourMarks

/-- Sections given by points depend on the functor alone. -/
theorem reading_congr {D O : Type (u + 1)} [Category.{0} D] [Category.{0} O]
    {π : O ⥤ FinPtd.{u + 1}} {g g' : D ⥤ O} {B E V : SSet.{u + 1}} {ω : V ⟶ nerve (Operation π)}
    {β : V ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}} {a : K ⟶ B} (hg : g = g') {h : HasOnePosition (g ⋙ π)}
    {h' : HasOnePosition (g' ⋙ π)} {ζ : imagePoints g ω ⟶ K} {ζ' : imagePoints g' ω ⟶ K}
    (e : ζ = eqToHom (congrArg (fun g => imagePoints g ω) hg) ≫ ζ')
    (hζ : ζ ≫ a = pullback.snd _ _ ≫ β) (hζ' : ζ' ≫ a = pullback.snd _ _ ≫ β) :
    reading ω β p a h ζ hζ = reading ω β p a h' ζ' hζ' := by
  subst hg
  obtain rfl : ζ = ζ' := e.trans (Category.id_comp _)
  rfl

variable (X W)

/-- The points over finite subsets of the colours with one cluster. -/
theorem toRan_toSpread_eq {g : LabelSet.{u} ⥤ FactorisationOperad.{u + 1}}
    (hg : g = LabelSet.toColour) (m : ColourMarks g ι)
    (hT : KeepsAllLabels (ColourMarks.besideAlong g)) :
    m.toRan X W hT ≫ Prestack.dgPointsMap (markedSpread.toSpread X W ι) =
      eqToHom (congrArg (fun g => imagePoints g (colourOperations X W)) hg) ≫
        LabelSet.toRan X W := by
  subst hg
  exact (m.toRan_toSpread hT LabelSet.colourMarks).trans (Category.id_comp _).symm

/-- **The values of a sheaf over the Ran space** are those of its pullback to the Ran space with no
marked points. -/
theorem colourReading_labelFiber [CharZero k] :
    Prestack.underlyingPullback (markedSpread.toSpread X W (ULift.{u} (Fin 0))) ▷ _ ≫
      _ ◁ nerveMap labelFiber ≫ colourReading X W 0 = FurtherNotions.ranReading X W := by
  let m := (LabelledOperator.underMarks.{u} 0).colourMarks
  have hT : KeepsAllLabels (ColourMarks.besideAlong (labelFiber.{u} ⋙
      Functor.Fiber.fiberInclusion ⋙ LabelledOperator.coloursLast)) :=
    labelFiber_coloursLast ▸ LabelSet.keepsAllLabels
  refine (congrArg (_ ▷ _ ≫ ·) (whiskerLeft_reading _ _ _ labelFiber
    (m.precomp labelFiber).hasOnePosition)).trans ((whiskerRight_reading (moduleFamilyProj k)
      (m.precomp labelFiber).hasOnePosition
      (Prestack.underlyingPullback (markedSpread.toSpread X W (ULift.{u} (Fin 0)))) rfl _ _
        (c := Prestack.dgPointsMap (markedSpread.toSpread X W (ULift.{u} (Fin 0)))) ?_).trans
          (reading_congr labelFiber_coloursLast ?_ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans
      (imagePointsMap_base (m.toRan_algebra X W _) labelFiber))
  · exact (congrArg (· ≫ _) (m.imagePointsMap_toRan _ labelFiber hT)).trans
      (toRan_toSpread_eq X W labelFiber_coloursLast (m.precomp labelFiber) hT)

end SatakeTheory

end
