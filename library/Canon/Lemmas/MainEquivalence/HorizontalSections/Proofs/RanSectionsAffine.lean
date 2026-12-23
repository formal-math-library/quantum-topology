import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanEvaluationFibres
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.TupleSectionsAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.TimesSquares

/-!
# Sections near finite subsets of a curve are affine

Let a family of finite subsets of points of a smooth curve be given.  The sections over the points
near the subsets of an affine left fibration are affine over the family.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isAffineMorphism_relativeSections_of_finiteSubsets`: affineness.
* `MainEquivalence.isAffineMorphism_ranSectionsBase`: sections near all finite subsets.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement LanglandsSpectral
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- **Sections near finite subsets are affine**: sections over the incidence of a family of finite
subsets of a curve of an affine left fibration. -/
theorem LanglandsSpectral.isAffineMorphism_relativeSections_of_finiteSubsets
    {K Γ Y P : SSet.{u + 1}} [Quasicategory Y] {t : K ⟶ (Prestack.ranSpace X).points}
    (ht : leftFibrations (t ≫ (Prestack.ranSpace X).proj)) {h : Γ ⟶ (ranIncidence X).left}
    {z : Γ ⟶ K} (sq : IsPullback h z (ranIncidence X).hom t) {g : Γ ⟶ Y} {p : P ⟶ Y}
    (hp : leftFibrations p) (ha : IsAffineMorphism (pullback.snd p g)) :
    IsAffineMorphism (relativeSections z g p).hom := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory K := quasicategory_of_leftFibrations ht
  have hz : leftFibrations z := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq
    (isDiscreteLeftFibration_familyMap X _).leftFibrations
  have : Quasicategory Γ := quasicategory_of_leftFibrations hz
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  obtain ⟨I, t₀, ht₀⟩ := exists_tupleRange_app X (t.app _ y)
  let ι := (ULift.down I).carrier
  let r := Prestack.Hom.points (tupleRange X ι)
  obtain ⟨x, rfl, -⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback t r).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) y t₀ ht₀.symm
  have hr := isPullback_incidenceRange X ι
  have hs : leftFibrations (pullback.fst t r) := MorphismProperty.pullback_fst
    (P := leftHornInclusions.rlp) _ _ (isDiscreteLeftFibration_tupleRange X ι).leftFibrations
  have : Quasicategory (pullback t r) := quasicategory_of_leftFibrations hs
  have hK : leftFibrations (pullback.snd t r ≫ (tuplesDeRham X ι).proj) := by
    rw [← Prestack.Hom.points_proj (tupleRange X ι), ← pullback.condition_assoc]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hs ht
  have sq' := IsPullback.of_hasPullback z (pullback.fst t r)
  have big := sq'.paste_horiz sq
  rw [pullback.condition] at big
  let h' := hr.lift _ _ (big.w.trans (Category.assoc _ _ _).symm)
  have h₁ : h' ≫ incidenceRange X ι = _ := hr.lift_fst _ _ _
  have sq'' := IsPullback.of_right (h₁ ▸ big) (hr.lift_snd _ _ _) hr
  refine (relativeSections.exists_isStronglyInitial_underObjects_iff sq'.w rfl hs hz hp sq' x).1 ?_
  exact isAffineMorphism_iff_forall_underObjects.1 (isAffineMorphism_relativeSections_of_tuples hK
    sq'' hp (isAffineMorphism_pullback_comp ha
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hs))) x

namespace MainEquivalence

variable {S E : Prestack k} {q : E ⟶ Prestack.prod S (schemeDeRham X)}

/-- **Sections near all finite subsets are affine.** -/
theorem isAffineMorphism_ranSectionsBase (hq : leftFibrations (Prestack.Hom.points q))
    (ha : IsAffineMorphism (Prestack.Hom.points q)) :
    IsAffineMorphism (Prestack.Hom.points (ranSectionsBase X q hq)) := by
  have := quasicategory_points (Prestack.prod S (schemeDeRham X))
  exact isAffineMorphism_relativeSections_of_finiteSubsets
    (leftFibrations_comp_proj (Prestack.prod.snd S _)) (isPullback_prodSnd S _) hq
    (ha.of_isPullback_over hq (Prestack.prod S _).property
      (leftFibrations_comp_proj (incidenceTimes X S)) (IsPullback.of_hasPullback _ _))

end MainEquivalence

end
