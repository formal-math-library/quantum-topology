import Canon.Lemmas.MainEquivalence.DegreeParts.SpreadsMap
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LiftsAreSections
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RanSectionsAffine

/-!
# Composition with an affine map near points of a curve

Let `f : W ⟶ W'` be an affine left fibration of prestacks.  Composition with `f` is an affine left
fibration from the maps to `W` near tuples, or finite subsets, of points of a smooth curve to those
to `W'`.

## Main results

* `MainEquivalence.isAffineMorphism_spreadMap`, `MainEquivalence.isAffineMorphism_ranSpreadMap`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry
open LanglandsStatement LanglandsSpectral InfinityCat.mappingFibration
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

namespace MainEquivalence

/-- The base change of a map over the base is a base change of the map. -/
theorem isPullback_baseChange {S S' : SSet.{u}} (s : S' ⟶ S) {W V : Over S} (f : W ⟶ V) :
    IsPullback (pullback.fst W.hom s) ((Over.pullback s).map f).left f.left
      (pullback.fst V.hom s) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback V.hom s)
  rw [Over.w f]
  exact (congrArg (fun m ↦ IsPullback _ m _ _) (pullback.lift_snd _ _ _)).mpr
    (IsPullback.of_hasPullback W.hom s)

/-- Composition with an affine map is affine when sections over the source are. -/
theorem isAffineMorphism_postcomp {k : Type u} [CommRing k] {T W W' : Prestack k} {f : W ⟶ W'}
    (hf : leftFibrations (Prestack.Hom.points f)) (ha : IsAffineMorphism (Prestack.Hom.points f))
    {N : Over T.points} (hN : leftFibrations N.hom)
    (H : ∀ {K Γ Y P : SSet.{u + 1}} [Quasicategory Y] {t : K ⟶ T.points},
      leftFibrations (t ≫ T.proj) → ∀ {h : Γ ⟶ N.left} {z : Γ ⟶ K}, IsPullback h z N.hom t →
        ∀ {g : Γ ⟶ Y} {p : P ⟶ Y}, leftFibrations p → IsAffineMorphism (pullback.snd p g) →
          IsAffineMorphism (relativeSections z g p).hom) :
    IsAffineMorphism (mappingFibration.postcomp N ((Over.pullback T.proj).map f.hom)).left := by
  let V := (Over.pullback T.proj).obj W'.obj
  let F : (Over.pullback T.proj).obj W.obj ⟶ V := (Over.pullback T.proj).map f.hom
  let M := mappingFibration N V
  have hF := isPullback_baseChange T.proj f.hom
  have hFl : leftFibrations F.left :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hF hf
  have hU (U : Prestack k) : leftFibrations ((Over.pullback T.proj).obj U.obj).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ U.property
  have hM : leftFibrations M.hom := mappingFibration.leftFibrations_hom (hU W')
  have sq := IsPullback.of_hasPullback M.hom N.hom
  have : Quasicategory V.left := quasicategory_of_leftFibrations (hU W')
  have : Quasicategory M.left := quasicategory_of_leftFibrations hM
  have hg : (valueOfMaps (𝟙 M) sq.w ≫ pullback.fst W'.proj T.proj) ≫ W'.proj =
      (pullback.fst M.hom N.hom ≫ M.hom) ≫ T.proj := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    refine congrArg (· ≫ T.proj) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (evalMap_hom N V)).trans ?_))
    rw [pullback.lift_snd_assoc, pullback.condition]
  have hM' : leftFibrations (M.hom ≫ T.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hM T.property
  have hR := H hM' sq.flip hFl (ha.of_isPullback_over hf W'.property (hg ▸
    (congrArg (fun m ↦ leftFibrations m) (Category.assoc _ _ _)).mpr
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
        (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hN) hM'))
    ((IsPullback.of_hasPullback F.left (valueOfMaps (𝟙 M) sq.w)).paste_horiz hF))
  obtain ⟨x, hx⟩ := exists_isEquivalenceOver_lifts (𝟙 M) (IsPullback.of_id_fst (f :=
    (mappingFibration.postcomp N F).left)) sq (hU W) (hU W') hFl hM
  have : Quasicategory (mappingFibration N ((Over.pullback T.proj).obj W.obj)).left :=
    quasicategory_of_leftFibrations (mappingFibration.leftFibrations_hom (hU W))
  have : Quasicategory (relativeSections (pullback.fst M.hom N.hom)
      (valueOfMaps (𝟙 M) sq.w) F.left).left :=
    quasicategory_of_leftFibrations (relativeSections.leftFibrations_hom (K := M.left) hFl)
  have h := (isAffineMorphism_of_isEquivalence hx.isEquivalence).comp hR
  rwa [hx.1] at h

section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k}
  {f : W ⟶ W'} (hf : leftFibrations (Prestack.Hom.points f))

include hf

/-- Composition with a left fibration is a left fibration near tuples of points. -/
theorem leftFibrations_spreadMap (ι : Type u) :
    leftFibrations (Prestack.Hom.points (spreadMap X f ι)) :=
  leftFibrations_postcomp (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_baseChange _ f.hom) hf)

/-- Composition with a left fibration is a left fibration near finite subsets. -/
theorem leftFibrations_ranSpreadMap : leftFibrations (Prestack.Hom.points (ranSpreadMap X f)) :=
  leftFibrations_postcomp (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_baseChange _ f.hom) hf)

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {W W' : Prestack k} {f : W ⟶ W'}
  (hf : leftFibrations (Prestack.Hom.points f)) (ha : IsAffineMorphism (Prestack.Hom.points f))

include hf ha

/-- **Composition with an affine map is affine** near tuples of points. -/
theorem isAffineMorphism_spreadMap (ι : Type u) [Finite ι] [Nonempty ι] :
    IsAffineMorphism (Prestack.Hom.points (spreadMap X f ι)) :=
  isAffineMorphism_postcomp hf ha (isDiscreteLeftFibration_incidenceDeRham X ι).leftFibrations
    isAffineMorphism_relativeSections_of_tuples

/-- **Composition with an affine map is affine** near finite subsets. -/
theorem isAffineMorphism_ranSpreadMap : IsAffineMorphism (Prestack.Hom.points (ranSpreadMap X f)) :=
  isAffineMorphism_postcomp hf ha (isDiscreteLeftFibration_familyMap X _).leftFibrations
    isAffineMorphism_relativeSections_of_finiteSubsets

end MainEquivalence

end
