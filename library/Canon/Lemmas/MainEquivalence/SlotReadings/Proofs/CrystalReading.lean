import Canon.Lemmas.MainEquivalence.Families.SelectedReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.CommonReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSections
import Canon.Lemmas.SatakeTheory.ModuleFibre.BaseActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.CrystalPoints
import Canon.Lemmas.SatakeTheory.Unique.Linear.TupleFamily

/-!
# Crystals over the base colour

Sheaves on tuples of points of a curve, over colours with n + 1 labels, are read as tuples of
crystals on the power of the curve.  The colour with one cluster over the base has labels of its own:
the crystals over it are the crystals on the power of the curve, and they are read as themselves.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_crystalFibre`: the crystals over the base colour.
* `SatakeTheory.MainEquivalence.exists_crystalSection`: their readings.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry InfinityCat.Operators
  LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)

/-- A tuple of points of the curve, at the operations between colours with labels. -/
def crystalPoints : nerve (InfinityCat.Operation (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙
      FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      pullback (operationTuples.toAlgebras X) (toAnimated k) :=
  pullback.lift ((nerveMap (CommonLabels.toOperation n) ⊗ₘ Prestack.dgPoints.point _) ≫
      LabelledOperation.tuples n X) (snd _ _ ≫ Prestack.dgPoints.algebra _) (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) (LabelledOperation.tuples_hom n X)).trans
        (tensorHom_snd _ _)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_snd _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (snd _ _ ≫ ·) (Prestack.isPullback_dgPoints (tuplesDeRham X (Labels n))).w)

theorem crystalPoints_toOperation :
    crystalPoints X n ≫ pullback.fst _ _ ≫ operationTuples.toOperation X =
      fst _ _ ≫ nerveMap (InfinityCat.Operation.along _ FactorisationOperad.toFinPtd) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fst _ _) (LabelledOperation.tuples_hom n X)).trans
      (tensorHom_fst _ _)))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_fst _ _)).trans
    (Category.assoc _ _ _))

theorem crystalPoints_algebra : crystalPoints X n ≫ pullback.snd _ _ =
    snd _ _ ≫ Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)) :=
  pullback.lift_snd _ _ _

variable [CharZero k]

/-- **Sheaves on tuples over colours with labels** as tuples of crystals on a power. -/
def readCrystals : pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
    (tupleFamily.proj X) ⟶ constantFamily
      (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n))) (moduleFamilyProj k) :=
  familyReading (moduleFamilyProj k) (crystalPoints X n) (crystalPoints_toOperation X n)
    (crystalPoints_algebra X n)

theorem isCoCartesianEdge_readCrystals {e : (pullback (nerveMap (CommonLabels.forget.{u + 1}
      (Fin (n + 1)))) (tupleFamily.proj X)) _⦋1⦌} (he : IsCoCartesianEdge (pullback.fst _ _) e) :
    IsCoCartesianEdge (constantFamily.proj _ _) ((readCrystals X n).app _ e) :=
  have := quasicategory_dgAlgebra k
  isCoCartesianEdge_familyReading _ _ _ (leftFibrations_tuplePoints X)
    (liftsAlongOutputs_tuplePoints X) (Prestack.leftFibrations_dgPointsAlgebra _)
    (isCoCartesianFamily_moduleFamilyProj k).1 (hasPartitionExtensions_moduleFamilyProj k) he

variable (b : Bool)

omit [CharZero k] in
/-- The tuples over the identity of a colour with one cluster are the tuples of points. -/
instance isIso_toDGPoints : IsIso (colourTuplePoints.toDGPoints X n b) := by
  let P := tuplesDeRham X (ULift.{u} (Fin (n + 1)))
  let r := colourTuplePoints.toDGPoints X n b
  let A := Prestack.dgPoints.algebra P
  let y : (Prestack.dgPoints P : SSet.{u + 1}) ⟶ P.points := (Prestack.dgPoints P).ι ≫ fst _ _
  have hy : y ≫ P.proj = A ≫ toAnimated k := (Prestack.isPullback_dgPoints P).w
  have hp := isPullback_oneColourTuples X n b
  have hr : r ≫ y = colourTuplePoints.toTuples X n b := dgPointFamily_points _ _ _
  have hrA : r ≫ A = colourTuplePoints.toDGAlgebra X n b :=
    colourTuplePoints.toDGPoints_algebra X n b
  have ho : oneColourTuples X n b ≫ operationTuples.toOperation X =
      SSet.const (nerveEquiv.symm (oneOperation n b)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hp.w).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (SSet.comp_const _ _))))
  have ha : oneColourTuples X n b ≫ operationTuples.toAlgebras X = P.proj :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hp.w).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (Category.comp_id _))))
  let f := y ≫ oneColourTuples X n b
  have hfo : f ≫ operationTuples.toOperation X = SSet.const (nerveEquiv.symm (oneOperation n b)) :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) ho).trans (SSet.comp_const _ _))
  have hfa : f ≫ operationTuples.toAlgebras X = A ≫ toAnimated k :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) ha).trans hy)
  let s : (Prestack.dgPoints P : SSet.{u + 1}) ⟶ colourTuplePoints X n b :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.lift f A hfa)
      ((SSet.comp_const _ _).trans (hfo.symm.trans (pullback.lift_fst_assoc _ _ _ _).symm))
  have hs : s ≫ pullback.snd _ _ = pullback.lift f A hfa := pullback.lift_snd _ _ _
  have hs₁ : s ≫ pullback.snd _ _ ≫ pullback.fst _ _ = f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (pullback.lift_fst _ _ _))
  have hs₂ : s ≫ colourTuplePoints.toDGAlgebra X n b = A :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (pullback.lift_snd _ _ _))
  have hrf : r ≫ f = pullback.snd _ _ ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ oneColourTuples X n b) hr).trans
      (colourTuplePoints.toTuples_oneColourTuples X n b))
  have hA : (s ≫ r) ≫ A = 𝟙 _ ≫ A :=
    (Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) hrA).trans (hs₂.trans (Category.id_comp A).symm))
  refine ⟨s, pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_,
      dgPoints_hom_ext (hp.hom_ext ?_ ?_) hA⟩
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hs).trans (pullback.hom_ext ?_ ?_))
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (pullback.lift_fst _ _ _)).trans hrf)
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (pullback.lift_snd _ _ _)).trans hrA)
  · refine (congrArg (· ≫ oneColourTuples X n b) ((Category.assoc _ _ _).trans
      (congrArg (s ≫ ·) hr))).trans ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
        (colourTuplePoints.toTuples_oneColourTuples X n b)).trans (hs₁.trans ?_)))
    exact congrArg (· ≫ oneColourTuples X n b) (Category.id_comp y).symm
  · refine (Category.assoc _ y _).trans ((congrArg ((s ≫ r) ≫ ·) hy).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toAnimated k) hA).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) hy.symm).trans
      (Category.assoc _ y _).symm)

/-- Crystals on tuples of points of the curve, as the fibre over a colour. -/
def crystalFibre : (Prestack.QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre (tupleFamily.proj X) (nerveEquiv.symm (oneColour.{u} n b)) :=
  correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd) (X := oneColour.{u} n b)
    (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ _ (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))
    (colourTuplePoints.toDGPoints X n b) (colourTuplePoints.toDGPoints_algebra X n b)

theorem crystalFibre_ι : crystalFibre X n b ≫ (fibre _ _).ι = crystalObjects X n b :=
  Subcomplex.lift_ι _ (correspondenceFamily.range_ofSections_le _ _ _ _ _ _ _)

/-- **They are equivalent to it.** -/
theorem isEquivalence_crystalFibre : IsEquivalence (crystalFibre X n b) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := (isCoCartesianFibration_tupleFamily X).1
  have : Quasicategory (LanglandsSpectral.tupleFibre
      (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫ operationTuples.toOperation X)
      (pullback.snd (operationTuples.toAlgebras X) (toAnimated k))
      (moduleFamilyProj k) (ComposableArrows.mk₀ (oneColour.{u} n b))) :=
    InfinityCat.quasicategory_fibre (tupleFamily.proj X) (nerveEquiv.symm (oneColour.{u} n b))
  exact LanglandsTheory.LevelFibre.isEquivalence_sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := oneColour.{u} n b) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    _ _ _ _ _ (colourTuplePoints.toDGPoints_algebra X n b)
    (isCoCartesianFamily_moduleFamilyProj k).1
    (@MarkedPair.descends_of_isIso _ _ _ _ _ _ (isCoCartesianFamily_moduleFamilyProj k).1.1 _
      (isIso_toDGPoints X n b))

/-- The base colour with one cluster and its own labels. -/
@[simps]
def baseWhole (n : ℕ) : CommonLabels.{u + 1} (Fin (n + 1)) where
  colours := baseColour n
  cluster _ _ _ := trivial
  mark _ i := i

/-- The identity operation of the base colour, with its own labels. -/
abbrev baseIdentity : LabelledOperation.{u} n :=
  ⟨oneOperation n false, id, fun _ _ => trivial⟩

omit [CharZero k] in
/-- At the identity operation of the base colour the tuples are those of the power. -/
theorem tuples_baseIdentity :
    lift (SSet.const (nerveEquiv.symm (baseIdentity.{u} n))) (𝟙 _) ≫ LabelledOperation.tuples n X =
      oneColourTuples X n false := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (LabelledOperation.tuples_hom n X)).trans (Eq.trans ?_
        (isPullback_oneColourTuples X n false).w.symm))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
      rfl
    · simp
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (LabelledOperation.tuples_chains n X)).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    rfl

/-- **Crystals over the base colour with its own labels** are read as themselves. -/
theorem exists_crystalSection :
    ∃ s : (Prestack.QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
        pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1)))) (tupleFamily.proj X),
      s ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (baseWhole n)) ∧
      s ≫ pullback.snd _ _ = crystalFibre X n false ≫ (fibre _ _).ι ∧
      s ≫ readCrystals X n = constantFamily.ofSections (Prestack.dgPoints.algebra
        (tuplesDeRham X (Labels.{u} n))) (moduleFamilyProj k) := by
  let v : nerve (CommonLabels.{u + 1} (Fin (n + 1))) _⦋0⦌ := nerveEquiv.symm (baseWhole n)
  have hs : SSet.const v ≫ nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))) =
      (crystalFibre X n false ≫ (fibre _ _).ι) ≫ tupleFamily.proj X := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let P := tuplesDeRham X (Labels.{u} n)
  let y := Prestack.dgPoints.point P
  let A := Prestack.dgPoints.algebra P
  let r := colourTuplePoints.toDGPoints X n false
  let ρ := nerveEquiv.symm (InfinityCat.Operation.identity (π := CommonLabels.forget.{u + 1}
    (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd) (baseWhole n) (0 : Fin 1))
  let z : (Prestack.dgPoints P : SSet.{u + 1}) ⟶ colourTuplePoints X n false :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (lift (SSet.const ρ) (𝟙 _) ≫ crystalPoints X n) (by
      refine (SSet.comp_const _ _).trans (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (crystalPoints_toOperation X n)).trans ((lift_fst_assoc _ _ _).trans
          (SSet.const_comp _ _)))).trans ?_).symm
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hz₀ : z ≫ pullback.snd _ _ = lift (SSet.const ρ) (𝟙 _) ≫ crystalPoints X n :=
    pullback.lift_snd _ _ _
  have hr : r ≫ y = colourTuplePoints.toTuples X n false := dgPointFamily_points _ _ _
  have hrA : r ≫ A = colourTuplePoints.toDGAlgebra X n false :=
    colourTuplePoints.toDGPoints_algebra X n false
  have hzA : (z ≫ r) ≫ A = 𝟙 _ ≫ A :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) hrA).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd _ _) hz₀).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (crystalPoints_algebra X n)).trans (lift_snd_assoc _ _ _))))))
  have hp := isPullback_oneColourTuples X n false
  have hz₁ : lift (SSet.const ρ) (𝟙 _) ≫ (nerveMap (CommonLabels.toOperation n) ⊗ₘ y) =
      y ≫ lift (SSet.const (nerveEquiv.symm (baseIdentity n))) (𝟙 _) := by
    refine (lift_map _ _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
    refine congrArg₂ lift ((SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.comp_const _ _).symm))
      ((Category.id_comp y).trans (Category.comp_id y).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hz : z ≫ r = 𝟙 _ := by
    refine dgPoints_hom_ext (hp.hom_ext ?_ ?_) hzA
    · refine (congrArg (· ≫ oneColourTuples X n false) ((Category.assoc _ _ _).trans
        (congrArg (z ≫ ·) hr))).trans ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
          (colourTuplePoints.toTuples_oneColourTuples X n false)).trans ?_))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) hz₀).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ LabelledOperation.tuples n X)
        hz₁).trans ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
          (tuples_baseIdentity X n)).trans ?_)))
      exact congrArg (· ≫ oneColourTuples X n false) (Category.id_comp y).symm
    · have hy : y ≫ P.proj = A ≫ toAnimated k := (Prestack.isPullback_dgPoints P).w
      refine (Category.assoc _ y _).trans ((congrArg ((z ≫ r) ≫ ·) hy).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toAnimated k) hzA).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) hy.symm).trans
        (Category.assoc _ y _).symm)
  let s := pullback.lift (SSet.const v) _ hs
  have hs₂ : s ≫ pullback.snd _ _ = crystalFibre X n false ≫ (fibre _ _).ι :=
    pullback.lift_snd _ _ _
  refine ⟨s, pullback.lift_fst _ _ _, hs₂, ?_⟩
  refine (ofSections_familyReading (crystalPoints_toOperation X n) (crystalPoints_algebra X n)
    (d := baseWhole n) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (colourTuplePoints.toDGPoints_algebra X n false) (f := 𝟙 _) (Category.id_comp _) (z := z)
    (pullback.lift_snd _ _ _) hz (s := s) (pullback.lift_fst _ _ _)
      (hs₂.trans (crystalFibre_ι X n false))).trans ?_
  refine (congrArg (· ≫ constantFamily.ofSections _ _) ((cancel_mono (Subcomplex.ι _)).1
    ((underlyingMap_ι _ _).trans ?_))).trans (Category.id_comp _)
  rw [sectionsPullback_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end SatakeTheory.MainEquivalence
