import Canon.Lemmas.CategoryTheory.StrictInverse
import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.BaseChangeHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.CommonReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.SheafReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.TupleColours

/-!
# Representations read as tuples of sheaves

The quasi-coherent sheaves on the spaces of maps from the neighbourhoods of tuples of points to a
prestack `W`, for colours with labels, are read as tuples of sheaves on the prestack spread over the
tuples with these labels.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.representationReading`: the readings.
* `SatakeTheory.CoarseFunctor.toColours_comp_sheafColour`: the colours of sheaves.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne
open DerivedGeometry.Prestack (qcohMonoidal)
open LanglandsTheory.RanTuples (Labels wholeObj)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {m n : ℕ}

/-- The points over the operations are natural in the labels. -/
theorem relabel_commonPoints (φ : Fin (m + 1) → Fin (n + 1)) :
    nerveMap (InfinityCat.Operation.along (CommonLabels.relabel φ)
        (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd)) ▷ _ ≫
        commonPoints X W n =
      _ ◁ Prestack.dgPointsMap (spreadDiagonal X W fun i : Labels m => ULift.up (φ i.down)) ≫
        commonPoints X W m := by
  let A := nerveMap (CommonLabels.toOperation.{u} m)
  have h : nerveMap (InfinityCat.Operation.along (CommonLabels.relabel φ)
        (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd)) ≫
      nerveMap (CommonLabels.toOperation n) = A ≫ nerveMap (LabelledOperation.relabel φ) := rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ LabelledOperation.points n X W)
    ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ _) h).trans
      (comp_whiskerRight A _ _)))).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (A ▷ _ ≫ ·)
    (LabelledOperation.points_relabel X W φ)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ LabelledOperation.points m X W)
    (whisker_exchange A _).symm).trans (Category.assoc _ _ _))

/-- Representations over colours with labels, at other labels. -/
def relabelTuples (φ : Fin (m + 1) → Fin (n + 1)) :
    pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (m + 1))))
        (representationFamily.proj X W) ⟶
      pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
        (representationFamily.proj X W) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (CommonLabels.relabel φ)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- **Readings are natural in the labels.** -/
theorem relabel_readTuples (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelTuples X W φ ≫ readTuples X W n =
      readTuples X W m ≫ constantFamily.pullback (spreadAlgebras X W m) (moduleFamilyProj k)
        (Prestack.dgPointsMap (spreadDiagonal X W fun i : Labels m => ULift.up (φ i.down)))
          (Prestack.dgPointsMap_algebra _) :=
  familyReading_square _ _ (CommonLabels.relabel φ) _ _ _ _ (relabel_commonPoints X W φ)

variable [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- It keeps coCartesian edges. -/
theorem isCoCartesianEdge_readTuples {e : (pullback (nerveMap (CommonLabels.forget.{u + 1}
      (Fin (n + 1)))) (representationFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst _ _) e) :
    IsCoCartesianEdge (constantFamily.proj _ _) ((readTuples X W n).app _ e) :=
  isCoCartesianEdge_familyReading _ _ _ (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_representationPoints X W)
    (Prestack.leftFibrations_dgPointsAlgebra _) (isCoCartesianFamily_moduleFamilyProj k).1
    (hasPartitionExtensions_moduleFamilyProj k) he

variable (n) in
/-- Tuples of sheaves on the prestack spread over the tuples with `n + 1` labels, by their
values. -/
abbrev pointwiseTuples : SymmetricMonoidalInfinityCategory.{u + 1} :=
  constantMonoidal (Prestack.leftFibrations_dgPointsAlgebra (spreadPrestack X W (Labels.{u} n)))
    hm.1 (hasPartitionExtensions_moduleFamilyProj k)

/-- Pullback of tuples along a map of labels. -/
def pullTuples (φ : Fin (m + 1) → Fin (n + 1)) :
    OperatorMap (homotopyIndex (pointwiseTuples X W m hm).proj)
      (homotopyIndex (pointwiseTuples X W n hm).proj) :=
  homotopyMap (C := pointwiseTuples X W m hm) (D := pointwiseTuples X W n hm)
    (F := constantFamily.pullback (spreadAlgebras X W m) (moduleFamilyProj k)
      (Prestack.dgPointsMap (spreadDiagonal X W fun i : Labels m => ULift.up (φ i.down)))
        (Prestack.dgPointsMap_algebra _))
    ⟨rfl, fun _ => isCoCartesianEdge_constantPullback
      (Prestack.leftFibrations_dgPointsAlgebra _) (Prestack.leftFibrations_dgPointsAlgebra _) hm.1
        (hasPartitionExtensions_moduleFamilyProj k) _ _⟩

/-- The tuples of sections as values at points, naturally in the space. -/
def toPointwise : ∀ {Z : SSet.{u + 1}} (b : Z ⟶ DGAlgebra k),
    sectionsOn (moduleFamilyProj k) b ⟶ constantFamily b (moduleFamilyProj k) :=
  (exists_constantTuples hm.1 (hasPartitionExtensions_moduleFamilyProj k)).choose

/-- They keep tensor products. -/
theorem isSymMonFunctor_toPointwise (Y : Prestack k) : IsSymMonFunctor (Prestack.qcohProj Y)
    (constantFamily.proj (Prestack.dgPoints.algebra Y) (moduleFamilyProj k)) (toPointwise hm _) :=
  ⟨(exists_constantTuples hm.1 (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.1 _,
    (exists_constantTuples hm.1 (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.1 _
      (Prestack.leftFibrations_dgPointsAlgebra _)⟩

/-- **Tuples of sheaves** by their values. -/
def sheafTuplesPointwise (n : ℕ) :
    OperatorMap (sheafTuples hm X W n) (homotopyIndex (pointwiseTuples X W n hm).proj) :=
  homotopyMap (C := qcohMonoidal hm (spreadPrestack X W (Labels.{u} n)))
    (D := pointwiseTuples X W n hm) (isSymMonFunctor_toPointwise hm _)

/-- They are natural in the labels. -/
theorem sheafTuplesPointwise_pull (φ : Fin (m + 1) → Fin (n + 1)) :
    (sheafTuplesPointwise X W hm m).functor ⋙ (pullTuples X W hm φ).functor =
      (sheafTuples.relabel hm X W φ).functor ⋙ (sheafTuplesPointwise X W hm n).functor :=
  (mapHo_comp _ _).symm.trans ((congrArg mapHo
    (((exists_constantTuples hm.1 (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.1 _ _
      _ (Prestack.dgPointsMap_algebra _)).trans (congrArg (· ≫ toPointwise hm _)
        (LanglandsTheory.sectionsPullback_dgPointsMap _)))).trans (mapHo_comp _ _))

/-- Single sheaves are given by their values. -/
theorem bijective_sheafTuplesPointwise {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} :
    Function.Bijective fun f : A ⟶ B => (colourFunctor (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex (pointwiseTuples X W n hm))
        (sheafTuplesPointwise X W hm n)).map f := by
  have := isEquivalence_homotopyColours
    (Prestack.leftFibrations_dgPointsAlgebra (spreadPrestack X W (Labels.{u} n))) hm.1
    (hasPartitionExtensions_moduleFamilyProj k) (Prestack.isSymmetricMonoidal_qcohProj hm _)
    (isSymMonFunctor_toPointwise hm _) ((exists_constantTuples hm.1
      (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _)
  exact ⟨this.faithful.map_injective, this.full.map_surjective⟩

/-- Colours are the objects of the underlying infinity-category. -/
theorem exists_fromColours (C : SymmetricMonoidalInfinityCategory.{w}) :
    ∃ I, underlyingToColours C ⋙ I = 𝟭 _ ∧ I ⋙ underlyingToColours C = 𝟭 _ := by
  refine Functor.exists_strictInverse _ ⟨fun a b h => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    exact congrArg Truncated.HomotopyCategory.mk (Subtype.ext
      (congrArg (fun x : Colour (homotopyIndex C.proj) => x.1.as.as) h))
  · obtain ⟨a, ha⟩ := a
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    exact ⟨Truncated.HomotopyCategory.mk
      ⟨x, (vertex_mem_fibre_iff _ _ x).2 (nerveEquiv.injective ha)⟩, rfl⟩

/-- Sheaves on the spread prestack as the representations over a colour. -/
def sheafColour (n : ℕ) : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)) ⥤
    (indexFunctor (representationFamily.proj X W)).Fiber (wholeObj.{u} n) :=
  (exists_fromColours (qcohMonoidal hm _)).choose ⋙ mapHo (fromSpreadSheaves X W n) ⋙
    fibreToFiber (representationFamily.proj X W) (nerveEquiv.symm (wholeObj.{u} n))

instance : (sheafColour X W hm n).IsEquivalence := by
  have h := (exists_fromColours (qcohMonoidal hm (spreadPrestack X W (Labels.{u} n)))).choose_spec
  have h₁ : (exists_fromColours (qcohMonoidal hm
      (spreadPrestack X W (Labels.{u} n)))).choose.IsEquivalence :=
    (CategoryTheory.Equivalence.mk _ _ (eqToIso h.2.symm) (eqToIso h.1)).isEquivalence_functor
  have h₂ : (mapHo (fromSpreadSheaves X W n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_fromSpreadSheaves X W n)
  have := (isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (representationFamily X W) :=
    quasicategory_of_innerFibration (representationFamily.proj X W)
  have h₃ := isEquivalence_fibreToFiber (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} n))
  have h₄ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₂ h₃
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₄

/-- The colour of a sheaf, for sheaves in the homotopy category. -/
theorem toColours_comp_sheafColour (n : ℕ) :
    underlyingToColours (qcohMonoidal hm _) ⋙ sheafColour X W hm n ⋙
        Functor.Fiber.fiberInclusion =
      mapHo (fromSpreadSheaves X W n ≫ (fibre _ _).ι) :=
  (congrArg (· ⋙ mapHo (fromSpreadSheaves X W n) ⋙ fibreToFiber (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} n)) ⋙ Functor.Fiber.fiberInclusion)
      (exists_fromColours (qcohMonoidal hm _)).choose_spec.1).trans (mapHo_comp _ _).symm

omit [SSet.Quasicategory (DGAlgebra k)] in
/-- Readings on homotopy categories are natural in the labels. -/
theorem relabelObjects_read (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelObjects (P := indexFunctor (representationFamily.proj X W)) φ ⋙
        baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
          mapHo (readTuples X W n) =
      (baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
        mapHo (readTuples X W m)) ⋙ mapHo (constantFamily.pullback (spreadAlgebras X W m)
          (moduleFamilyProj k) (Prestack.dgPointsMap (spreadDiagonal X W fun i : Labels m =>
            ULift.up (φ i.down))) (Prestack.dgPointsMap_algebra _)) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have h : relabelObjects φ ⋙ baseChangeHo _ hr =
      baseChangeHo _ hr ⋙ mapHo (relabelTuples X W φ) := by
    refine comp_baseChangeHo _ hr ?_ ?_
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·)
        ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
          (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap _ _)))).symm
      exact congrArg (· ⋙ CommonLabels.relabel φ) (baseChangeHo_comp_index _ hr).symm
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·) ((mapHo_comp _ _).symm.trans
        (congrArg mapHo (pullback.lift_snd _ _ _)))).symm
      exact (baseChangeHo_comp_mapHo _ hr).symm
  rw [← Functor.assoc, h, Functor.assoc, ← mapHo_comp, relabel_readTuples, mapHo_comp]
  rfl

omit [SSet.Quasicategory (DGAlgebra k)] in
variable (n) in
/-- Sheaves as representations over the colour with its own labels. -/
theorem exists_spreadSection :
    ∃ s : (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
        pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
          (representationFamily.proj X W),
      s ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (CommonLabels.whole n)) ∧
      s ≫ pullback.snd _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι ∧
      s ≫ readTuples X W n =
        constantFamily.ofSections (spreadAlgebras X W n) (moduleFamilyProj k) := by
  let v : nerve (CommonLabels.{u + 1} (Fin (n + 1))) _⦋0⦌ := nerveEquiv.symm (CommonLabels.whole n)
  have hs : SSet.const v ≫ nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))) =
      (fromSpreadSheaves X W n ≫ (fibre _ _).ι) ≫ representationFamily.proj X W := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let ρ := nerveEquiv.symm (InfinityCat.Operation.identity (π := CommonLabels.forget.{u + 1}
    (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd) (CommonLabels.whole n) (0 : Fin 1))
  let z : (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      colourPoints X W n := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (SSet.const ρ) (𝟙 _) ≫ commonPoints X W n) (by
      refine (SSet.comp_const _ _).trans (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (commonPoints_toOperation X W n)).trans ((lift_fst_assoc _ _ _).trans
          (SSet.const_comp _ _)))).trans ?_).symm
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hz : z ≫ colourPoints.toDgPoints X W n = 𝟙 _ := LabelledOperation.points_whole X W (by
    refine (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ LabelledOperation.points n X W) ((lift_whiskerRight _ _ _).trans
        (congrArg (lift · _) ((SSet.const_comp _ _).trans ?_)))))
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
  let s := pullback.lift (SSet.const v) _ hs
  have hs₂ : s ≫ pullback.snd _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι :=
    pullback.lift_snd _ _ _
  refine ⟨s, pullback.lift_fst _ _ _, hs₂, ?_⟩
  have hl : fromSpreadSheaves X W n ≫ (fibre _ _).ι = correspondenceFamily.ofSections
      (X := wholeObj.{u} n) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ _
      (moduleFamilyProj k) _ (colourPoints.toDgPoints X W n)
      (colourPoints.toDgPoints_algebra X W n) :=
    Subcomplex.lift_ι _ (correspondenceFamily.range_ofSections_le _ _ _ _ _ _ _)
  refine (ofSections_familyReading (commonPoints_toOperation X W n) (commonPoints_algebra X W n)
    (d := CommonLabels.whole n) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (colourPoints.toDgPoints_algebra X W n) (f := 𝟙 _) (Category.id_comp _) (z := z)
    (pullback.lift_snd _ _ _) hz (s := s) (pullback.lift_fst _ _ _) (hs₂.trans hl)).trans ?_
  refine (congrArg (· ≫ constantFamily.ofSections _ _) ((cancel_mono (Subcomplex.ι _)).1
    ((underlyingMap_ι _ _).trans ?_))).trans (Category.id_comp _)
  rw [sectionsPullback_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The reading of the colour of a sheaf** is the sheaf. -/
theorem sheafColour_read (n : ℕ) :
    BaseChange.lift (CommonLabels.forget _) (indexFunctor (representationFamily.proj X W))
        ((Functor.const _).obj (CommonLabels.whole n))
          (sheafColour X W hm n ⋙ Functor.Fiber.fiberInclusion)
            (fun f => ((sheafColour X W hm n).map f).2) ⋙
        baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
          mapHo (readTuples X W n) =
      Functor.Fiber.fiberInclusion ⋙ (sheafTuplesPointwise X W hm n).functor := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_spreadSection X W n
  obtain ⟨I, -, hI⟩ := exists_fromColours (qcohMonoidal hm (spreadPrestack X W (Labels.{u} n)))
  let L := underlyingToColours (qcohMonoidal hm (spreadPrestack X W (Labels.{u} n)))
  let F := BaseChange.lift (CommonLabels.forget _) (indexFunctor (representationFamily.proj X W))
    ((Functor.const _).obj (CommonLabels.whole n))
      (sheafColour X W hm n ⋙ Functor.Fiber.fiberInclusion)
        (fun f => ((sheafColour X W hm n).map f).2)
  have hF : (L ⋙ F) ⋙ baseChangeHo _ (isCoCartesianFibration_representationFamily X W) =
      mapHo s := by
    refine comp_baseChangeHo _ _ ?_ ?_
    · exact ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor h₁).trans
        (indexFunctor_const _))).symm
    · exact (toColours_comp_sheafColour X W hm n).trans ((congrArg mapHo h₂).symm.trans
        (mapHo_comp _ _))
  have key : L ⋙ F ⋙ baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
      mapHo (readTuples X W n) =
        L ⋙ Functor.Fiber.fiberInclusion ⋙ (sheafTuplesPointwise X W hm n).functor := by
    refine (congrArg (· ⋙ mapHo (readTuples X W n)) hF).trans ((mapHo_comp _ _).symm.trans ?_)
    exact (congrArg mapHo (h₃.trans ((exists_constantTuples hm.1
      (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _).symm)).trans
        (mapHo_comp _ _)
  exact (congrArg (· ⋙ F ⋙ baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
    mapHo (readTuples X W n)) hI).symm.trans ((congrArg (I ⋙ ·) key).trans
      (congrArg (· ⋙ Functor.Fiber.fiberInclusion ⋙ (sheafTuplesPointwise X W hm n).functor) hI))

/-- **Representations over colours with labels are read as tuples of sheaves.** -/
def representationReading : SheafReading hm X W (indexFunctor (representationFamily.proj X W))
    (fun n => homotopyIndex (pointwiseTuples X W n hm).proj) where
  exists_lift f a h := by
    subst h
    have hr := isCoCartesianFibration_representationFamily X W
    have := hr.1
    have := quasicategory_of_innerFibration (representationFamily.proj X W)
    exact hr.exists_isStronglyCocartesian a f
  read n := baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
    mapHo (readTuples X W n)
  read_comp n := by
    refine (congrArg (baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙ ·)
      (SegalFibration.mapHo_comp_indexFunctor _ _)).trans ?_
    refine (congrArg (baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙ ·)
      (indexFunctor_comp_nerveMap (CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd)
        (pullback.fst _ _))).trans ?_
    exact congrArg (· ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd)
      (baseChangeHo_comp_index _ _)
  isUniversalArrow_read f hf := isUniversalArrow_baseChangeHo
    (isCoCartesianFibration_representationFamily X W) (C := pointwiseTuples X W _ hm)
      (fun _ => isCoCartesianEdge_readTuples X W) hf
  pull φ := pullTuples X W hm φ
  relabel_read φ := relabelObjects_read X W φ
  isOperatorCategory n := isOperatorCategory_homotopyIndex _
  sheaf n := sheafTuplesPointwise X W hm n
  sheaf_pull φ := sheafTuplesPointwise_pull X W hm φ
  bijective_sheaf := bijective_sheafTuplesPointwise X W hm
  colour n := sheafColour X W hm n ⋙ Functor.Fiber.fiberInclusion
  isHomLift_colour f := ((sheafColour X W hm _).map f).2
  colour_read n := sheafColour_read X W hm n
  existsUnique {n A B φ} h :=
    let ψ : (sheafColour X W hm n).obj A ⟶ (sheafColour X W hm n).obj B := ⟨φ, h⟩
    have e := congrArg Subtype.val ((sheafColour X W hm n).map_preimage ψ)
    ⟨(sheafColour X W hm n).preimage ψ, e, fun f hf => (sheafColour X W hm n).map_injective
      (Subtype.ext (hf.trans e.symm))⟩
  exists_iso {n T} h :=
    let i := (sheafColour X W hm n).objObjPreimageIso ⟨T, h⟩
    ⟨_, Functor.Fiber.fiberInclusion.mapIso i.symm, i.inv.2⟩

end SatakeTheory.CoarseFunctor

end
