import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemReading
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.PointTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.KeptEdges

/-!
# The spectral family read as tuples of sheaves

The sheaves on the spectral spaces of operators of Hecke actions with labels are read as tuples of
sheaves on the local systems with points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.spectralReading`: the readings.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (qcohMonoidal)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.SpectralFibration (isCoCartesianFibration_spectralFamily)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) {m n : ℕ}

/-- Readings on homotopy categories are natural in the labels. -/
theorem relabelActions_read [CharZero k] (φ : Fin m → Fin n) :
    relabelActions (indexFunctor (spectralFamily.proj X W)) φ ⋙
        baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ mapHo (bothReadings x₀ W n) =
      (baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ mapHo (bothReadings x₀ W m)) ⋙
        mapHo (constantFamily.pullback (systemAlgebras X W m) (moduleFamilyProj k)
          (relabelSystems X W φ) (Prestack.dgPointsMap_algebra _)) := by
  have hr := isCoCartesianFibration_spectralFamily X W
  have h : relabelActions (indexFunctor (spectralFamily.proj X W)) φ ⋙ baseChangeHo _ hr =
      baseChangeHo _ hr ⋙ mapHo (relabelLevels φ W) := by
    refine comp_baseChangeHo _ hr ?_ ?_
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·)
        ((mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
          (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap _ _)))).symm
      exact congrArg (· ⋙ relabelBoth.{u + 1} φ) (baseChangeHo_comp_index (bothSlots m) hr).symm
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·) ((mapHo_comp _ _).symm.trans
        (congrArg mapHo (pullback.lift_snd _ _ _)))).symm
      exact (baseChangeHo_comp_mapHo _ hr).symm
  rw [← Functor.assoc, h, Functor.assoc, ← mapHo_comp, relabelLevels_bothReadings, mapHo_comp]
  rfl

/-- Objects at one level, on homotopy categories. -/
theorem levelObjects_comp [CharZero k] (i : Fin 2) (n : ℕ) :
    levelObjects (indexFunctor (spectralFamily.proj X W)) i n ⋙
        baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) =
      baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙
        mapHo (atLevel (forget.{u + 1} (Fin n)) _ _ (moduleFamilyProj k) i) := by
  have hr := isCoCartesianFibration_spectralFamily X W
  refine comp_baseChangeHo _ hr ?_ ?_
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·)
      ((mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
        (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap _ _)))).symm
    exact congrArg (· ⋙ Prod.sectR i (CommonSlots.{u + 1} (Fin n)))
      (baseChangeHo_comp_index (forget (Fin n)) hr).symm
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·) ((mapHo_comp _ _).symm.trans
      (congrArg mapHo (pullback.lift_snd _ _ _)))).symm
    exact (baseChangeHo_comp_mapHo _ hr).symm

/-- The sheaves at the colours, on homotopy categories. -/
theorem keepsLifts_keepColours [CharZero k] : KeepsLifts (indexFunctor (spectralFamily.proj X W))
    (indexFunctor (representationFamily.proj X W)) algebraPart
      (mapHo (spectralFamily.keepColours X W)) := by
  have hB := isCoCartesianFibration_spectralFamily X W
  have hR := isCoCartesianFibration_representationFamily X W
  have := hB.1
  have := hR.1
  have := quasicategory_of_innerFibration (spectralFamily.proj X W)
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  exact keepsLifts_mapHo hB (spectralFamily.keepColours_proj X W)
    fun {e} he => isCoCartesianEdge_spectralFamily_keepColours X W e he

/-- The colours of objects with labels, on homotopy categories. -/
theorem colourObjects_comp [CharZero k] (n : ℕ) :
    colourObjects (keepsLifts_keepColours (X := X) W) (n + 1) ⋙
        baseChangeHo _ (isCoCartesianFibration_representationFamily X W) =
      baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ mapHo (slotColours X W n) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have hB := isCoCartesianFibration_spectralFamily X W
  refine comp_baseChangeHo _ hr ?_ ?_
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hB ⋙ ·)
      ((mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
        (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap _ _)))).symm
    exact congrArg (· ⋙ CommonSlots.colours.{u + 1} (ι := Fin (n + 1)))
      (baseChangeHo_comp_index (forget (Fin (n + 1))) hB).symm
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hB ⋙ ·) ((mapHo_comp _ _).symm.trans
      (congrArg mapHo (pullback.lift_snd _ _ _)))).symm
    rw [mapHo_comp]
    exact congrArg (· ⋙ mapHo (spectralFamily.keepColours X W)) (baseChangeHo_comp_mapHo _ hB).symm

/-- **The colours are read as the restrictions of their readings.** -/
theorem levelObjects_read [CharZero k] (n : ℕ) :
    levelObjects (indexFunctor (spectralFamily.proj X W)) 1 (n + 1) ⋙
        baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙
          mapHo (bothReadings x₀ W (n + 1)) =
      colourObjects (keepsLifts_keepColours (X := X) W) (n + 1) ⋙
        (baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
          mapHo (readTuples X W n)) ⋙ mapHo (constantFamily.pullback (spreadAlgebras X W n)
            (moduleFamilyProj k) (Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n)))
              (Prestack.dgPointsMap_algebra _)) := by
  refine (congrArg (· ⋙ mapHo (bothReadings x₀ W (n + 1))) (levelObjects_comp W 1 (n + 1))).trans
    (Eq.trans ?_ (congrArg (· ⋙ mapHo (readTuples X W n) ⋙ mapHo (constantFamily.pullback
      (spreadAlgebras X W n) (moduleFamilyProj k) (Prestack.dgPointsMap (restrictToTuple X W
        (Labels.{u} n))) (Prestack.dgPointsMap_algebra _))) (colourObjects_comp W n)).symm)
  have e : mapHo (atLevel (forget.{u + 1} (Fin (n + 1))) _ _ (moduleFamilyProj k) 1) ⋙
      mapHo (bothReadings x₀ W (n + 1)) = mapHo (slotColours X W n) ⋙ mapHo (readTuples X W n) ⋙
        mapHo (constantFamily.pullback (spreadAlgebras X W n) (moduleFamilyProj k)
          (Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n)))
            (Prestack.dgPointsMap_algebra _)) := by
    rw [← mapHo_comp, ← mapHo_comp]
    exact (mapHo_comp _ _).symm.trans (congrArg mapHo (atLevel_slotLevels x₀ W n))
  exact congrArg (baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ ·) e

/-- All positions are read by the slots. -/
theorem levelObjects_zero_read [CharZero k] (n : ℕ) :
    levelObjects (indexFunctor (spectralFamily.proj X W)) 0 n ⋙
        baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ mapHo (bothReadings x₀ W n) =
      baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ mapHo (slotReading x₀ W n) := by
  refine (congrArg (· ⋙ mapHo (bothReadings x₀ W n)) (levelObjects_comp W 0 n)).trans ?_
  have e : mapHo (atLevel (forget.{u + 1} (Fin n)) _ _ (moduleFamilyProj k) 0) ⋙
      mapHo (bothReadings x₀ W n) = mapHo (slotReading x₀ W n) :=
    (mapHo_comp _ _).symm.trans (congrArg mapHo (atLevel_zero (colourPositions (Fin n))
      (points x₀ W n) (points_toOperation x₀ W n) (points_algebra x₀ W n)))
  exact congrArg (baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ ·) e

section Module

variable [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

variable (X) in
/-- Sheaves on local systems with points as modules with labels. -/
def sheafModule (n : ℕ) : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n))) ⥤
    (indexFunctor (spectralFamily.proj X W)).Fiber (moduleObject.{u + 1} n) :=
  (exists_fromColours (qcohMonoidal hm _)).choose ⋙ mapHo (fromTupleSheaves X W n) ⋙
    fibreToFiber (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject.{u + 1} n))

instance : (sheafModule X W hm n).IsEquivalence := by
  have h := (exists_fromColours (qcohMonoidal hm
    (localSystemsWithTuples X W (ULift.{u} (Fin n))))).choose_spec
  have h₁ : (exists_fromColours (qcohMonoidal hm
      (localSystemsWithTuples X W (ULift.{u} (Fin n))))).choose.IsEquivalence :=
    (CategoryTheory.Equivalence.mk _ _ (eqToIso h.2.symm) (eqToIso h.1)).isEquivalence_functor
  have h₂ : (mapHo (fromTupleSheaves X W n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_fromTupleSheaves X W n)
  have := (isCoCartesianFibration_spectralFamily X W).1
  have : Quasicategory (spectralFamily X W) :=
    quasicategory_of_innerFibration (spectralFamily.proj X W)
  have h₃ := isEquivalence_fibreToFiber (spectralFamily.proj X W)
    (nerveEquiv.symm (moduleObject.{u + 1} n))
  have h₄ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₂ h₃
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₄

/-- A sheaf as a module, for sheaves in the homotopy category. -/
theorem toColours_comp_sheafModule (n : ℕ) :
    underlyingToColours (qcohMonoidal hm _) ⋙ sheafModule X W hm n ⋙
        Functor.Fiber.fiberInclusion =
      mapHo (fromTupleSheaves X W n ≫ (fibre _ _).ι) :=
  (congrArg (· ⋙ mapHo (fromTupleSheaves X W n) ⋙ fibreToFiber (spectralFamily.proj X W)
    (nerveEquiv.symm (moduleObject.{u + 1} n)) ⋙ Functor.Fiber.fiberInclusion)
      (exists_fromColours (qcohMonoidal hm _)).choose_spec.1).trans (mapHo_comp _ _).symm

/-- **The reading of a sheaf** as a module is the sheaf. -/
theorem sheafModule_read (n : ℕ) :
    BaseChange.lift (forget (Fin n)) (indexFunctor (spectralFamily.proj X W))
        ((Functor.const _).obj (moduleAlone n))
          (sheafModule X W hm n ⋙ Functor.Fiber.fiberInclusion)
            (fun f => ((sheafModule X W hm n).map f).2) ⋙
        levelObjects (indexFunctor (spectralFamily.proj X W)) 0 n ⋙
          baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙
            mapHo (bothReadings x₀ W n) =
      Functor.Fiber.fiberInclusion ⋙ (homotopyMap
        (C := qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
        (D := valueTuples hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
          (isSymMonFunctor_toPointwise hm _)).functor := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_moduleSection n x₀ W
  obtain ⟨I, -, hI⟩ := exists_fromColours
    (qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
  let L := underlyingToColours (qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
  let F := BaseChange.lift (forget (Fin n)) (indexFunctor (spectralFamily.proj X W))
    ((Functor.const _).obj (moduleAlone n))
      (sheafModule X W hm n ⋙ Functor.Fiber.fiberInclusion)
        (fun f => ((sheafModule X W hm n).map f).2)
  have hF : (L ⋙ F) ⋙ baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) =
      mapHo s := by
    refine comp_baseChangeHo _ _ ?_ ?_
    · exact ((mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor h₁).trans
        (indexFunctor_const _))).symm
    · exact (toColours_comp_sheafModule W hm n).trans ((congrArg mapHo h₂).symm.trans
        (mapHo_comp _ _))
  have key : L ⋙ F ⋙ baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙
      mapHo (slotReading x₀ W n) = L ⋙ Functor.Fiber.fiberInclusion ⋙ (homotopyMap
        (C := qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
        (D := valueTuples hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
          (isSymMonFunctor_toPointwise hm _)).functor := by
    refine (congrArg (· ⋙ mapHo (slotReading x₀ W n)) hF).trans ((mapHo_comp _ _).symm.trans ?_)
    exact (congrArg mapHo (h₃.trans ((exists_constantTuples hm.1
      (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _).symm)).trans
        (mapHo_comp _ _)
  refine (congrArg (F ⋙ ·) (levelObjects_zero_read x₀ W n)).trans ?_
  exact (congrArg (· ⋙ F ⋙ baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙
    mapHo (slotReading x₀ W n)) hI).symm.trans ((congrArg (I ⋙ ·) key).trans
      (congrArg (· ⋙ Functor.Fiber.fiberInclusion ⋙ (homotopyMap
        (C := qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
        (D := valueTuples hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
          (isSymMonFunctor_toPointwise hm _)).functor) hI))

omit [SSet.Quasicategory (DGAlgebra k)] [CharZero k] in
/-- Pullbacks of tuples of sections compose. -/
theorem constantPullback_comp {B E Z Z' Z'' : SSet.{w}} {b : Z ⟶ B} {b' : Z' ⟶ B} {b'' : Z'' ⟶ B}
    (p : E ⟶ B ⊗ NFin.{w}) {g : Z' ⟶ Z} {g' : Z'' ⟶ Z'} {g'' : Z'' ⟶ Z} (h : g ≫ b = b')
    (h' : g' ≫ b' = b'') (h'' : g'' ≫ b = b'') (e : g' ≫ g = g'') :
    constantFamily.pullback b p g h ≫ constantFamily.pullback b' p g' h' =
      constantFamily.pullback b p g'' h'' := by
  subst e
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  have hx : partPoints.map (_ ◁ g') (whiskerLeft_fst _ _) x.1 ≫
      partPoints.map (_ ◁ g) (whiskerLeft_fst _ _) x.1 =
        partPoints.map (ω := constantOperations Z) (_ ◁ (g' ≫ g)) (whiskerLeft_fst _ _) x.1 :=
    pullback.hom_ext
      (by simp only [partPoints.map, Category.assoc, pullback.lift_fst])
      (by simp only [partPoints.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        MonoidalCategory.whiskerLeft_comp])
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.2.1) hx)

/-- Pullbacks of tuples of values compose. -/
theorem pullPointTuples_comp {Y Y₁ Y₂ Y' : Prestack k} {f : Y₁ ⟶ Y} {g : Y' ⟶ Y₁} {f' : Y₂ ⟶ Y}
    {g' : Y' ⟶ Y₂} (h : g ≫ f = g' ≫ f') :
    (pullPointTuples hm f).functor ⋙ (pullPointTuples hm g).functor =
      (pullPointTuples hm f').functor ⋙ (pullPointTuples hm g').functor := by
  have key {Y₁ : Prestack k} {f : Y₁ ⟶ Y} {g : Y' ⟶ Y₁} {j : Y' ⟶ Y} (h : g ≫ f = j) :
      (pullPointTuples hm f).functor ⋙ (pullPointTuples hm g).functor =
        mapHo (constantFamily.pullback (Prestack.dgPoints.algebra Y) (moduleFamilyProj k)
          (Prestack.dgPointsMap j) (Prestack.dgPointsMap_algebra _)) :=
    (mapHo_comp _ _).symm.trans (congrArg mapHo (constantPullback_comp _ _ _ _
      ((Prestack.dgPointsMap_comp g f).symm.trans (congrArg Prestack.dgPointsMap h))))
  exact (key h).trans (key rfl).symm

/-- **The spectral family is read as tuples of sheaves.** -/
def spectralReading : SystemReading (representationReading X W hm)
    (indexFunctor (spectralFamily.proj X W)) (mapHo (spectralFamily.keepColours X W))
    (fun n => homotopyIndex
      (valueTuples hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))).proj) where
  keepsLifts := keepsLifts_keepColours W
  exists_lift f a h := by
    subst h
    have hr := isCoCartesianFibration_spectralFamily X W
    have := hr.1
    have := quasicategory_of_innerFibration (spectralFamily.proj X W)
    exact hr.exists_isStronglyCocartesian a f
  read n := baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙
    mapHo (bothReadings x₀ W n)
  read_comp n := by
    refine (congrArg (baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ ·)
      (mapHo_comp_indexFunctor _ _)).trans ?_
    refine (congrArg (baseChangeHo _ (isCoCartesianFibration_spectralFamily X W) ⋙ ·)
      (indexFunctor_comp_nerveMap (colourPositions (Fin n)).levels (pullback.fst _ _))).trans ?_
    exact congrArg (· ⋙ (colourPositions (Fin n)).levels)
      (baseChangeHo_comp_index (bothSlots n) _)
  isUniversalArrow_read {n x y} f hf := isUniversalArrow_baseChangeHo
    (isCoCartesianFibration_spectralFamily X W)
    (C := valueTuples hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
      (fun _ => isCoCartesianEdge_levelReading (colourPositions (Fin n)) (points x₀ W n)
        (points_toOperation x₀ W n) (points_algebra x₀ W n)
        (LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W)
        (LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W)
        (Prestack.leftFibrations_dgPointsAlgebra _) hm.1
        (hasPartitionExtensions_moduleFamilyProj k)) hf
  pull φ := pullPointTuples hm (tupleChange X W fun i => ULift.up (φ i.down))
  relabel_read φ := relabelActions_read x₀ W φ
  isOperatorCategory n := isOperatorCategory_homotopyIndex _
  sheaf n := homotopyMap
    (C := qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
    (D := valueTuples hm (localSystemsWithTuples X W (ULift.{u} (Fin n))))
      (isSymMonFunctor_toPointwise hm _)
  sheaf_pull φ := congrArg OperatorMap.functor (toPointwise_comp_pullPointTuples hm _)
  bijective_sheaf {n A B} := by
    have : (pointReadings hm
      (localSystemsWithTuples X W (ULift.{u} (Fin n)))).IsEquivalence := inferInstance
    exact ⟨this.faithful.map_injective, this.full.map_surjective⟩
  restrict n := pullPointTuples hm (restrictToTuple X W (Labels.{u} n))
  restrict_pull φ := pullPointTuples_comp hm (restrictToTuple_spreadDiagonal X W _)
  sheaf_restrict n := congrArg OperatorMap.functor (toPointwise_comp_pullPointTuples hm _)
  colours_read n := levelObjects_read x₀ W n
  module n := sheafModule X W hm n ⋙ Functor.Fiber.fiberInclusion
  isHomLift_module f := ((sheafModule X W hm _).map f).2
  module_read n := sheafModule_read x₀ W hm n
  existsUnique {n A B φ} h :=
    let ψ : (sheafModule X W hm n).obj A ⟶ (sheafModule X W hm n).obj B := ⟨φ, h⟩
    have e := congrArg Subtype.val ((sheafModule X W hm n).map_preimage ψ)
    ⟨(sheafModule X W hm n).preimage ψ, e, fun f hf => (sheafModule X W hm n).map_injective
      (Subtype.ext (hf.trans e.symm))⟩
  exists_iso {n T} h :=
    let i := (sheafModule X W hm n).objObjPreimageIso ⟨T, h⟩
    ⟨_, Functor.Fiber.fiberInclusion.mapIso i.symm, i.inv.2⟩

end Module

end SatakeTheory.MainEquivalence

end
