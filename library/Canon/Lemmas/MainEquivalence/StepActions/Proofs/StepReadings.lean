import Canon.Lemmas.MainEquivalence.SlotReadings.ModuleReading
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.PointTuples
import Canon.Lemmas.MainEquivalence.StepActions.StepShape
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Modules with steps, read on local systems

A map of families takes modules with colours to sheaves on spectral spaces.  So a module with one
label beside steps is read on local systems with a point.  For a module alone this is the value of
the map on modules with one label.

## Main definitions and results

* `SatakeTheory.MainEquivalence.stepModules`: the readings.
* `SatakeTheory.MainEquivalence.areNaturallyEquivalent_stepModules`: the reading of a module alone.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Limits CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral SegalAction
  InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k} {A : SSet.{u + 1}}
  {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X W)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X W) = plainProj Q)

/-- Modules with steps, as sheaves on spectral spaces with a common label. -/
def stepSlots : stepPart (plainProj Q) ⟶
    pullback (nerveMap (CommonSlots.forget.{u + 1} (Fin 1))) (spectralFamily.proj X W) :=
  pullback.lift (pullback.snd _ _ ≫ nerveMap StepShape.slots)
    (pullback.fst _ _ ≫ Φ ≫ pullback.fst _ _) (by
      have h : Φ ≫ pullback.fst _ _ ≫ spectralFamily.proj X W =
          plainProj Q ≫ nerveMap PlainOperator.toHecke := by
        rw [pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ _) hΦ
      rw [Category.assoc, Category.assoc, Category.assoc, h, pullback.condition_assoc]
      rfl)

/-- Modules with steps, read on local systems with a point. -/
def stepModules : stepPart (plainProj Q) ⟶
    constantFamily (systemAlgebras X W 1) (moduleFamilyProj k) :=
  stepSlots hΦ ≫ slotReading x₀ W 1

/-- They keep coCartesian edges, if the map of families does so. -/
theorem isCoCartesianEdge_stepModules (hQ : IsCoCartesianFibration Q)
    (hcc : ∀ e, IsCoCartesianEdge (plainProj Q) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X W)) (Φ.app _ e))
    {e : (stepPart (plainProj Q)) _⦋1⦌} (he : IsCoCartesianEdge (pullback.snd _ _) e) :
    IsCoCartesianEdge (constantFamily.proj _ _) ((stepModules x₀ hΦ).app _ e) := by
  have hP : IsCoCartesianFibration (plainProj Q) := .of_isPullback (.of_hasPullback _ _) hQ
  have hB := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have h₁ := hcc _ (hP.isCoCartesianEdge_app_of_isPullback (.of_hasPullback _ _) he)
  have h₂ := hB.isCoCartesianEdge_app_of_isPullback (.of_hasPullback _ _) h₁
  refine isCoCartesianEdge_slotReading x₀ (.of_isPullback (IsPullback.of_hasPullback _ _).flip ?_)
  have h : stepSlots hΦ ≫ pullback.snd _ _ = pullback.fst _ _ ≫ Φ ≫ pullback.fst _ _ :=
    pullback.lift_snd _ _ _
  exact congrArg (fun f => f.app _ e) h ▸ h₂

/-- No steps beside a module with one label are the module alone. -/
theorem StepShape.slots_obj_zero : StepShape.slots.obj ⟨0⟩ = CommonSlots.moduleAlone.{w} 1 := by
  have h : (slots.obj ⟨0⟩).operator = HeckeActionOperad.moduleObject.{w} 1 :=
    congrArg (fun c => ModuleFibre.withModule ⟨FinPtd.of 0, c⟩ 1) (funext fun i => i.elim0)
  generalize slots.obj ⟨0⟩ = y at h
  obtain ⟨y, c, m⟩ := y
  obtain rfl : y = _ := h
  exact congrArg (CommonSlots.mk _ c)
    (funext fun s => funext fun i => Subsingleton.elim (α := Fin 1) _ _)

/-- The module alone, with no steps beside it, without scalars. -/
theorem comp_fst_eq_plainFibreIso_inv
    {i : (fibre Q (nerveEquiv.symm (moduleObject 1)) : SSet.{u + 1}) ⟶ stepPart (plainProj Q)}
    (hi : i ≫ pullback.fst _ _ ≫ pullback.fst _ _ = (fibre _ _).ι)
    (hi' : i ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⟨0⟩)) :
    i ≫ pullback.fst _ _ = (plainFibreIso Q (PlainOperator.moduleObject 1)).inv ≫
      (fibre (plainProj Q) _).ι := by
  refine pullback.hom_ext ((Category.assoc _ _ _).trans (hi.trans ?_)) ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg ((plainFibreIso Q
      (PlainOperator.moduleObject 1)).inv ≫ ·) (plainFibreIso_hom_ι Q _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Iso.inv_hom_id _)).trans
          (Category.id_comp _))))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi').trans ((SSet.const_comp _ _).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
          (SSet.comp_const _ _))).symm)))))
    exact congrArg SSet.const (ComposableArrows.ext₀
      (congrArg (fun c => (⟨⟨FinPtd.of 0, c⟩, 1⟩ : PlainOperator)) (funext fun i => i.elim0)))

/-- **The reading of a module** without steps is the value of the functor on modules with labels. -/
theorem areNaturallyEquivalent_stepModules {K : SSet.{u + 1}}
    {D : K ⟶ fibre Q (nerveEquiv.symm (moduleObject 1))}
    {c₁ : K ⟶ QCoh (localSystemsWithTuples X W (ULift.{u} (Fin 1)))}
    (hc₁ : AreNaturallyEquivalent (c₁ ≫ LanglandsTheory.ModuleLabels.fromTupleSheaves X W 1)
      (D ≫ plainFibreMap hΦ (PlainOperator.moduleObject 1)))
    {i : (fibre Q (nerveEquiv.symm (moduleObject 1)) : SSet.{u + 1}) ⟶ stepPart (plainProj Q)}
    (hi : i ≫ pullback.fst _ _ ≫ pullback.fst _ _ = (fibre _ _).ι)
    (hi' : i ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⟨0⟩)) :
    AreNaturallyEquivalent (D ≫ i ≫ stepModules x₀ hΦ)
      (c₁ ≫ constantFamily.ofSections (systemAlgebras X W 1) (moduleFamilyProj k)) := by
  obtain ⟨s, hs, hs', hr⟩ := exists_moduleSection 1 x₀ W
  let v : nerve (CommonSlots.{u + 1} (Fin 1)) _⦋0⦌ := nerveEquiv.symm (CommonSlots.moduleAlone 1)
  let j : (fibre (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject.{u + 1} 1)) :
      SSet.{u + 1}) ⟶ pullback (nerveMap (CommonSlots.forget.{u + 1} (Fin 1)))
        (spectralFamily.proj X W) :=
    pullback.lift (SSet.const v) (fibre _ _).ι ((SSet.const_comp _ _).trans
      ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (fibre_ι_comp _ _).symm))
  have h₁ : LanglandsTheory.ModuleLabels.fromTupleSheaves X W 1 ≫ j = s := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, SSet.comp_const, hs]
    · rw [Category.assoc, pullback.lift_snd, hs']
  have h₂ : i ≫ stepSlots hΦ = plainFibreMap hΦ (PlainOperator.moduleObject 1) ≫ j := by
    refine pullback.hom_ext ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·)
      (pullback.lift_fst _ _ _)).trans ?_)) ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·)
        (pullback.lift_snd _ _ _)).trans ?_))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi').trans
        ((SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _))).symm)))
      exact congrArg SSet.const (ComposableArrows.ext₀ StepShape.slots_obj_zero)
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (comp_fst_eq_plainFibreIso_inv hi hi')).trans ((Category.assoc _ _ _).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)))
      exact (plainFibreMap_ι hΦ _).symm
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hC := isSymmetricMonoidal_constantFamily (leftFibrations_dgPointsAlgebra
    (localSystemsWithTuples X W (ULift.{u} (Fin 1)))) (isCoCartesianFamily_moduleFamilyProj k).1
      (hasPartitionExtensions_moduleFamilyProj k)
  have := hC.1.1
  have : Quasicategory (constantFamily (systemAlgebras X W 1) (moduleFamilyProj k)) :=
    quasicategory_of_innerFibration (constantFamily.proj (systemAlgebras X W 1) _)
  have h := (hc₁.comp_right j).comp_right (slotReading x₀ W 1)
  refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h.symm
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (D ≫ ·) ?_))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (c₁ ≫ ·) ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans hr)

end SatakeTheory.MainEquivalence

end
