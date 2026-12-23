import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairTurns
import Canon.Lemmas.MainEquivalence.StepActions.ColouredSteps
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.SheafWords
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepPositions

/-!
# Functors on modules with steps

Let a functor take modules with colours to sheaves on spectral spaces, and keep the colours.  The
colours act as steps on the modules with one label.  The functor takes this action to the tensor
products with the sheaves of the colours, and is linear.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.MainEquivalence.slotObjects`: the images of modules with steps.
* `SatakeTheory.MainEquivalence.exists_isLinearOver_steps`: the functor is linear, by the values of
  the actions.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SegalAction
  SatakeTheory.CoarseFunctor SatakeTheory.LabelledOperator
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.Fiber (fiberInclusion)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O} {P' : 𝒴 ⥤ PlainOperator.{u + 1}}
  {c : 𝒴 ⥤ 𝒳} (hc : IsColouring P P' c) {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c₁ : 𝒵 ⥤ 𝒳}
  {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  (T : SystemReading R P₁ c₁ Z) {F : 𝒴 ⥤ 𝒵} (hF : KeepsLifts P' P₁ PlainOperator.toHecke F)
  (κ : F ⋙ c₁ ≅ c)
  (hκ : ∀ y, P.IsHomLift (𝟙 (PlainOperator.colours.obj (P'.obj y))) (κ.hom.app y))

/-- The images of objects over steps, with their common label. -/
abbrev slotObjects : BaseChange StepShape.operators P' ⥤
    BaseChange (CommonSlots.forget.{u + 1} (Fin 1)) P₁ :=
  BaseChange.lift _ P₁ (BaseChange.toBase _ _ ⋙ StepShape.slots) (BaseChange.toTotal _ _ ⋙ F)
    fun f => hF.isHomLift f.isHomLift

/-- The colours of the images are the colours. -/
def imageColours : slotObjects hF ⋙ colourObjects T.keepsLifts 1 ⟶
    stepColouring hc ⋙ labelledSteps (isPullbackFunctor_toTotal _ P) where
  app x := ⟨𝟙 _, κ.hom.app x.total, by
    have h := hκ x.total
    rw [x.obj_total] at h
    exact h⟩
  naturality x y f := BaseChange.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (κ.hom.naturality f.total)

instance (x) : IsIso ((imageColours hc T hF κ hκ).app x) := by
  have h := hκ x.total
  rw [x.obj_total] at h
  have h₁ : P.IsHomLift (𝟙 (PlainOperator.colours.obj (StepShape.operators.obj x.base)))
    (κ.app x.total).hom := h
  have h' : P.IsHomLift (𝟙 (PlainOperator.colours.obj (StepShape.operators.obj x.base)))
    (κ.inv.app x.total) := IsHomLift.lift_id_inv P _ (κ.app x.total)
  exact ⟨⟨𝟙 _, κ.inv.app x.total, h'⟩, BaseChange.Hom.ext (Category.comp_id _)
    (κ.hom_inv_id_app x.total), BaseChange.Hom.ext (Category.comp_id _) (κ.inv_hom_id_app x.total)⟩

/-- The readings of the images are mapped to those of their colours. -/
def imageReadings : slotObjects hF ⋙ T.slots 1 ⟶ stepColouring hc ⋙
    stepReading R (isPullbackFunctor_toTotal _ P) ⋙ (T.restrict 0).functor where
  app x := SystemOp.readColours T ((slotObjects hF).obj x) ≫
    (T.restrict 0).functor.map ((R.read 0).map ((imageColours hc T hF κ hκ).app x))
  naturality x y f := by
    have h := (SystemOp.readColours_naturality T ((slotObjects hF).map f)).symm
    have h' := congrArg (fun φ => (T.restrict 0).functor.map ((R.read 0).map φ))
      ((imageColours hc T hF κ hκ).naturality f)
    simp only [Functor.map_comp] at h'
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)

section Equalities

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

private theorem eqToHom_comp_keepSteps {d d' : StepShape.{u + 1}} {a : FinPtd.{u + 1}} (e : d = d')
    (h : a = slotPositions.obj (StepShape.slots.obj d))
    (h' : a = slotPositions.obj (StepShape.slots.obj d')) :
    eqToHom h ≫ keepSteps d = eqToHom h' ≫ keepSteps d' := by
  subst e
  rfl

end Equalities

variable (R) in
theorem positions_ofHom_of_isIso {x : BaseChange (CommonLabels.forget (Fin (0 + 1))) P} {A}
    (g : x ⟶ (R.point 0).obj A) [IsIso g] : (SheafOp.ofHom R g).positions = allPoints _ := by
  have h₁ : IsIso ((R.read 0).map g) := inferInstance
  have h₂ : IsIso (SheafOp.ofHom R g) :=
    inferInstanceAs (IsIso ((R.read 0).map g ≫ eqToHom (R.read_point A)))
  have : IsIso (SheafOp.ofHom R g).positions := inferInstanceAs (IsIso ((O 0).map _ ≫ eqToHom _))
  exact eq_allPoints_of_isIso _

section Words

variable {S : (stepColouring hc ⋙ stepBase P).Fiber ⟨0⟩ ⥤
    ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0))}
  (i : fiberInclusion ⋙ slotObjects hF ≅ S ⋙ T.point 1)
  {M : MonoidalWords (stepBase P) ⟨0⟩ AtFirstPlace
    (ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0)))}
  {j : ∀ V, (labelledSteps (isPullbackFunctor_toTotal _ P)).obj (M.word.obj V).obj ⟶
    (R.point 0).obj V}

/-- The colour of a pair of a word and a module. -/
abbrev pairColour (j : ∀ V, (labelledSteps (isPullbackFunctor_toTotal _ P)).obj
    (M.word.obj V).obj ⟶ (R.point 0).obj V) (V m) :
    (colourObjects T.keepsLifts 1).obj ((slotObjects hF).obj
      ((isTensored_stepColouring hc).pair (M.word.obj V) m)) ⟶ (R.point 0).obj V :=
  (imageColours hc T hF κ hκ).app _ ≫ (labelledSteps (isPullbackFunctor_toTotal _ P)).map
    ((isTensored_stepColouring hc).wordIso (M.word.obj V) m).hom ≫ j V

/-- **Values of colours on modules with steps are linear.** -/
theorem exists_isLinearOver_steps (hj : ∀ V, IsIso (j V))
    (hj' : ∀ {V V'} (s : V ⟶ V'), (SheafOp.ofHom R (j V)).map s = (SheafOp.ofHom R (j V')).comp
      ((stepReading R (isPullbackFunctor_toTotal _ P)).map (M.word.map s).hom))
    (hjμ : ∀ V V', ∃ H, (SheafOp.ofHom R (j (V ⊗ V'))).comp
        ((stepReading R (isPullbackFunctor_toTotal _ P)).map (M.product V V').toProduct.hom) =
      ((SheafOp.ofHom R (j V)).comp ((stepReading R (isPullbackFunctor_toTotal _ P)).map
        (M.product V V').cut.right)).tensor ((SheafOp.ofHom R (j V')).comp
          ((stepReading R (isPullbackFunctor_toTotal _ P)).map (M.product V V').cut.left)) H)
    (hM : ∀ V, (M.word.obj V).s = place (Fin.last _))
    [(act (isTensored_stepColouring hc) (M.word.obj (𝟙_ _))).IsEquivalence] :
    ∃ w : ∀ V, act (isTensored_stepColouring hc) (M.word.obj V) ⋙ S ≅
        S ⋙ tensorLeft ((systemRestrict hm X W 0).obj V),
      IsLinearOver (systemRestrict hm X W 0) S w ∧ ∀ V m, OpTo.IsValue
        (SystemOp.ofColours T (SheafOp.ofHom R (pairColour hc T hF κ hκ j V m)))
        (SystemOp.ofModule T ((slotObjects hF).map
          ((isTensored_stepColouring hc).proj (M.word.obj V) m) ≫ i.hom.app m))
        (SystemOp.ofModule T ((slotObjects hF).map
          ((isTensored_stepColouring hc).toValue (M.word.obj V) m) ≫ i.hom.app _))
        ((w V).inv.app m) := by
  let h := isPullbackFunctor_toTotal (StepShape.operators ⋙ PlainOperator.colours) P
  let hten := isTensored_stepColouring hc
  let e := restrictReadings T 0
  let f (V) := SheafOp.ofHom R (j V)
  let C := stepReading R h ⋙ (T.restrict 0).functor
  let r := stepColouring hc
  let q := stepBase P
  let R₁ := slotObjects hF ⋙ T.slots 1
  let value (m : (r ⋙ q).Fiber ⟨0⟩) : OpTo (systemReadings T 1) (R₁.obj (fiberInclusion.obj m))
    (S.obj m) := SystemOp.ofModule T (i.hom.app m)
  let op (V) : OpTo (systemReadings T 1) (C.obj (M.word.obj V).obj)
    ((systemRestrict hm X W 0).obj V) := (f V).push (T.restrict 0) e
  have hκ' (x) : IsUniversalArrow (Z 1) ((T.restrict 0).functor.map ((R.read 0).map
      ((imageColours hc T hF κ hκ).app x))) := by
    have h₁ : IsIso ((imageColours hc T hF κ hκ).app x) := inferInstance
    have h₂ : IsIso ((R.read 0).map ((imageColours hc T hF κ hκ).app x)) :=
      @Functor.map_isIso _ _ _ _ _ _ (R.read 0) _ h₁
    exact (T.restrict 0).preservesUniversal _ (@isUniversalArrow_of_isIso _ _ _ _ _ _ h₂)
  have hop (V) : IsIso (op V) := by
    have := hj V
    have : IsIso (f V) := inferInstanceAs (IsIso ((R.read 0).map (j V) ≫ eqToHom (R.read_point V)))
    have h₁ : IsIso ((T.restrict 0).functor.map (f V)) := inferInstance
    have h₂ : IsIso (e.app ((𝟭 _).obj V)).1 :=
      (fiberInclusion.mapIso ((asIso e).app V)).isIso_hom
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  have hvalue (m) : IsIso (value m) := by
    have h₁ : IsIso ((T.slots 1).map (i.hom.app m)) := inferInstance
    have h₂ : IsIso (eqToHom (T.read_point (S.obj m))) := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  have hRP : R₁ ⋙ Z 1 = (r ⋙ q) ⋙ StepShape.slots ⋙ slotPositions :=
    congrArg (slotObjects hF ⋙ ·) (T.slots_comp 1)
  have h₀ (V m) : (Z 1).obj (R₁.obj (hten.pair (M.word.obj V) m)) =
      (StepShape.slots ⋙ slotPositions).obj (q.obj (M.word.obj V).obj) :=
    (Functor.congr_obj hRP _).trans (congrArg (StepShape.slots ⋙ slotPositions).obj
      (hten.obj_pair _ m))
  have hm' (V m) : (moduleOp M hten value V m).positions =
      eqToHom (h₀ V m) ≫ selectSlots (M.word.obj V).t :=
    positions_comp_eq (value m) (isHomLift_map_of_eq hRP (f := (M.word.obj V).t)
      (φ := hten.proj (M.word.obj V) m) inferInstance) (h₀ V m)
  have hv' (V m) : (valueOp M hten value V m).positions =
      eqToHom (h₀ V m) ≫ selectSlots (M.word.obj V).s :=
    positions_comp_eq (value _) (isHomLift_map_of_eq hRP (f := (M.word.obj V).s)
      (φ := hten.toValue (M.word.obj V) m) inferInstance) (h₀ V m)
  have hword (V m) : wordOp M hten (imageReadings hc T hF κ hκ) op V m =
      SystemOp.ofColours T (SheafOp.ofHom R (pairColour hc T hF κ hκ j V m)) := by
    let a := (imageColours hc T hF κ hκ).app (hten.pair (M.word.obj V) m)
    let b := (labelledSteps h).map (hten.wordIso (M.word.obj V) m).hom
    have h₁ : SheafOp.ofHom R (a ≫ b ≫ j V) = (f V).comp ((R.read 0).map (a ≫ b)) :=
      (congrArg (SheafOp.ofHom R) (Category.assoc a b (j V)).symm).trans
        (SheafOp.ofHom_comp R (a ≫ b) (j V))
    have h₂ := (OpTo.push_comp (T.restrict 0) e ((R.read 0).map (a ≫ b)) (f V)).trans
      (congrArg (· ≫ op V) ((congrArg (T.restrict 0).functor.map ((R.read 0).map_comp a b)).trans
        ((T.restrict 0).functor.map_comp _ _)))
    refine Eq.symm ((congrArg (SystemOp.readColours T _ ≫ ·)
      ((congrArg (OpTo.push _ e) h₁).trans h₂)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ op V) (Category.assoc _ _ _).symm)
  have hw' (V m) : (wordOp M hten (imageReadings hc T hF κ hκ) op V m).positions =
      eqToHom (h₀ V m) ≫ keepSteps _ := by
    rw [hword]
    refine (SystemOp.positions_ofColours ?_).trans (eqToHom_comp_keepSteps (hten.obj_pair _ m) _ _)
    have := hj V
    have h₁ : IsIso ((imageColours hc T hF κ hκ).app (hten.pair (M.word.obj V) m)) := inferInstance
    have h₂ : IsIso ((labelledSteps h).map (hten.wordIso (M.word.obj V) m).hom ≫ j V) :=
      inferInstance
    exact positions_ofHom_of_isIso R _
  obtain ⟨w, hw, hw₁⟩ := exists_isLinearOver_of_reading M hten (imageReadings hc T hF κ hκ)
    (T := systemRestrict hm X W 0) value op
    (fun {_ _} f' {_ _} φ hφ => by
      obtain ⟨⟩ := hφ.toIsHomLift
      exact T.isUniversalArrow_slots
        (hF.isStronglyCocartesian (isStronglyCocartesian_total hc.exists_lift hφ)))
    (fun x => (SystemOp.isUniversalArrow_readColours T).comp (hκ' x))
    (fun m => isUniversalArrow_of_isIso (value m))
    (fun s => (SystemOp.ofModule_map T _ _).symm.trans
      ((congrArg (SystemOp.ofModule T) (i.hom.naturality s).symm).trans
        (SystemOp.ofModule_comp _ _)))
    (fun V => isUniversalArrow_of_isIso (op V))
    (fun s => (OpTo.push_map (T.restrict 0) e _ s).symm.trans ((congrArg (OpTo.push _ e)
      (hj' s)).trans (OpTo.push_comp (T.restrict 0) e _ _)))
    (fun V V' => by
      obtain ⟨H, he⟩ := hjμ V V'
      refine ⟨OpTo.push_comp (T.restrict 0) e _ (f V) ▸ OpTo.push_comp (T.restrict 0) e _ (f V') ▸
        OpTo.disjoint_push (T.restrict 0) e H, ?_⟩
      refine (OpTo.push_comp (T.restrict 0) e _ _).symm.trans ((congrArg (OpTo.push _ e) he).trans
        ((OpTo.push_tensor (T.restrict 0) e H).trans ?_))
      exact congrArg (OpTo.map · _) (OpTo.tensor_congr (OpTo.push_comp (T.restrict 0) e _ _)
        (OpTo.push_comp (T.restrict 0) e _ _) _))
    (fun V m => by
      rw [hw', hm']
      exact (disjoint_stepPositions (M.word.obj V).mem).comp _)
    (fun V m => by
      rw [hw', hm', hv', ← comp_union]
      exact congrArg (eqToHom _ ≫ ·) (union_stepPositions (hM V) _))
  refine ⟨w, hw, fun V m => ?_⟩
  rw [SystemOp.ofModule_comp, SystemOp.ofModule_comp, ← hword]
  have hd : Operators.Disjoint (wordOp M hten (imageReadings hc T hF κ hκ) op V m).positions
    (moduleOp M hten value V m).positions := by
      rw [hw', hm']
      exact (disjoint_stepPositions (M.word.obj V).mem).comp _
  refine ⟨hd, (congrArg (OpTo.map · _) (hw₁ V m).symm).trans ?_⟩
  exact (OpTo.map_comp _ _ _).symm.trans ((congrArg (OpTo.map _)
    ((w V).hom_inv_id_app m)).trans (OpTo.map_id _))

end Words

end SatakeTheory.MainEquivalence
