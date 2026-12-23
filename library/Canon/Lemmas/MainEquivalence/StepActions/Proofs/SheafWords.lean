import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepSheaves
import Canon.Lemmas.MainEquivalence.StepActions.StepWords

/-!
# Words of sheaves that act as steps

Sheaves at one label act as steps on a module with this label.  Their words have natural and
associative products, whose readings are the tensor products of the sheaves.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.MainEquivalence.stepReading`: the colours of steps, read as tuples of sheaves.
* `SatakeTheory.MainEquivalence.exists_sheafWords`: the words of sheaves.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SegalAction
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒜 : Type*} [Category* 𝒜]
  {q : 𝒜 ⥤ StepShape.{u + 1}} {Φ : 𝒜 ⥤ 𝒴}

section Members

variable (h : IsPullbackFunctor Φ q (StepShape.operators ⋙ PlainOperator.colours) P)

/-- The colours of steps, with their common label. -/
abbrev labelledSteps : 𝒜 ⥤ BaseChange (CommonLabels.forget (Fin (0 + 1))) P :=
  BaseChange.lift _ P (q ⋙ StepShape.slots ⋙ CommonSlots.colours) Φ
    fun f => h.isHomLift_map _ f (IsHomLift.map q f)

variable {d d' : StepShape.{u + 1}} {b b' : 𝒴} (x : ObjectOver Φ q d b) (y : ObjectOver Φ q d' b')
  {c m c' m'} (hb : P.obj b = StepShape.operations.obj d)
  (hb' : P.obj b' = StepShape.operations.obj d')

include hb in
theorem isStronglyCocartesian_members : P.IsStronglyCocartesian
    (StepShape.operations.map (eqToHom x.obj.2)) (eqToHom x.map_obj) := by
  obtain ⟨⟨a, rfl⟩, rfl⟩ := x
  have := IsHomLift.id hb
  exact (StepShape.operations.map_id _).symm ▸ Functor.IsStronglyCocartesian.of_isIso P (𝟙 _) (𝟙 _)

/-- The members of an object over steps, with their label. -/
def toMembers : (labelledSteps h).obj x.total ⟶ ⟨⟨_, c, m⟩, b, hb⟩ :=
  homOfSteps (StepShape.operations.map (eqToHom x.obj.2)) (eqToHom x.map_obj)
    (isStronglyCocartesian_members x hb).toIsHomLift

theorem isIso_toMembers : IsIso (toMembers (c := c) (m := m) h x hb) := by
  obtain ⟨⟨a, rfl⟩, rfl⟩ := x
  have e : StepShape.operations.map (𝟙 (q.obj a)) = 𝟙 _ := StepShape.operations.map_id _
  exact ⟨homOfSteps (𝟙 _) (𝟙 _) (IsHomLift.id hb),
    BaseChange.Hom.ext (Subtype.ext ((Category.comp_id _).trans e)) (Category.comp_id _),
    BaseChange.Hom.ext (Subtype.ext ((Category.id_comp _).trans e)) (Category.id_comp _)⟩

variable {x y}

/-- Arrows over steps have their members. -/
theorem map_comp_toMembers {f : d ⟶ d'} {ψ : b ⟶ b'} {φ : x.total ⟶ y.total}
    (hφ : x.HasMembers y f ψ φ)
    {μ : (⟨⟨_, c, m⟩, b, hb⟩ : BaseChange (CommonLabels.forget (Fin (0 + 1))) P) ⟶
      ⟨⟨_, c', m'⟩, b', hb'⟩} (hμ : μ.base.1 = StepShape.operations.map f) (hμ' : μ.total = ψ) :
    (labelledSteps h).map φ ≫ toMembers h y hb' = toMembers h x hb ≫ μ := by
  subst hμ'
  have := hφ.isHomLift
  refine BaseChange.Hom.ext (Subtype.ext ?_) ?_
  · refine Eq.trans ?_ (congrArg (_ ≫ ·) hμ.symm)
    exact (StepShape.operations.map_comp _ _).symm.trans
      ((congrArg _ (IsHomLift.commSq q f φ).w).trans (StepShape.operations.map_comp _ _))
  · have e : eqToHom y.map_obj.symm ≫ eqToHom y.map_obj = 𝟙 b' :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
    refine (congrArg (· ≫ _) hφ.map_eq).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e).trans (Category.comp_id _)))

end Members

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  (R : SheafReading hm X W P O)
  (h : IsPullbackFunctor Φ q (StepShape.operators ⋙ PlainOperator.colours) P)

/-- The colours of steps, read as tuples of sheaves. -/
def stepReading : 𝒜 ⥤ 𝒞 0 := labelledSteps h ⋙ R.read 0

/-- **Sheaves have words** of steps, the readings of which are the tensor products. -/
theorem exists_sheafWords (hP : HasTuples P) :
    ∃ (M : MonoidalWords q ⟨0⟩ AtFirstPlace (ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))))
      (w : ∀ V, (labelledSteps h).obj (M.word.obj V).obj ⟶ (R.point 0).obj V),
      (∀ V, IsIso (w V)) ∧ (∀ V, P.IsHomLift (𝟙 (wholeObj.{u} 0)) (w V).total) ∧
      (∀ {V V'} (s : V ⟶ V'), (SheafOp.ofHom R (w V)).map s =
        (SheafOp.ofHom R (w V')).comp ((stepReading R h).map (M.word.map s).hom)) ∧
      (∀ V V', ∃ H, (SheafOp.ofHom R (w (V ⊗ V'))).comp
          ((stepReading R h).map (M.product V V').toProduct.hom) =
        ((SheafOp.ofHom R (w V)).comp ((stepReading R h).map (M.product V V').cut.right)).tensor
          ((SheafOp.ofHom R (w V')).comp ((stepReading R h).map (M.product V V').cut.left)) H) ∧
      ∀ V, ∃ x, M.word.obj V = (stepWord q 1).obj x ∧
        Φ.obj (Functor.Fiber.fiberInclusion.obj x) = (R.colour 0).obj V := by
  let F := sheafFunctor R hP.hasStepTuples
  let w (V) : (labelledSteps h).obj (F.stepValue h V).total ⟶ (R.point 0).obj V :=
    toMembers h (F.stepValue h V) ((R.point 0).obj V).obj_total
  refine ⟨F.stepWords h hP.hasStepTuples, w, fun V => isIso_toMembers h _ _, fun V => ?_,
    fun {V V'} s => ?_, fun V V' => ?_, fun V => ⟨_, rfl, (F.stepValue h V).map_obj⟩⟩
  · exact IsHomLift.eqToHom_codomain_lift_id (F.stepValue h V).map_obj
      ((R.point 0).obj V).obj_total
  · exact (SheafOp.ofHom_map R (w V) s).symm.trans ((congrArg (SheafOp.ofHom R)
      (map_comp_toMembers h _ _ (F.hasMembers_stepMap h s) (StepShape.operations.map_id _).symm
        rfl).symm).trans (SheafOp.ofHom_comp R _ (w V')))
  · let E := stepSheaves R hP.hasStepTuples V V'
    let p : (labelledSteps h).obj (F.twoStepValue h V V').total ⟶ E.labelled :=
      toMembers h (F.twoStepValue h V V') E.obj_tuple
    have e₁ : (labelledSteps h).map (F.stepMul h V V') ≫ w (V ⊗ V') = p ≫ E.mul :=
      map_comp_toMembers h _ _ (F.hasMembers_stepMul h V V')
        (E.base_mul.trans LabelledOperator.stepColours_convolve.symm) rfl
    have e₂ : (labelledSteps h).map (F.stepFst h V V') ≫ w V = p ≫ E.fstHom :=
      map_comp_toMembers h _ _ (F.hasMembers_stepFst h V V')
        (LabelledOperator.stepColours_last 1).symm rfl
    have e₃ : (labelledSteps h).map (F.stepSnd h V V') ≫ w V' = p ≫ E.sndHom :=
      map_comp_toMembers h _ _ (F.hasMembers_stepSnd h V V')
        (LabelledOperator.stepColours_zero 1).symm rfl
    have h₂ := (congrArg (SheafOp.ofHom R) e₂).symm.trans (SheafOp.ofHom_comp R _ (w V))
    have h₃ := (congrArg (SheafOp.ofHom R) e₃).symm.trans (SheafOp.ofHom_comp R _ (w V'))
    exact ⟨h₂ ▸ h₃ ▸ E.disjoint_comp p, (SheafOp.ofHom_comp R _ (w (V ⊗ V'))).symm.trans
      ((congrArg (SheafOp.ofHom R) e₁).trans ((E.ofHom_comp_mul p).trans
        (OpTo.tensor_congr h₂ h₃ _)))⟩

end SatakeTheory.MainEquivalence
