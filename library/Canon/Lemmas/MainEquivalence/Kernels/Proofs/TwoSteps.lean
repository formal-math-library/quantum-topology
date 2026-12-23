import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedChains
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.StepAction

/-!
# Two steps at one label

Two Hecke colours with one label act on the module, one after the other, at one of its labels.  A
chain over this operation has three bundles.  Any two of them are the bundles of a chain by which
one colour acts.

## Main definitions

* `SatakeTheory.MainEquivalence.twoSteps e`: the operation.
* `SatakeTheory.MainEquivalence.joinedStep`: the first and the last bundle.
* `SatakeTheory.MainEquivalence.secondStep`: the last two bundles.
* `SatakeTheory.MainEquivalence.firstChain`: the first two bundles.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor SatakeTheory.LabelledOperator
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.MainEquivalence

variable {m : ℕ} (e : Fin 1 → Fin (m + 1))

/-- One step that acts is the action of a colour. -/
theorem operation_actUpTo_one :
    operation (actUpTo.{w} (e 0) (1 : Fin 2)) = colourAction 0 e := by
  refine LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) => ?_) rfl
    fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim 0 a
  refine (act_actUpTo (e 0) 1 0).trans ((if_pos (by decide)).trans (congrArg some ?_))
  funext i
  exact congrArg e (Subsingleton.elim _ _)

/-- Two steps at the label `e 0` without one of the places before, between and after them. -/
abbrev dropPlace (i : Fin 3) :
    ModuleFibre.withModule.{w} (steps 2) (m + 1) ⟶ ModuleFibre.withModule (steps 1) (m + 1) :=
  stepOperation (e 0) (Fin.succAboveOrderEmb i)

/-- What acts when one step acts after a place is dropped. -/
theorem dropPlace_comp (i : Fin 3) : dropPlace.{w} e i ≫ colourAction 0 e =
    operation (actUpTo (e 0) (i.succAbove 1)) :=
  (congrArg (dropPlace e i ≫ ·) (operation_actUpTo_one e).symm).trans
    (congrArg operation (stepMap_comp_actUpTo (e 0) (Fin.succAboveOrderEmb i) 1))

/-- **Two steps act in turn.** -/
abbrev twoSteps : ModuleOperation.{u + 1} :=
  mapOperation (operation (actUpTo.{u + 1} (e 0) (2 : Fin 3)))

/-- **The first and the last bundle.** -/
def joinedStep : twoSteps.{u} e ⟶ mapOperation (colourAction 0 e) :=
  partOfFac (dropPlace e 1) (colourAction 0 e) (𝟙 _)
    ((congrArg (dropPlace e 1 ≫ ·) (Category.comp_id _)).trans (dropPlace_comp e 1))

/-- **The last two bundles.** -/
def secondStep : twoSteps.{u} e ⟶ mapOperation (colourAction 0 e) :=
  partOfFac (dropPlace e 0) (colourAction 0 e) (𝟙 _)
    ((congrArg (dropPlace e 0 ≫ ·) (Category.comp_id _)).trans (dropPlace_comp e 0))

/-- The first step acts and the second one is kept. -/
abbrev keptStep : ModuleOperation.{u + 1} := mapOperation (dropPlace.{u + 1} e 0)

/-- The first step acts and the second one is forgotten. -/
abbrev firstOfTwo : ModuleOperation.{u + 1} :=
  mapOperation (operation (actUpTo.{u + 1} (e 0) (1 : Fin 3)))

/-- **The first two bundles**, beside the second colour. -/
def firstStep : twoSteps.{u} e ⟶ keptStep e :=
  partOfFac (𝟙 _) (dropPlace e 0) (colourAction 0 e)
    ((Category.id_comp _).trans (dropPlace_comp e 0))

/-- The second colour may be forgotten after the first one has acted. -/
def toKeptStep : firstOfTwo.{u} e ⟶ keptStep e :=
  partOfFac (𝟙 _) (dropPlace e 0) (operation (actUpTo (e 0) (0 : Fin 2)))
    ((Category.id_comp _).trans
      (congrArg operation (stepMap_comp_actUpTo (e 0) (Fin.succAboveOrderEmb (0 : Fin 3)) 0)))

/-- It may be forgotten before. -/
def toFirstStep : firstOfTwo.{u} e ⟶ mapOperation (colourAction 0 e) :=
  partOfFac (dropPlace e 2) (colourAction 0 e) (𝟙 _)
    ((congrArg (dropPlace e 2 ≫ ·) (Category.comp_id _)).trans (dropPlace_comp e 2))

/-- When the first of two steps acts and the second one does not, this is one step. -/
theorem isStep_of_act_two {Z : HeckeActionOperad.{u + 1}}
    (f : ModuleFibre.withModule (steps 2) (m + 1) ⟶ Z) {l : Fin 1 → Fin Z.size}
    (h₀ : f.act (0 : Fin 2) = some l) (h₁ : f.act (1 : Fin 2) = none) :
    IsStep (ρ := mapOperation f) fun i : ULift.{u} (Fin 1) => l i.down where
  exists_actingInputs := by
    refine ⟨(0 : Fin 2), Set.ext fun (a : Fin 2) => ⟨fun ha => ?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
    · fin_cases a
      · rfl
      · exact absurd (h₁ ▸ ha.1 : (none : Option _).isSome) (by simp)
    · rintro rfl
      exact ⟨(congrArg Option.isSome h₀).trans rfl, rfl⟩
    · rintro ⟨l', hl', i, rfl⟩
      obtain rfl := Option.some_injective _ (h₀.symm.trans hl')
      exact ⟨ULift.up i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨l, h₀, i.down, rfl⟩

/-- A colour with one label acts at the label `e 0`. -/
theorem labels_eq : (fun _ => e 0) = e :=
  funext fun _ => congrArg e (Subsingleton.elim _ _)

/-- The steps before the first remaining place act. -/
theorem act_dropPlace (i : Fin 3) (a : Fin 2) : Hom.act (dropPlace.{w} e i) a =
    if a.castSucc < i.succAbove 0 then some fun _ => e 0 else none :=
  rfl

/-- In this way one colour acts. -/
theorem isStep_keptStep : IsStep (ρ := keptStep.{u} e) (actionLabels.{u} e) :=
  isStep_of_act_two (dropPlace.{u + 1} e 0)
    ((act_dropPlace e 0 0).trans ((if_pos (by decide)).trans (congrArg some (labels_eq e))))
    ((act_dropPlace e 0 1).trans (if_neg (by decide)))

theorem isStep_firstOfTwo : IsStep (ρ := firstOfTwo.{u} e) (actionLabels.{u} e) :=
  isStep_of_act_two (operation (actUpTo.{u + 1} (e 0) (1 : Fin 3)))
    ((act_actUpTo (e 0) 1 0).trans ((if_pos (by decide)).trans (congrArg some (labels_eq e))))
    ((act_actUpTo (e 0) 1 1).trans (if_neg (by decide)))

section Chains

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H)))

/-- A chain has the ends of its transport. -/
abbrev keptEnds : chainEnds L (isStep_firstOfTwo e) ⟶
    (rootedCurveTransport L (toKeptStep e)).comp (chainEnds L (isStep_keptStep e)) :=
  chainEndsTransport L (isStep_keptStep e) (isStep_firstOfTwo e)
    (start_eq_lift (toKeptStep e) fun _ => rfl)
    (finish_eq_lift (toKeptStep e) fun a => (act_actUpTo (e 0) (0 : Fin 2) a).trans
      (if_neg (Fin.not_lt_zero _))) fun _ => rfl

/-- A chain has the ends of its transport. -/
abbrev firstEnds : chainEnds L (isStep_firstOfTwo e) ⟶
    (rootedCurveTransport L (toFirstStep e)).comp (chainEnds L (isStep_colourAction e)) :=
  chainEndsTransport L (isStep_colourAction e) (isStep_firstOfTwo e)
    (start_eq_lift (toFirstStep e) fun a => (act_dropPlace e 2 a).trans
      (if_neg (Fin.not_lt_zero _)))
    (finish_eq_lift (toFirstStep e) fun _ => rfl) fun _ => rfl

/-- Chains by which the first colour acts do not see the second one. -/
theorem isPointEquivalence_toKeptStep :
    IsPointEquivalence (rootedCurveTransport L (toKeptStep e)) :=
  .of_comp_hom (isPointEquivalence_chainRoots L (isStep_keptStep e))
    (isPointEquivalence_chainRoots L (isStep_firstOfTwo e))
    (invTransformation (pairLiftMap (θ' := chainEndsPoints L (isStep_firstOfTwo e))
      (rootedCurveTransport L (toKeptStep e)) (keptEnds e L)
      (tupleTransport L (toKeptStep e)) fun _ =>
        (Category.comp_id _).trans (Eq.trans (CategoryOfElements.ext _ _ _ rfl)
          (Category.id_comp _).symm)))

/-- They are the chains by which one colour acts. -/
theorem isPointEquivalence_toFirstStep :
    IsPointEquivalence (rootedCurveTransport L (toFirstStep e)) :=
  .of_comp_hom (isPointEquivalence_chainRoots L (isStep_colourAction e))
    (isPointEquivalence_chainRoots L (isStep_firstOfTwo e))
    (invTransformation (pairLiftMap (θ' := chainEndsPoints L (isStep_firstOfTwo e))
      (rootedCurveTransport L (toFirstStep e)) (firstEnds e L)
      (tupleTransport L (toFirstStep e)) fun _ =>
        (Category.comp_id _).trans (Eq.trans (CategoryOfElements.ext _ _ _ rfl)
          (Category.id_comp _).symm)))

/-- The first two bundles of a chain of two steps are those of a chain without the second colour. -/
theorem exists_firstPart : ∃ R : (rootedCurveFibre L (twoSteps e)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (firstOfTwo e)).toBasedCategory,
      Nonempty (R.comp (rootedCurveTransport L (toKeptStep e)) ⟶
        rootedCurveTransport L (firstStep e)) :=
  (isPointEquivalence_toKeptStep e L).exists_lift _

/-- The first two bundles of a chain of two steps, with the first colour alone. -/
def firstPart : (rootedCurveFibre L (twoSteps e)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (firstOfTwo e)).toBasedCategory :=
  (exists_firstPart e L).choose

/-- They are the given ones. -/
def firstPartHom : (firstPart e L).comp (rootedCurveTransport L (toKeptStep e)) ⟶
    rootedCurveTransport L (firstStep e) :=
  (exists_firstPart e L).choose_spec.some

/-- **The chain of the first two bundles** of a chain of two steps. -/
def firstChain : (rootedCurveFibre L (twoSteps e)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (mapOperation (colourAction 0 e))).toBasedCategory :=
  (firstPart e L).comp (rootedCurveTransport L (toFirstStep e))

end Chains

end SatakeTheory.MainEquivalence

end
