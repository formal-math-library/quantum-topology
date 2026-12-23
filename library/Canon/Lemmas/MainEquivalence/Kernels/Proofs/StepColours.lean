import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepStarts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedDiscs
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AttachedSteps

/-!
# The colours of two steps

The discs of a chain of two steps at one label, over three operations of colours: two steps without
one of the three places, and one of the two steps.

## Main results

* `SatakeTheory.MainEquivalence.isStepSpan_dropColour`: the union of both steps and the first step.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.Tori
  SatakeTheory.ModuleFibre LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
  SatakeTheory.LabelledOperator
open SatakeTheory.LocalHecke (localFibre)
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.MainEquivalence

section Operations

variable {m : ℕ} (e : Fin 1 → Fin (m + 1))

/-- The colour that two steps without one of the places before, between and after them give. -/
abbrev dropColour (i : Fin 3) : ColourOperation.{u + 1} :=
  ⟨ModuleFibre.withModule (steps 2) (m + 1), ModuleFibre.withModule (steps 1) (m + 1),
    dropPlace e i, (0 : Fin 1)⟩

variable (m) in
/-- One of two colours beside a module. -/
abbrev oneColour (a : Fin 2) : ColourOperation.{u + 1} :=
  ⟨ModuleFibre.withModule (steps 2) (m + 1), ModuleFibre.withModule (steps 2) (m + 1), 𝟙 _, a⟩

/-- The colour alone. -/
def dropToActing (i : Fin 3) : dropColour.{u} e i ⟶ actingColour.{u} (m + 1) :=
  (⟨dropPlace e i, 𝟙 _, (congrArg (dropPlace e i ≫ ·) (Category.comp_id _)).trans
    (Category.comp_id _), congrFun (positionMap_id (π := toFinPtd) _) _⟩ :
      (dropColour.{u} e i).whole ⟶ (actingColour.{u} (m + 1)).whole)

/-- One of the steps in it. -/
def dropToOne {i : Fin 3} {a : Fin 2} (h : interval (Fin.succAboveOrderEmb i) a = some 0) :
    dropColour.{u} e i ⟶ oneColour.{u} m a :=
  (⟨𝟙 _, dropPlace e i, (Category.id_comp _).trans (Category.id_comp _),
    (algebraEmbedding.map_eq_some (dropPlace.{u + 1} e i) _ _).2 ⟨a, rfl, h⟩⟩ :
      (dropColour.{u} e i).whole ⟶ (oneColour.{u} m a).whole)

/-- The colour acts on the module. -/
def actedDrop (i : Fin 3) : ModuleOperation.toOperation.obj
    (mapOperation (operation (actUpTo.{u + 1} (e 0) (i.succAbove 1)))) ⟶
      (dropColour.{u} e i).whole :=
  ⟨𝟙 _, colourAction 0 e, (Category.id_comp _).trans (dropPlace_comp e i), rfl⟩

/-- The first colour where it acts and the second one is kept. -/
def actedFirst : ModuleOperation.toOperation.obj (keptStep.{u} e) ⟶ (oneColour.{u} m 0).whole :=
  ⟨𝟙 _, dropPlace e 0, (Category.id_comp _).trans (Category.id_comp _), by
    change positionsMap (dropPlace.{u + 1} e 0) (Fin.castAdd _ (0 : Fin 2)) = some _
    rw [positionsMap, Fin.addCases_left]
    exact if_pos ((isSome_act_stepOperation (e 0) (Fin.succAboveOrderEmb (0 : Fin 3)) 0).2
      (by decide))⟩

theorem joinedStep_comp : actedDrop.{u} e 1 ≫
    (KeptOperation.toWhole algebraEmbedding).map (dropToActing e 1) =
      ModuleOperation.toOperation.map (joinedStep e) ≫ toActing e :=
  Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem secondStep_comp : actedDrop.{u} e 0 ≫
    (KeptOperation.toWhole algebraEmbedding).map (dropToActing e 0) =
      ModuleOperation.toOperation.map (secondStep e) ≫ toActing e :=
  Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem toFirstStep_comp : actedDrop.{u} e 2 ≫
    (KeptOperation.toWhole algebraEmbedding).map (dropToActing e 2) =
      ModuleOperation.toOperation.map (toFirstStep e) ≫ toActing e :=
  Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem firstStep_comp (h) : actedDrop.{u} e 1 ≫
    (KeptOperation.toWhole algebraEmbedding).map (dropToOne e (i := 1) (a := 0) h) =
      ModuleOperation.toOperation.map (firstStep e) ≫ actedFirst e :=
  Operation.Hom.ext rfl ((dropPlace_comp e 1).trans (dropPlace_comp e 0).symm)

theorem toKeptStep_comp (h) : actedDrop.{u} e 2 ≫
    (KeptOperation.toWhole algebraEmbedding).map (dropToOne e (i := 2) (a := 0) h) =
      ModuleOperation.toOperation.map (toKeptStep e) ≫ actedFirst e :=
  Operation.Hom.ext rfl ((dropPlace_comp e 2).trans (congrArg operation
    (stepMap_comp_actUpTo (e 0) (Fin.succAboveOrderEmb (0 : Fin 3)) 0)).symm)

theorem second_comp (h h') : actedDrop.{u} e 0 ≫
    (KeptOperation.toWhole algebraEmbedding).map (dropToOne e (i := 0) (a := 1) h) =
      actedDrop.{u} e 1 ≫
        (KeptOperation.toWhole algebraEmbedding).map (dropToOne e (i := 1) (a := 1) h') :=
  Operation.Hom.ext rfl ((dropPlace_comp e 0).trans (dropPlace_comp e 1).symm)

/-- Both steps lie between the first and the last place. -/
theorem interval_one (a : Fin 2) :
    interval (Fin.succAboveOrderEmb (1 : Fin 3)) a = some (0 : Fin 1) := by
  rw [interval_eq_some]
  fin_cases a <;> decide

/-- **The union of the steps and the first step.** -/
theorem isStepSpan_dropColour : IsStepSpan
    (ColourOperation.toFactorisation.map (dropToActing.{u} e 1))
    (ColourOperation.toFactorisation.map (dropToOne.{u} e (interval_one 0))) :=
  isStepSpan_of_two (Y := steps 2) (Z := steps 1) (h := stepColours (Fin.succAboveOrderEmb 1))
    (s := (0 : Fin 1)) (a := (0 : Fin 2)) (b := (1 : Fin 2))
    (Or.inl ⟨(0 : Fin 1), interval_one 0, interval_one 1, by decide⟩)
    (fun (x : Fin 2) _ => by fin_cases x; exacts [Or.inl rfl, Or.inr rfl]) (interval_one 0)

end Operations

end SatakeTheory.MainEquivalence
