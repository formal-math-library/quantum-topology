import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepColours
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepPoints

/-!
# The operations of two steps

Facts on the operations over which two steps at one label and their discs lie: the label at which
the colours act, the inputs that a part sees, and the nodes of the union of the steps that are those
of one of them.

## Main results

* `SatakeTheory.MainEquivalence.lift_middle`: the bundle between the steps.
* `SatakeTheory.MainEquivalence.lift_last`: the last bundle.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.Tori
  SatakeTheory.ModuleFibre LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
  SatakeTheory.LabelledOperator
open SatakeTheory.LocalHecke (localFibre)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow Precedes)

namespace SatakeTheory.MainEquivalence

section Operations

variable {m : ℕ} (e : Fin 1 → Fin (m + 1))

/-- Two steps without one of the places have one label. -/
theorem hasOneLabel_dropColour (i : Fin 3) :
    HasOneLabel (ColourOperation.toFactorisation.obj (dropColour.{u} e i)) where
  isHecke := rfl
  subsingleton := inferInstanceAs (Subsingleton (Fin 1))
  subsingleton_input _ := inferInstanceAs (Subsingleton (Fin 1))

/-- One of two steps has one label. -/
theorem hasOneLabel_oneColour (a : Fin 2) :
    HasOneLabel (ColourOperation.toFactorisation.obj (oneColour.{u} m a)) where
  isHecke := rfl
  subsingleton := inferInstanceAs (Subsingleton (Fin 1))
  subsingleton_input _ := inferInstanceAs (Subsingleton (Fin 1))

/-- Colours act at one label when all values of the action are this label. -/
theorem actsAt_mapOperation {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {l : Fin Z.size}
    (h : ∀ a l', Hom.act f a = some l' → ∀ i, l' i = l) : ActsAt (mapOperation f) l := by
  rintro a _ ⟨l', hl', i, rfl⟩
  exact h a l' hl' i

/-- The steps up to a place act at their label. -/
theorem actsAt_actUpTo {n : ℕ} (j : Fin (n + 1)) :
    ActsAt (mapOperation (operation (actUpTo.{u + 1} (e 0) j))) (e 0) := by
  refine actsAt_mapOperation fun a l' h i => ?_
  have h' := (act_actUpTo (e 0) j a).symm.trans h
  split_ifs at h'
  exact (congrFun (Option.some_injective _ h') i).symm

/-- A colour acts at its label. -/
theorem actsAt_colourAction {s : ℕ} (e : Fin 1 → Fin s) :
    ActsAt (mapOperation (colourAction.{u + 1} 0 e)) (e 0) :=
  actsAt_mapOperation fun _ l' (h : some _ = some l') i =>
    (congrFun (Option.some_injective _ h) i).symm.trans (congrArg e (Subsingleton.elim _ _))

/-- The first step acts at its label when the second one is kept. -/
theorem actsAt_keptStep : ActsAt (keptStep.{u} e) (e 0) := by
  refine actsAt_mapOperation fun a l' h i => ?_
  have h' := (act_dropPlace e 0 a).symm.trans h
  split_ifs at h'
  exact (congrFun (Option.some_injective _ h') i).symm

/-- The map to the colour alone, for the operations of the discs. -/
abbrev dropActing (i : Fin 3) := ColourOperation.toFactorisation.map (dropToActing.{u} e i)

/-- The map to one of the steps, for the operations of the discs. -/
abbrev dropOne {i : Fin 3} {a : Fin 2} (h : interval (Fin.succAboveOrderEmb i) a = some 0) :=
  ColourOperation.toFactorisation.map (dropToOne.{u} e h)

/-- All steps are seen in the colour alone. -/
theorem inputsBelow_dropActing (i : Fin 3) : inputsBelow (dropActing.{u} e i) = heckeInputs _ :=
  Set.Subset.antisymm FactorisationOperation.inputsBelow_subset fun _ ha =>
    ⟨ha.1, (0 : Fin 1), trivial, ha.2, rfl⟩

/-- A step sees all steps when there is no other one. -/
theorem inputsBelow_dropOne {i : Fin 3} {a : Fin 2}
    (h : interval (Fin.succAboveOrderEmb i) a = some (0 : Fin 1))
    (h' : ∀ b, interval (Fin.succAboveOrderEmb i) b = some (0 : Fin 1) → b = a) :
    inputsBelow (dropOne.{u} e h) = heckeInputs _ :=
  Set.Subset.antisymm FactorisationOperation.inputsBelow_subset fun b hb =>
    ⟨rfl, b, trivial, rfl, congrArg some (h' b hb.2)⟩

/-- The first step precedes the second one. -/
theorem precedes_one : Precedes (ColourOperation.toFactorisation.obj (dropColour.{u} e 1))
    (0 : Fin 2) (1 : Fin 2) :=
  ⟨(0 : Fin 1), interval_one 0, interval_one 1, by decide⟩

/-- Steps are in their order. -/
theorem lt_of_precedes {i : Fin 3} {a b : Fin 2}
    (h : Precedes (ColourOperation.toFactorisation.obj (dropColour.{u} e i)) a b) : a < b :=
  h.choose_spec.2.2

/-- The bundle between the steps is the last one of the first step and the first one of the second
step. -/
theorem lift_middle : (ChainPoint.endNode rfl).lift (dropOne.{u} e (interval_one 0)) =
    (ChainPoint.startNode rfl).lift (dropOne.{u} e (interval_one 1)) := by
  have h₁ : (1 : Fin 2) ∈ inputsBelow (dropOne.{u} e (interval_one 1)) :=
    ⟨rfl, (1 : Fin 2), trivial, rfl, rfl⟩
  refine ChainNode.ext
    (congrArg (· '' Set.univ) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
    ((Set.image_empty _).trans (Set.image_empty _).symm) (Set.ext fun (b : Fin 2) => ?_)
  fin_cases b
  · refine iff_of_true (Or.inl ⟨rfl, (0 : Fin 2), ⟨rfl, rfl⟩, rfl, rfl⟩)
      (Or.inr ⟨fun ⟨_, x, _, hx, hx'⟩ => ?_, (1 : Fin 2), h₁, .single (precedes_one e)⟩)
    have h : (0 : Fin 2) = 1 := (Option.some_injective _ hx).trans (Option.some_injective _ hx')
    exact absurd h (by decide)
  · refine iff_of_false ?_ ?_
    · rintro (⟨_, x, _, hx, hx'⟩ | ⟨-, x, -, hx⟩)
      · have h : (1 : Fin 2) = 0 :=
          (Option.some_injective _ hx).trans (Option.some_injective _ hx')
        exact absurd h (by decide)
      · obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.1 hx
        exact absurd (lt_of_precedes e hy) (Fin.le_last (n := 1) _).not_gt
    · rintro (⟨_, x, hx, -⟩ | ⟨h, -⟩)
      · exact hx
      · exact h h₁

/-- The last bundle of the second step is the last one. -/
theorem lift_last : (ChainPoint.endNode rfl).lift (dropOne.{u} e (interval_one 1)) =
    ChainPoint.endNode rfl := by
  have h₁ : (1 : Fin 2) ∈ inputsBelow (dropOne.{u} e (interval_one 1)) :=
    ⟨rfl, (1 : Fin 2), trivial, rfl, rfl⟩
  refine ChainNode.ext (Set.image_univ.trans (Set.eq_univ_of_forall fun _ =>
    ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩)) (Set.image_empty _)
      (Set.ext fun (b : Fin 2) => ?_)
  fin_cases b
  · refine iff_of_true (Or.inr ⟨fun ⟨_, x, _, hx, hx'⟩ => ?_, (1 : Fin 2), h₁,
      .single (precedes_one e)⟩) ⟨rfl, interval_one 0⟩
    have h : (0 : Fin 2) = 1 := (Option.some_injective _ hx).trans (Option.some_injective _ hx')
    exact absurd h (by decide)
  · exact iff_of_true (Or.inl ⟨rfl, (1 : Fin 2), ⟨rfl, rfl⟩, rfl, rfl⟩) ⟨rfl, interval_one 1⟩

end Operations

end SatakeTheory.MainEquivalence
