import Canon.Lemmas.MainEquivalence.SlotReadings.CommonSlots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.StepAction
import Canon.Lemmas.SatakeTheory.Tori.Mates.WordFamilies
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# Steps at the label of a module

Colours with one label act in turn on a module with one label.  An increasing sequence of places
between them divides them: those before the first place act, those between two places are convolved
and those after the last place are forgotten.

## Main definitions

* `SatakeTheory.MainEquivalence.StepShape`: the numbers of steps, with `StepShape.operators`.
* `SatakeTheory.MainEquivalence.StepShape.slots`: the operators with their common label.
* `SatakeTheory.MainEquivalence.stepWord`: objects over several steps as words.
* `SatakeTheory.MainEquivalence.stepPartColours`: the colours of a family of modules, over steps.
-/

universe w

open CategoryTheory Limits SSet InfinityCat LanglandsStatement SegalAction
  SatakeTheory.LabelledOperator
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A number of steps that act on a module with one label. -/
@[ext]
structure StepShape : Type w where
  /-- The number of steps. -/
  length : ℕ

namespace StepShape

/-- The morphisms are increasing sequences of places. -/
instance : Category.{0} StepShape.{w} where
  Hom x y := Fin (y.length + 1) ↪o Fin (x.length + 1)
  id _ := RelEmbedding.refl _
  comp f g := g.trans f

/-- The operators of the steps beside a module with one label. -/
@[simps obj]
def operators : StepShape.{w} ⥤ PlainOperator.{w} where
  obj x := ⟨steps x.length, 1⟩
  map f := stepOperation (0 : Fin 1) f
  map_id x := by
    have hi (a : Fin x.length) : interval (RelEmbedding.refl (α := Fin (x.length + 1)) (· ≤ ·)) a =
        some a := interval_eq_some.2 ⟨le_rfl, a.castSucc_lt_succ⟩
    refine action_hom_ext (factorisation_hom_ext (funext hi) (fun _ _ _ _ _ => rfl)
      fun b _ a a' h h' hlt => ?_) (funext fun i => Fin.elim0 i)
        (fun a => ?_) rfl fun a a' h _ _ => ?_
    · obtain ⟨h, h', hlt⟩ := hlt
      exact absurd (Option.some_injective _ (((hi a).symm.trans h).trans (h'.symm.trans (hi a'))))
        hlt.ne
    · exact Option.not_isSome_iff_eq_none.1 fun h =>
        Fin.not_lt_zero _ ((isSome_act_stepOperation (0 : Fin 1) (𝟙 x) a).1 h)
    · exact nomatch h.1
  map_comp f g := (stepOperation_comp (0 : Fin 1) f g).symm

/-- The operators of steps, with their common label. -/
def slots : StepShape.{w} ⥤ CommonSlots.{w} (Fin 1) where
  obj x := ⟨(operators.obj x).operator, fun
    | .colour _ => fun _ _ => trivial
    | .scalar _ => fun _ _ => trivial
    | .module => fun _ _ => trivial, fun _ _ => 0⟩
  map f := ⟨operators.map f, fun _ _ _ _ => Subsingleton.elim _ _⟩

end StepShape

/-- At the first place no step acts. -/
def AtFirstPlace ⦃x : StepShape.{w}⦄ (t : x ⟶ ⟨0⟩) : Prop :=
  t = place (0 : Fin (x.length + 1))

/-- Objects over several steps as words, all steps of which act. -/
def stepWord {𝒜 : Type*} [Category* 𝒜] (q : 𝒜 ⥤ StepShape.{w}) (n : ℕ) :
    q.Fiber ⟨n⟩ ⥤ Word q ⟨0⟩ AtFirstPlace :=
  fibreWord (place (Fin.last n) : (⟨n⟩ : StepShape.{w}) ⟶ ⟨0⟩) (t := place (0 : Fin (n + 1))) rfl

section Families

variable {E R : SSet.{w}} (q : E ⟶ nerve PlainOperator.{w}) (r : R ⟶ nerve FactorisationOperad.{w})

/-- The objects of a family over steps beside a module with one label. -/
abbrev stepPart : SSet.{w} := pullback q (nerveMap StepShape.operators)

/-- The colours over steps. -/
abbrev stepColours : SSet.{w} := pullback r (nerveMap (StepShape.operators ⋙ PlainOperator.colours))

variable {q r}

/-- The colours of the objects over steps. -/
def stepPartColours {col : E ⟶ R} (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours) :
    stepPart q ⟶ stepColours r :=
  pullback.lift (pullback.fst _ _ ≫ col) (pullback.snd _ _) (by
    rw [Category.assoc, hcol, pullback.condition_assoc]
    rfl)

end Families

end SatakeTheory.MainEquivalence

end
