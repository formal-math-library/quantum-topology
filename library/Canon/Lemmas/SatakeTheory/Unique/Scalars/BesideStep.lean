import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions

/-!
# A base colour beside a step

A base colour with one label may be put beside a step without any input.  It acts on the step, and
put there without an input it acts trivially.

## Main definitions and results

* `SatakeTheory.BesideStep.colours`: the two colours.
* `SatakeTheory.BesideStep.put`: the step beside a base colour without inputs.
* `SatakeTheory.BesideStep.act`: the action of the base colour on the step.
* `SatakeTheory.BesideStep.put_act`, `SatakeTheory.BesideStep.put_step`: both the action and the step
  alone give back the step.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.BesideStep

/-- A base colour with one label beside a step with one label. -/
@[reducible] def colours : FactorisationOperad.{w} where
  index := FinPtd.of 2
  colour := (![.whole 0 false, .whole 0 true] : Fin 2 → FactorisationColour.{w})

/-- The base colour alone. -/
@[reducible]
def base : colours.{w} ⟶ single (colours.colour (0 : Fin 2)) := positionMap colours (0 : Fin 2)

/-- The step alone. -/
@[reducible] def step : colours.{w} ⟶ steps 1 := positionMap colours (1 : Fin 2)

/-- There are two positions. -/
theorem eq_zero_or_one (b : Fin colours.{w}.index.card) : b = (0 : Fin 2) ∨ b = (1 : Fin 2) := by
  change Fin 2 at b
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The second colour is the only one of Hecke kind. -/
theorem eq_one_of_isHecke {a : Fin 2} (h : (colours.{w}.colour a).isHecke = true) : a = 1 :=
  (eq_zero_or_one.{w} a).resolve_left (by rintro rfl; exact nomatch h)

/-- All colours have one label. -/
instance subsingleton_label (b : Fin 2) : Subsingleton ((colours.{w}.colour b).Label) := by
  fin_cases b <;> exact inferInstanceAs (Subsingleton (Fin 1))

/-- The step beside a base colour without inputs. -/
def put : steps.{w} 1 ⟶ colours :=
  rankedMap (fun _ => some (1 : Fin 2)) (fun _ _ _ _ => 0) (fun _ _ _ _ _ _ => trivial)
    (fun _ b h hb => by
      obtain rfl : (1 : Fin 2) = b := Option.some_injective _ h
      exact nomatch hb)
    (fun (b : Fin 2) hb _ => ⟨(0 : Fin 1), congrArg some (eq_one_of_isHecke hb).symm, (0 : Fin 1),
      rfl, Subsingleton.elim _ _⟩)
    (fun _ => 0) fun _ _ _ _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The base colour acts on the step. -/
def act : colours.{w} ⟶ steps 1 :=
  rankedMap (fun _ => some (0 : Fin 1)) (fun _ _ _ _ => 0)
    (fun (a : Fin 2) _ _ i i' _ => Subsingleton.elim i i' ▸ (colours.colour a).cluster.refl i)
    (fun _ _ _ h => nomatch h)
    (fun _ _ _ => ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), (0 : Fin 1),
      rfl, Subsingleton.elim (α := Fin 1) _ _⟩)
    (fun _ => 0) fun (_ _ : Fin 2) _ ha ha' _ _ _ =>
      (eq_one_of_isHecke ha).trans (eq_one_of_isHecke ha').symm

/-- A base colour without inputs. -/
def add : steps.{w} 0 ⟶ single (colours.colour (0 : Fin 2)) :=
  rankedMap (fun _ => none) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ => 0) fun _ _ _ _ _ h => nomatch h

/-- The step is forgotten. -/
def forget : steps.{w} 1 ⟶ steps 0 := selectSteps ⟨Fin.elim0, fun a => a.elim0⟩

/-- There is nothing to order among maps from a step. -/
theorem hom_ext {Y : FactorisationOperad.{w}} {f g : steps.{w} 1 ⟶ Y} (hi : f.index = g.index)
    (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i) : f = g :=
  hom_ext_of_before hi hl fun b j (a a' : Fin 1) h =>
    (f.before_irrefl b j a (Subsingleton.elim a' a ▸ h)).elim

/-- A base colour put beside a step without inputs acts trivially. -/
theorem put_act : put.{w} ≫ act = 𝟙 (steps 1) :=
  hom_ext (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The step beside the base colour is the step itself. -/
theorem put_step : put.{w} ≫ step = 𝟙 (steps 1) :=
  hom_ext (funext fun _ => (positionIndex_self (1 : Fin 2) 0).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The base colour beside a step has no input. -/
theorem put_base : put.{w} ≫ base = forget ≫ add :=
  hom_ext rfl fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

end SatakeTheory.BesideStep
