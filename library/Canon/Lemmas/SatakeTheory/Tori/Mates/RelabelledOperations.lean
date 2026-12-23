import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ForgetColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingColour

/-!
# Operations of one colour on modules with new labels

Over the labels of a module, one colour acts on modules with new labels as it does on all modules
with as many labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.map_actOn_heq`: the action of the colour.
* `SatakeTheory.map_toModuleAlone_heq`: forgetting the colour.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory

open LabelledOperator

/-- Operations of at most one colour on a module, for equal colours. -/
theorem heq_of_act {J : FinPtd.{w}} {c c' : Fin J.card → FactorisationColour.{w}} (hc : c = c')
    {s t : ℕ} {f : ModuleFibre.withModule ⟨J, c⟩ s ⟶ moduleObject t}
    {g : ModuleFibre.withModule ⟨J, c'⟩ s ⟶ moduleObject t}
    (ha : HEq (HeckeActionOperad.Hom.act f) (HeckeActionOperad.Hom.act g))
    (hl : HeckeActionOperad.Hom.label f = HeckeActionOperad.Hom.label g)
    (h : ∀ a a' : Fin J.card, a = a') : HEq f g := by
  subst hc
  exact heq_of_eq (LanglandsTheory.hom_moduleObject_ext rfl (fun a => congrFun (eq_of_heq ha) a) hl
    fun a a' _ _ => h a a')

/-- The action of a first colour on a module alone. -/
theorem map_actOn_heq (n : ℕ) : HEq ((relabel ⋙ PlainOperator.toHecke).map
    (actOn.{w} ⟨FinPtd.of 0, Fin.elim0⟩ n)) (ModuleFibre.colourAction.{w} n id) := by
  refine heq_of_act (J := FinPtd.of 1) (funext fun i => by fin_cases i; rfl)
    (Function.hfunext rfl fun i i' hi => ?_) rfl fun a a' => Subsingleton.elim (α := Fin 1) a a'
  obtain rfl := eq_of_heq hi
  fin_cases i
  exact heq_of_eq rfl

/-- Forgetting the only colour beside a module. -/
theorem map_toModuleAlone_heq (n : ℕ) : HEq ((relabel ⋙ PlainOperator.toHecke).map
    (toModuleAlone (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
      (ModuleFibre.forgetColours (wholeObj.{u} n) (n + 1)) := by
  refine heq_of_act (J := FinPtd.of 1) (funext fun i => by fin_cases i; rfl)
    (Function.hfunext rfl fun i i' hi => ?_) rfl fun a a' => Subsingleton.elim (α := Fin 1) a a'
  obtain rfl := eq_of_heq hi
  fin_cases i
  exact heq_of_eq rfl

end SatakeTheory
