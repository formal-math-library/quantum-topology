import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Maps of colours beside modules

A colour acts on a module through the pair of both.  A map of the colour and a map of the module
give one map of these pairs.

## Main results

* `SatakeTheory.MainEquivalence.ModuleAction.existsUnique_pairMap`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r s t : ℕ} {e : Fin (r + 1) → Fin t}
  {l : Fin s → Fin t} {V V' : 𝒳} {N N' M M' : 𝒴}

/-- **The map of pairs** that a map of colours and a map of modules give. -/
theorem ModuleAction.existsUnique_pairMap (hc : IsColouring P P' c)
    (E : ModuleAction P P' c e l V N M) (E' : ModuleAction P P' c e l V' N' M') {v : V ⟶ V'}
    (hv : P.IsHomLift (𝟙 (wholeObj.{u} r)) v) {n : N ⟶ N'}
    (hn : P'.IsHomLift (𝟙 (PlainOperator.moduleObject s)) n) :
    ∃! w : E.pair ⟶ E'.pair, P'.IsHomLift (𝟙 (⟨wholeObj.{u} r, s⟩ : PlainOperator)) w ∧
      c.map w ≫ E'.colour.hom = E.colour.hom ≫ v ∧ w ≫ E'.module = E.module ≫ n := by
  have hi : P.IsHomLift (𝟙 (wholeObj.{u} r)) E'.colour.inv :=
    have := E'.isHomLift_colour
    IsHomLift.lift_id_inv P (wholeObj.{u} r) E'.colour
  have hγ : P.IsHomLift (PlainOperator.colours.map (𝟙 (⟨wholeObj.{u} r, s⟩ : PlainOperator)))
      (E.colour.hom ≫ v ≫ E'.colour.inv) :=
    E.isHomLift_colour.comp_right_id (hv.comp_right_id hi)
  have hb : P'.IsHomLift (𝟙 _ ≫ PlainOperator.toModule ⟨wholeObj.{u} r, s⟩) (E.module ≫ n) :=
    (Category.id_comp (PlainOperator.toModule ⟨wholeObj.{u} r, s⟩)).symm ▸
      E.isStronglyCocartesian_module.toIsHomLift.comp_right_id hn
  refine (existsUnique_congr fun w => ?_).1
    (hc.existsUnique E'.isStronglyCocartesian_module (𝟙 _) hγ hb)
  rw [← Category.assoc, Iso.eq_comp_inv]

end SatakeTheory.MainEquivalence

end
