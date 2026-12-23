import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Values of colours on modules

If the objects of a category over the operators without scalars are pairs of colours and a module,
then every colour has a value on every module, and maps of colours and modules give exactly one map
of the values.

## Main results

* `SatakeTheory.MainEquivalence.exists_moduleAction`: the value.
* `SatakeTheory.MainEquivalence.ModuleAction.existsUnique_isMap`: the map of values.
-/

universe u

open CategoryTheory LanglandsStatement
open LanglandsTheory.RanTuples (wholeObj)

namespace SatakeTheory.MainEquivalence

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r s t : ℕ} {e : Fin (r + 1) → Fin t}
  {l : Fin s → Fin t} {V V' : 𝒳} {N N' M M' : 𝒴}

/-- **Colours have values on modules.** -/
theorem exists_moduleAction (hc : IsColouring P P' c) (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t)
    (hV : P.obj V = wholeObj.{u} r) (hN : P'.obj N = PlainOperator.moduleObject s) :
    ∃ M, Nonempty (ModuleAction P P' c e l V N M) := by
  obtain ⟨a, m, γ, hm, hγ⟩ := hc.exists_pair ⟨wholeObj.{u} r, s⟩ hN hV
  obtain ⟨M, f, hf⟩ := hc.exists_lift (actAt e l) 
    (IsHomLift.domain_eq P' (PlainOperator.toModule ⟨wholeObj.{u} r, s⟩) m)
  exact ⟨M, ⟨a, γ, hγ, m, hm, f, hf⟩⟩

/-- **There is exactly one map of values.** -/
theorem ModuleAction.existsUnique_isMap (hc : IsColouring P P' c)
    (E : ModuleAction P P' c e l V N M) (E' : ModuleAction P P' c e l V' N' M') {v : V ⟶ V'}
    (hv : P.IsHomLift (𝟙 (wholeObj.{u} r)) v) {n : N ⟶ N'}
    (hn : P'.IsHomLift (𝟙 (PlainOperator.moduleObject s)) n) :
    ∃! f, P'.IsHomLift (𝟙 (PlainOperator.moduleObject t)) f ∧ E.IsMap E' v n f := by
  have h₁ := E.isHomLift_colour
  have h₂ := E'.isHomLift_colour
  have h₃ := E.isStronglyCocartesian_module
  have h₄ := E.isStronglyCocartesian_value
  have h₅ := E'.isStronglyCocartesian_value
  have hγ : P.IsHomLift (PlainOperator.colours.map (𝟙 (⟨wholeObj.{u} r, s⟩ : PlainOperator)))
      (E.colour.hom ≫ v ≫ E'.colour.inv) := by
    rw [CategoryTheory.Functor.map_id]
    exact inferInstanceAs (P.IsHomLift (𝟙 (wholeObj.{u} r)) _)
  have hb : P'.IsHomLift (𝟙 _ ≫ PlainOperator.toModule ⟨wholeObj.{u} r, s⟩) (E.module ≫ n) := by
    rw [Category.id_comp]
    exact IsHomLift.comp_lift_id_right' P' _ E.module (PlainOperator.moduleObject s) n
  obtain ⟨u, ⟨hu, hu₁, hu₂⟩, huu⟩ := hc.existsUnique E'.isStronglyCocartesian_module (𝟙 _) hγ hb
  have : P'.IsHomLift (actAt e l) (u ≫ E'.value) :=
    IsHomLift.comp_lift_id_left' P' ⟨wholeObj.{u} r, s⟩ u (actAt e l) E'.value
  obtain ⟨f, ⟨hf, hf₁⟩, hff⟩ := Functor.IsStronglyCocartesian.universal_property P' (actAt e l)
    E.value (𝟙 _) (actAt e l) (Category.comp_id _).symm (u ≫ E'.value)
  refine ⟨f, ⟨hf, u, hu, ?_, hu₂, hf₁⟩, ?_⟩
  · rw [hu₁]; simp
  · rintro f' ⟨hf', u', hu', h₁', h₂', h₃'⟩
    refine hff f' ⟨hf', ?_⟩
    rw [h₃', huu u' ⟨hu', ?_, h₂'⟩]
    rw [← cancel_mono E'.colour.hom, h₁']; simp

end SatakeTheory.MainEquivalence
