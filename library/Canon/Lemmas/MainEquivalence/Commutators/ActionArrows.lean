import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.MainEquivalence.Commutators.ModuleValues

/-!
# Arrows of actions

A functor of modules with colours takes the action of a colour on a module `N` to such an action.
An arrow from the image of `N` to a module gives an arrow to an action on this module.

## Main results

* `SatakeTheory.MainEquivalence.ModuleAction.exists_hom`: the action and the arrow.
-/

open CategoryTheory InfinityCat LanglandsStatement SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (wholeObj)

universe u

namespace SatakeTheory.MainEquivalence

variable {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P₁ : 𝒴 ⥤ PlainOperator.{u + 1}}
  {P₂ : 𝒵 ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴 ⥤ 𝒳} {c₂ : 𝒵 ⥤ 𝒳} {S : 𝒴 ⥤ 𝒵} {r s t : ℕ}
  {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t} {V : 𝒳} {N M : 𝒴} {N' : 𝒵}

/-- **Arrows of actions** over an arrow of modules. -/
theorem ModuleAction.exists_hom (hc₂ : IsColouring P P₂ c₂) (hS : KeepsLifts P₁ P₂ (𝟭 _) S)
    (E : ModuleAction P P₁ c₁ e l V N M) (β : c₂.obj (S.obj E.pair) ≅ c₁.obj E.pair)
    {U : FactorisationOperad.{u + 1}} (hβ : P.IsHomLift (𝟙 U) β.hom) {ν : S.obj N ⟶ N'}
    (hν : P₂.IsHomLift (𝟙 (PlainOperator.moduleObject s)) ν) :
    ∃ (M' : 𝒵) (E' : ModuleAction P P₂ c₂ e l V N' M') (u : S.obj E.pair ⟶ E'.pair)
      (θ : S.obj M ⟶ M'), P₂.IsHomLift (𝟙 (⟨wholeObj.{u} r, s⟩ : PlainOperator)) u ∧
        P₂.IsHomLift (𝟙 (PlainOperator.moduleObject t)) θ ∧
        c₂.map u ≫ E'.colour.hom = β.hom ≫ E.colour.hom ∧
        S.map E.module ≫ ν = u ≫ E'.module ∧ S.map E.value ≫ θ = u ≫ E'.value := by
  have h₁ := E.isHomLift_colour
  obtain ⟨M', ⟨E'⟩⟩ := exists_moduleAction hc₂ e l (V := V) (N := N')
    (IsHomLift.codomain_eq P (𝟙 (wholeObj.{u} r)) E.colour.hom)
    (IsHomLift.codomain_eq P₂ (𝟙 (PlainOperator.moduleObject s)) ν)
  have h₂ := E'.isHomLift_colour
  have h₃ := hS.isStronglyCocartesian E.isStronglyCocartesian_module
  have h₄ := hS.isStronglyCocartesian E.isStronglyCocartesian_value
  have hγ : P.IsHomLift (PlainOperator.colours.map (𝟙 (⟨wholeObj.{u} r, s⟩ : PlainOperator)))
      (β.hom ≫ E.colour.hom ≫ E'.colour.inv) := by
    rw [CategoryTheory.Functor.map_id]
    exact (inferInstance : P.IsHomLift (𝟙 (wholeObj.{u} r))
      (E.colour.hom ≫ E'.colour.inv)).comp_left_id hβ
  obtain ⟨u, ⟨hu, hu₁, hu₂⟩, -⟩ := hc₂.existsUnique E'.isStronglyCocartesian_module (𝟙 _) hγ
    (b := S.map E.module ≫ ν) (by
      rw [Category.id_comp]
      exact h₃.toIsHomLift.comp_right_id hν)
  obtain ⟨θ, ⟨hθ, hθ'⟩, -⟩ := h₄.existsUnique_comp (Category.comp_id _)
    (E'.isStronglyCocartesian_value.toIsHomLift.comp_left_id hu)
  exact ⟨M', E', u, θ, hu, hθ, by simp [hu₁], hu₂.symm, hθ'⟩

end SatakeTheory.MainEquivalence
