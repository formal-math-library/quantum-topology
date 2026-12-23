import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.MainEquivalence.Commutators.ModuleValues
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# Actions on modules whose labels change

A colour acts on a module whose labels go to those of the value.  This is its action, at the same
labels, on the pullback of the module to the labels of the value.

## Main results

* `SatakeTheory.MainEquivalence.ModuleAction.exists_relabel`
* `SatakeTheory.MainEquivalence.ModuleAction.exists_relabel_hom`: arrows of actions.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (compAct_of_index compAct_of_none)

namespace SatakeTheory.MainEquivalence

section

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r s t : ℕ} {e : Fin (r + 1) → Fin t}
  {l : Fin s → Fin t} {V V' : 𝒳} {N N₁ M M' : 𝒴}

/-- Forgetting colours commutes with changes of labels. -/
theorem relabelModule_comp_forgetColours (Q : FactorisationOperad.{u}) (l : Fin s → Fin t) :
    relabelModule Q l ≫ forgetColours Q t =
      forgetColours Q s ≫ relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l := by
  have h₁ (a) := (compAct_of_index (relabelModule Q l) (forgetColours Q t) (a := a) (b := a) rfl)
  have h₂ (a) := (compAct_of_none (forgetColours Q s) (relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l)
    (a := a) rfl)
  exact LanglandsTheory.hom_moduleObject_ext rfl (fun a => (h₁ a).trans (h₂ a).symm) rfl
    fun a _ h => nomatch (congrArg Option.isSome (h₁ a)).symm.trans h

/-- **Actions after a change of labels** of the module. -/
theorem ModuleAction.exists_relabel (hc : IsColouring P P' c) (E : ModuleAction P P' c e l V N M)
    {f : PlainOperator.moduleObject s ⟶ PlainOperator.moduleObject t}
    (hf : f = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l)
    {a : N ⟶ N₁} (ha : P'.IsStronglyCocartesian f a) :
    ∃ (E₁ : ModuleAction P P' c e id V N₁ M) (w : E.pair ⟶ E₁.pair),
      P'.IsStronglyCocartesian (show (⟨wholeObj.{u} r, s⟩ : PlainOperator) ⟶ ⟨wholeObj r, t⟩ from
        relabelModule _ l) w ∧ IsIso (c.map w) ∧
        w ≫ E₁.module = E.module ≫ a ∧ w ≫ E₁.value = E.value := by
  have h₁ := E.isStronglyCocartesian_module
  have h₂ := E.isStronglyCocartesian_value
  have h₃ := E.isHomLift_colour
  let g : (⟨wholeObj.{u} r, s⟩ : PlainOperator) ⟶ ⟨wholeObj r, t⟩ := relabelModule _ l
  obtain ⟨x, w, hw⟩ := hc.exists_lift g (a := E.pair) (IsHomLift.domain_eq P' (actAt e l) E.value)
  have e₁ : g ≫ PlainOperator.toModule ⟨wholeObj.{u} r, t⟩ =
      PlainOperator.toModule ⟨wholeObj.{u} r, s⟩ ≫ f :=
    hf ▸ relabelModule_comp_forgetColours (wholeObj.{u} r) l
  have e₂ : g ≫ actAt e id = actAt e l := congrArg (relabelModule (wholeObj.{u} r) l ≫ ·)
    ((congrArg (· ≫ colourAction r e) (relabelModule_id (wholeObj.{u} r) t)).trans
      (Category.id_comp _))
  have hcw : P.IsStronglyCocartesian (𝟙 (wholeObj.{u} r)) (c.map w) := hc.isStronglyCocartesian hw
  have hi : IsIso (c.map w) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (wholeObj.{u} r)) (c.map w)
  have h₄ : P'.IsStronglyCocartesian (PlainOperator.toModule ⟨wholeObj.{u} r, s⟩ ≫ f)
    (E.module ≫ a) := inferInstance
  obtain ⟨m, ⟨hm, hm'⟩, -⟩ := hw.existsUnique_comp e₁ h₄.toIsHomLift
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := hw.existsUnique_comp e₂ h₂.toIsHomLift
  exact ⟨{
    pair := x
    colour := (asIso (c.map w)).symm ≪≫ E.colour
    isHomLift_colour := by
      have := IsHomLift.lift_id_inv_isIso P (wholeObj.{u} r) (c.map w)
      exact inferInstanceAs (P.IsHomLift (𝟙 (wholeObj.{u} r)) (inv (c.map w) ≫ E.colour.hom))
    module := m
    isStronglyCocartesian_module := hw.of_comp_of_eq e₁ hm h₄ hm'
    value := v
    isStronglyCocartesian_value := hw.of_comp_of_eq e₂ hv h₂ hv' }, w, hw, hi, hm', hv'⟩

end

variable {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P₁ : 𝒴 ⥤ PlainOperator.{u + 1}}
  {P₂ : 𝒵 ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴 ⥤ 𝒳} {c₂ : 𝒵 ⥤ 𝒳} {S : 𝒴 ⥤ 𝒵} {r s t : ℕ}
  {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t} {V V' : 𝒳} {N N₁ M : 𝒴} {N' N₁' M' : 𝒵}

/-- **Arrows of actions after a change of labels** of the modules. -/
theorem ModuleAction.exists_relabel_hom (hc₁ : IsColouring P P₁ c₁) (hc₂ : IsColouring P P₂ c₂)
    (hS : KeepsLifts P₁ P₂ (𝟭 _) S) (E : ModuleAction P P₁ c₁ e l V N M)
    (E' : ModuleAction P P₂ c₂ e l V' N' M')
    {f : PlainOperator.moduleObject s ⟶ PlainOperator.moduleObject t}
    (hf : f = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l) {a : N ⟶ N₁}
    (ha : P₁.IsStronglyCocartesian f a) {b : N' ⟶ N₁'} (hb : P₂.IsStronglyCocartesian f b)
    {u : S.obj E.pair ⟶ E'.pair} (hu : P₂.IsHomLift (𝟙 (⟨wholeObj.{u} r, s⟩ : PlainOperator)) u)
    (hu' : IsIso (c₂.map u)) {ν₁ : S.obj N₁ ⟶ N₁'}
    (hν₁ : P₂.IsHomLift (𝟙 (PlainOperator.moduleObject t)) ν₁) {θ : S.obj M ⟶ M'}
    (hθ : P₂.IsHomLift (𝟙 (PlainOperator.moduleObject t)) θ)
    (h : S.map (E.module ≫ a) ≫ ν₁ = u ≫ E'.module ≫ b) (h' : S.map E.value ≫ θ = u ≫ E'.value) :
    ∃ (E₁ : ModuleAction P P₁ c₁ e id V N₁ M) (E₁' : ModuleAction P P₂ c₂ e id V' N₁' M')
      (u₁ : S.obj E₁.pair ⟶ E₁'.pair),
      P₂.IsHomLift (𝟙 (⟨wholeObj.{u} r, t⟩ : PlainOperator)) u₁ ∧ IsIso (c₂.map u₁) ∧
        S.map E₁.module ≫ ν₁ = u₁ ≫ E₁'.module ∧ S.map E₁.value ≫ θ = u₁ ≫ E₁'.value := by
  obtain ⟨E₁, w, hw, -, hw₁, hw₂⟩ := E.exists_relabel hc₁ hf ha
  obtain ⟨E₁', w', hw', hi, hw₁', hw₂'⟩ := E'.exists_relabel hc₂ hf hb
  have hw₀ := hS.isStronglyCocartesian hw
  obtain ⟨u₁, ⟨hu₁, hu₂⟩, -⟩ := hw₀.existsUnique_comp (Category.comp_id _)
    (hw'.toIsHomLift.comp_left_id hu)
  have hcw : P.IsStronglyCocartesian (𝟙 (wholeObj.{u} r)) (c₂.map (S.map w)) :=
    hc₂.isStronglyCocartesian hw₀
  have : IsIso (c₂.map (S.map w)) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (wholeObj.{u} r)) (c₂.map (S.map w))
  refine ⟨E₁, E₁', u₁, hu₁, ?_,
    hw₀.hom_ext (g := PlainOperator.toModule ⟨wholeObj.{u} r, t⟩) ?_ ?_ ?_,
    hw₀.hom_ext (g := actAt e id) ?_ ?_ ?_⟩
  · have h := congrArg c₂.map hu₂
    rw [c₂.map_comp, c₂.map_comp] at h
    exact IsIso.of_isIso_fac_left (f := c₂.map (S.map w)) h
  · exact (hS.isHomLift E₁.isStronglyCocartesian_module.toIsHomLift).comp_right_id hν₁
  · exact E₁'.isStronglyCocartesian_module.toIsHomLift.comp_left_id hu₁
  · rw [← Category.assoc, ← S.map_comp, hw₁, h, reassoc_of% hu₂, hw₁']
  · exact (hS.isHomLift E₁.isStronglyCocartesian_value.toIsHomLift).comp_right_id hθ
  · exact E₁'.isStronglyCocartesian_value.toIsHomLift.comp_left_id hu₁
  · rw [← Category.assoc, ← S.map_comp, hw₂, h', reassoc_of% hu₂, hw₂']

end SatakeTheory.MainEquivalence
