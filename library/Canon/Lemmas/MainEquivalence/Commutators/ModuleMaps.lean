import Canon.Lemmas.MainEquivalence.Commutators.ModuleImages
import Canon.Lemmas.MainEquivalence.Commutators.ModuleValues

/-!
# Maps of values of colours on modules

Colours act on modules.  The maps of their values compose, and isomorphisms of the colours and of
the modules give isomorphisms of the values.  Hence the values on images are images of values.

## Main results

* `SatakeTheory.MainEquivalence.ModuleAction.IsMap.comp`: maps of values compose.
* `SatakeTheory.MainEquivalence.ModuleAction.exists_of_image`: **values on images are images.**
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒳 𝒴 𝒳₁ 𝒴₁ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒳₁] [Category* 𝒴₁]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {G : 𝒳 ⥤ 𝒳₁} {H : 𝒴 ⥤ 𝒴₁} {r s t q n : ℕ} {e : Fin (r + 1) → Fin t}
  {l : Fin s → Fin t} {V V' V'' : 𝒳} {N N' N'' M M' M'' : 𝒴}

namespace ModuleAction

section

variable {E : ModuleAction P P' c e l V N M} {E' : ModuleAction P P' c e l V' N' M'}
  {E'' : ModuleAction P P' c e l V'' N'' M''}

/-- Maps of values compose. -/
theorem IsMap.comp {v : V ⟶ V'} {v' : V' ⟶ V''} {n : N ⟶ N'} {n' : N' ⟶ N''} {f : M ⟶ M'}
    {f' : M' ⟶ M''} (h : E.IsMap E' v n f) (h' : E'.IsMap E'' v' n' f') :
    E.IsMap E'' (v ≫ v') (n ≫ n') (f ≫ f') := by
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := h
  obtain ⟨u', hu', h₁', h₂', h₃'⟩ := h'
  refine ⟨u ≫ u', hu.comp_right_id hu', ?_, ?_, ?_⟩
  · rw [c.map_comp, Category.assoc, h₁', reassoc_of% h₁]
  · rw [Category.assoc, h₂', reassoc_of% h₂]
  · rw [reassoc_of% h₃, h₃', Category.assoc]

variable (E) in
/-- Identities give the identity of the values. -/
theorem isMap_id : E.IsMap E (𝟙 V) (𝟙 N) (𝟙 M) := by
  have := E.isStronglyCocartesian_module
  refine ⟨𝟙 _, IsHomLift.id (IsHomLift.domain_eq P' (PlainOperator.toModule ⟨wholeObj.{u} r, s⟩)
    E.module), ?_, ?_, ?_⟩ <;> simp

/-- Isomorphisms give isomorphisms of the values. -/
theorem exists_iso_isMap (hc : IsColouring P P' c) {v : V ≅ V'}
    (hv : P.IsHomLift (𝟙 (wholeObj.{u} r)) v.hom) {n : N ≅ N'}
    (hn : P'.IsHomLift (𝟙 (PlainOperator.moduleObject s)) n.hom) :
    ∃ f : M ≅ M', P'.IsHomLift (𝟙 (PlainOperator.moduleObject t)) f.hom ∧
      E.IsMap E' v.hom n.hom f.hom ∧ E'.IsMap E v.inv n.inv f.inv := by
  have hv' := IsHomLift.lift_id_inv P (wholeObj.{u} r) v
  have hn' := IsHomLift.lift_id_inv P' (PlainOperator.moduleObject s) n
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := E.existsUnique_isMap hc E' hv hn
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := E'.existsUnique_isMap hc E hv' hn'
  have h₁ := hf'.comp hg'
  have h₂ := hg'.comp hf'
  rw [Iso.hom_inv_id, Iso.hom_inv_id] at h₁
  rw [Iso.inv_hom_id, Iso.inv_hom_id] at h₂
  have hV := IsHomLift.domain_eq P (𝟙 (wholeObj.{u} r)) v.hom
  have hV' := IsHomLift.codomain_eq P (𝟙 (wholeObj.{u} r)) v.hom
  have hN := IsHomLift.domain_eq P' (𝟙 (PlainOperator.moduleObject s)) n.hom
  have hN' := IsHomLift.codomain_eq P' (𝟙 (PlainOperator.moduleObject s)) n.hom
  have hM := IsHomLift.domain_eq P' (𝟙 (PlainOperator.moduleObject t)) f
  have hM' := IsHomLift.codomain_eq P' (𝟙 (PlainOperator.moduleObject t)) f
  exact ⟨⟨f, g, (E.existsUnique_isMap hc E (IsHomLift.id hV) (IsHomLift.id hN)).unique
      ⟨hf.comp_right_id hg, h₁⟩ ⟨IsHomLift.id hM, E.isMap_id⟩,
    (E'.existsUnique_isMap hc E' (IsHomLift.id hV') (IsHomLift.id hN')).unique
      ⟨hg.comp_right_id hf, h₂⟩ ⟨IsHomLift.id hM', E'.isMap_id⟩⟩, hf, hf', hg'⟩

/-- The inverse of an isomorphism of values. -/
theorem IsMap.inv (hc : IsColouring P P' c) {v : V ≅ V'}
    (hv : P.IsHomLift (𝟙 (wholeObj.{u} r)) v.hom) {n : N ≅ N'}
    (hn : P'.IsHomLift (𝟙 (PlainOperator.moduleObject s)) n.hom) {f : M ≅ M'}
    (hf : P'.IsHomLift (𝟙 (PlainOperator.moduleObject t)) f.hom)
    (h : E.IsMap E' v.hom n.hom f.hom) : E'.IsMap E v.inv n.inv f.inv := by
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_iso_isMap (E := E) (E' := E') hc hv hn
  obtain rfl : f = g := Iso.ext ((E.existsUnique_isMap hc E' hv hn).unique ⟨hf, h⟩ ⟨hg, hg₁⟩)
  exact hg₂

end

/-- **Values on images are images of values.** -/
theorem exists_of_image (hc : IsColouring P P' c) (hc₁ : IsColouring P₁ P₁' c₁)
    (hH : KeepsActions P P' c P₁ P₁' c₁ G H) (hi : IdentifiesModules P' P₁' H)
    (hV : P.obj V = wholeObj.{u} r) (hN : P'.obj N = PlainOperator.moduleObject s)
    (hM : P'.obj M = PlainOperator.moduleObject t) {V₁ : 𝒳₁} {v : G.obj V ≅ V₁}
    (hv : P₁.IsHomLift (𝟙 (wholeObj.{u} r)) v.hom)
    (E₁ : ModuleAction P₁ P₁' c₁ e l V₁ (H.obj N) (H.obj M)) :
    ∃ E : ModuleAction P P' c e l V N M, (E.image hH).IsMap E₁ v.hom (𝟙 _) (𝟙 _) := by
  have hN₁ : P₁'.obj (H.obj N) = PlainOperator.moduleObject s :=
    have := E₁.isStronglyCocartesian_module
    IsHomLift.codomain_eq P₁' (PlainOperator.toModule ⟨wholeObj.{u} r, s⟩) E₁.module
  obtain ⟨M₀, ⟨E₀⟩⟩ := exists_moduleAction hc e l hV hN
  have hM₀ : P'.obj M₀ = PlainOperator.moduleObject t :=
    have := E₀.isStronglyCocartesian_value
    IsHomLift.codomain_eq P' (actAt e l) E₀.value
  obtain ⟨f, hf, ⟨u, hu, h₁, h₂, h₃⟩, -⟩ := exists_iso_isMap (E := E₀.image hH) (E' := E₁) hc₁ hv
    (n := Iso.refl _) (IsHomLift.id hN₁)
  obtain ⟨f₀, ⟨hf₀, e₀⟩, -⟩ := hi hM₀ hM hf
  obtain ⟨g₀, ⟨hg₀, e₁⟩, -⟩ := hi hM hM₀
    (IsHomLift.lift_id_inv P₁' (PlainOperator.moduleObject t) f)
  let i : M₀ ≅ M :=
    { hom := f₀
      inv := g₀
      hom_inv_id := (hi hM₀ hM₀ (hH.modules.isHomLift (hf₀.comp_right_id hg₀))).unique
        ⟨hf₀.comp_right_id hg₀, rfl⟩ ⟨IsHomLift.id hM₀, by simp [e₀, e₁]⟩
      inv_hom_id := (hi hM hM (hH.modules.isHomLift (hg₀.comp_right_id hf₀))).unique
        ⟨hg₀.comp_right_id hf₀, rfl⟩ ⟨IsHomLift.id hM, by simp [e₀, e₁]⟩ }
  have hi₀ : P'.IsHomLift (𝟙 (PlainOperator.moduleObject t)) i.hom := hf₀
  refine ⟨{ E₀ with
    value := E₀.value ≫ i.hom
    isStronglyCocartesian_value := E₀.isStronglyCocartesian_value.comp_right_id
      (.of_iso P' (𝟙 (PlainOperator.moduleObject t)) i) }, u, hu, h₁, h₂, ?_⟩
  exact (Category.comp_id _).trans ((H.map_comp _ _).trans
    ((congrArg (H.map E₀.value ≫ ·) e₀).trans h₃))

end ModuleAction

end SatakeTheory.MainEquivalence

end
