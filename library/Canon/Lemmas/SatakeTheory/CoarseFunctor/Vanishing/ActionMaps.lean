import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# Maps of actions of colours

Let a colour act on a module with an arrow to a module `F`, and let a second colour have a universal
action to `F`.  A map of the colours over a bijection of their labels then gives a map of the
modules.

## Main results

* `SatakeTheory.ActionArrow.IsUniversal.exists_isMap`: the map of the modules.
* `SatakeTheory.SheafColours.exists_isMap`: the case of sheaves over tuples of points.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Opposite MonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

open NewLabels

variable {𝒟 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}
  {S : SheafEvaluation P P' B D} {c : 𝒴 ⥤ 𝒳} {Q Q' : NewLabels.{w} 0} {C C' : 𝒳} {G G' F : 𝒟}

/-- **A map of colours** over a bijection of their labels gives a map to the universal module. -/
theorem ActionArrow.IsUniversal.exists_isMap (hc : IsColouring P P' c)
    {A' : ActionArrow S c Q' C' G' F} (hA' : A'.IsUniversal) (A : ActionArrow S c Q C G F)
    (s : Q' ⟶ Q) [IsIso s] (f : C' ⟶ C) (hf : P.IsHomLift (NewLabels.colour.map s) f) :
    ∃ (A₀ : ActionArrow S c Q' C' G F) (ρ : G ⟶ G'),
      A₀.IsMap A s f (𝟙 G) (𝟙 F) ∧ A₀.IsMap A' (𝟙 Q') (𝟙 C') ρ (𝟙 F) := by
  have hA := A.isStronglyCocartesian
  have hAc := A.isHomLift_colour
  have hG := IsHomLift.codomain_eq P' (PlainOperator.toModule
    (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) A.toModule
  have hC' := IsHomLift.domain_eq P (NewLabels.colour.map s) f
  obtain ⟨a, m, γ, hm, hγ⟩ := hc.exists_pair (PlainOperator.besideModule.obj
    (NewLabels.colour.obj Q')) hG hC'
  let σ := PlainOperator.besideModule.map (NewLabels.colour.map s)
  have h₁ : P.IsHomLift (PlainOperator.colours.map σ) (γ.hom ≫ f ≫ A.colour.inv) := by
    have hγ' : P.IsHomLift (𝟙 (NewLabels.colour.obj Q')) γ.hom := hγ
    have h : P.IsHomLift (𝟙 (NewLabels.colour.obj Q') ≫ NewLabels.colour.map s ≫ 𝟙 _)
      (γ.hom ≫ f ≫ A.colour.inv) := inferInstance
    rwa [Category.id_comp, Category.comp_id] at h
  have h₂ : P'.IsHomLift (σ ≫ PlainOperator.toModule _) m := by
    have h : σ ≫ PlainOperator.toModule _ = PlainOperator.toModule _ :=
      (ModuleFibre.ofPoints_comp_forgetColours (NewLabels.colour.map s) id).trans
        ((congrArg (_ ≫ ·) (ModuleFibre.relabelModule_id _ 0)).trans (Category.comp_id _))
    rw [h]
    exact hm.toIsHomLift
  obtain ⟨e, ⟨he, hce, hem⟩, -⟩ := hc.existsUnique hA σ h₁ h₂
  have h₃ := A.isHomLift_act
  have h₄ := S.isHomLift_pull ((𝟙 F, inv s) : (F, Q) ⟶ (F, Q'))
  have h₅ : P'.IsHomLift (actOnModule Q') (e ≫ A.act ≫ S.pull.map
      ((𝟙 F, inv s) : (F, Q) ⟶ (F, Q'))) := by
    have h : σ ≫ actOnModule Q ≫ labelledModule.map (inv s) = actOnModule Q' := by
      rw [← Category.assoc, actOnModule_naturality, Category.assoc,
        ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
    rw [← h]
    infer_instance
  let A₀ : ActionArrow S c Q' C' G F := ⟨a, m, γ, _, hm, hγ, h₅⟩
  obtain ⟨ρ, hρ, -⟩ := hA' A₀
  refine ⟨A₀, ρ, ⟨e, he, ?_, ?_, ?_⟩, hρ⟩
  · rw [hem, D.map_id, Category.comp_id]
  · rw [hce, Category.assoc, Category.assoc, A.colour.inv_hom_id, Category.comp_id]
  · change _ = (e ≫ A.act ≫ S.pull.map _) ≫ _
    rw [Category.assoc, Category.assoc, ← S.pull.map_comp]
    have h : ((𝟙 F, inv s) : (F, Q) ⟶ (F, Q')) ≫ ((𝟙 F, s) : (F, Q') ⟶ (F, Q)) = 𝟙 (F, Q) :=
      CategoryTheory.Prod.hom_ext (Category.comp_id _) (IsIso.inv_hom_id s)
    rw [h, S.pull.map_id, Category.comp_id]

/-- Maps of sheaves over a bijection of their labels give maps to universal modules. -/
theorem SheafColours.exists_isMap {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂}
    [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
    {Φ : TensorPullback 𝒜} {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ 𝒮}
    {first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
    {second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
    (K : SheafColours P Φ Y first second) (hc : IsColouring P P' c) {C C' : 𝒜 (Y.obj (op Q))}
    {A : ActionArrow S c Q ((K.colour Q).obj C) G F} (hA : A.IsUniversal)
    (A' : ActionArrow S c Q ((K.colour Q).obj C') G' F) (t : Q ⟶ Q) [IsIso t]
    (f : C ⟶ (Φ.map (Y.map t.op)).obj C') :
    ∃ (φ : (K.colour Q).obj C ⟶ (K.colour Q).obj C')
      (A₀ : ActionArrow S c Q ((K.colour Q).obj C) G' F) (ρ : G' ⟶ G),
      φ ≫ (K.restrict t).app C' = (K.colour Q).map f ∧ A₀.IsMap A' (inv t) φ (𝟙 _) (𝟙 _) ∧
        A₀.IsMap A (𝟙 Q) (𝟙 _) ρ (𝟙 _) := by
  have := K.isStronglyCocartesian_restrict t C'
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (NewLabels.colour.map t)
    ((K.restrict t).app C')
  have h : P.IsHomLift (inv (NewLabels.colour.map t)) (inv ((K.restrict t).app C')) := inferInstance
  have hφ : P.IsHomLift (NewLabels.colour.map (inv t))
      ((K.colour Q).map f ≫ inv ((K.restrict t).app C')) := by
    rw [Functor.map_inv]
    exact h.comp_left_id (K.isHomLift_map f)
  obtain ⟨A₀, ρ, h₁, h₂⟩ := hA.exists_isMap hc A' (inv t) _ hφ
  exact ⟨_, A₀, ρ, (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _)), h₁, h₂⟩

end SatakeTheory

end
