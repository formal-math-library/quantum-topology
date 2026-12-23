import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Colours without a module

Let the objects of a category over the operators without scalars be colours with a module.  When
there are modules to which every object has exactly one map, colours beside these modules are the
colours alone: maps to them are maps of colours.

## Main definitions and results

* `SatakeTheory.ColoursAlone`: the colours alone.
* `SatakeTheory.IsColouring.exists_coloursAlone`: they exist.
-/

universe w

open CategoryTheory LanglandsStatement
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

/-- **Colours alone**, with any number of labels of the module that is not there. -/
structure ColoursAlone (P : 𝒳 ⥤ FactorisationOperad.{w}) (P' : 𝒴 ⥤ PlainOperator.{w})
    (c : 𝒴 ⥤ 𝒳) where
  /-- The colours as objects with a module. -/
  alone : BaseChange PlainOperator.colours P ⥤ 𝒴
  isHomLift_map {A B : BaseChange PlainOperator.colours P} (f : A ⟶ B) :
    P'.IsHomLift f.base (alone.map f)
  /-- Their colours. -/
  colour : alone ⋙ c ≅ BaseChange.toTotal _ _
  isHomLift_colour (A : BaseChange PlainOperator.colours P) :
    P.IsHomLift (𝟙 A.base.points) (colour.hom.app A)
  existsUnique {A : BaseChange PlainOperator.colours P} {X : PlainOperator.{w}} (f : X ⟶ A.base)
    {W : 𝒴} (_ : P'.obj W = X) {φ : c.obj W ⟶ A.total}
    (_ : P.IsHomLift (PlainOperator.colours.map f) φ) :
    ∃! g : W ⟶ alone.obj A, P'.IsHomLift f g ∧ c.map g ≫ colour.hom.app A = φ

/-- **Colours alone exist** when there are modules to which every object has exactly one map. -/
theorem IsColouring.exists_coloursAlone (hc : IsColouring P P' c) {o : ℕ → 𝒴}
    (ho : ∀ s, P'.obj (o s) = PlainOperator.moduleObject s)
    (hu : ∀ {s : ℕ} {X : PlainOperator.{w}} (f : X ⟶ PlainOperator.moduleObject s) {W : 𝒴},
      P'.obj W = X → ∃! b : W ⟶ o s, P'.IsHomLift f b) : Nonempty (ColoursAlone P P' c) := by
  choose a m γ hm hγ using fun A : BaseChange PlainOperator.colours P =>
    hc.exists_pair A.base (ho A.base.size) A.obj_total
  have ha (A : BaseChange PlainOperator.colours P) : P'.obj (a A) = A.base :=
    IsHomLift.domain_eq P' A.base.toModule (m A)
  have key {A : BaseChange PlainOperator.colours P} {X : PlainOperator.{w}} (f : X ⟶ A.base)
      {W : 𝒴} (hW : P'.obj W = X) {φ : c.obj W ⟶ A.total}
      (hφ : P.IsHomLift (PlainOperator.colours.map f) φ) :
      ∃! g : W ⟶ a A, P'.IsHomLift f g ∧ c.map g ≫ (γ A).hom = φ := by
    have hi : P.IsHomLift (𝟙 (PlainOperator.colours.obj A.base)) (γ A).inv :=
      @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (γ A) (hγ A)
    have hφ' : P.IsHomLift (PlainOperator.colours.map f) (φ ≫ (γ A).inv) := by
      have h : P.IsHomLift (PlainOperator.colours.map f ≫ 𝟙 _) (φ ≫ (γ A).inv) :=
        inferInstance
      rwa [Category.comp_id] at h
    obtain ⟨b, hb, hb'⟩ := hu (f ≫ A.base.toModule) hW
    obtain ⟨g, ⟨h₁, h₂, -⟩, h₃⟩ := hc.existsUnique (hm A) f hφ' hb
    refine ⟨g, ⟨h₁, (Iso.eq_comp_inv _).1 h₂⟩, fun g' h => h₃ g' ⟨h.1, (Iso.eq_comp_inv _).2 h.2,
      hb' _ ?_⟩⟩
    have := h.1
    have := hm A
    infer_instance
  have hf {A B : BaseChange PlainOperator.colours P} (f : A ⟶ B) :
      P.IsHomLift (PlainOperator.colours.map f.base) ((γ A).hom ≫ f.total) := by
    have : P.IsHomLift (𝟙 (PlainOperator.colours.obj A.base)) (γ A).hom := hγ A
    have h : P.IsHomLift (𝟙 _ ≫ PlainOperator.colours.map f.base) ((γ A).hom ≫ f.total) :=
      inferInstance
    rwa [Category.id_comp] at h
  choose g hg hu' using fun {A B : BaseChange PlainOperator.colours P} (f : A ⟶ B) =>
    key f.base (ha A) (hf f)
  let F : BaseChange PlainOperator.colours P ⥤ 𝒴 :=
    { obj := a
      map := g
      map_id A := (hu' (𝟙 A) _ ⟨IsHomLift.id (ha A), by simp⟩).symm
      map_comp {A B C} f f' := (hu' (f ≫ f') _ ⟨by
        have := (hg f).1
        have := (hg f').1
        exact inferInstanceAs (P'.IsHomLift (f.base ≫ f'.base) _), by
          simp [(hg f').2, reassoc_of% (hg f).2]⟩).symm }
  exact ⟨{
    alone := F
    isHomLift_map f := (hg f).1
    colour := NatIso.ofComponents γ fun f => (hg f).2
    isHomLift_colour := hγ
    existsUnique f _ hW _ hφ := key f hW hφ }⟩

end SatakeTheory

end
