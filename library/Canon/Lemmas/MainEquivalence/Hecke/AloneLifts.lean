import Canon.Lemmas.MainEquivalence.Hecke.ColoursAlone

/-!
# Lifts of maps of colours alone

A strongly cocartesian arrow of colours gives an arrow of the colours without a module.  This is a
strongly cocartesian arrow, followed by one that keeps the colours.

## Main result

* `SatakeTheory.ColoursAlone.exists_lift`
-/

universe w

open CategoryTheory LanglandsStatement
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

/-- **Arrows of colours alone** are strongly cocartesian arrows, followed by arrows that keep the
colours. -/
theorem ColoursAlone.exists_lift (z : ColoursAlone P P' c) (hc : IsColouring P P' c)
    {A B : BaseChange PlainOperator.colours P} (a : A ⟶ B)
    (ha : P.IsStronglyCocartesian (PlainOperator.colours.map a.base) a.total) :
    ∃ (W : 𝒴) (φ : z.alone.obj A ⟶ W) (e : W ⟶ z.alone.obj B),
      P'.IsStronglyCocartesian a.base φ ∧ P'.IsHomLift (𝟙 B.base) e ∧ IsIso (c.map e) ∧
        φ ≫ e = z.alone.map a := by
  have hA : P'.obj (z.alone.obj A) = A.base :=
    have := z.isHomLift_map (𝟙 A)
    IsHomLift.domain_eq P' (𝟙 A.base) (z.alone.map (𝟙 A))
  obtain ⟨W, φ, hφ⟩ := hc.exists_lift a.base hA
  have h := z.isHomLift_map a
  obtain ⟨e, ⟨he, he'⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (p := P')
    (f := a.base) (φ := φ) (𝟙 _) a.base (Category.comp_id _).symm (z.alone.map a)
  refine ⟨W, φ, e, hφ, he, ?_, he'⟩
  have h₁ := hc.isStronglyCocartesian hφ
  have h₂ := hc.isHomLift he
  have h₃ : P.IsStronglyCocartesian (𝟙 (PlainOperator.colours.obj A.base)) (z.colour.hom.app A) :=
    have : P.IsHomLift (𝟙 (PlainOperator.colours.obj A.base)) (z.colour.hom.app A) :=
      z.isHomLift_colour A
    inferInstance
  have h₄ : P.IsHomLift (𝟙 (PlainOperator.colours.obj B.base)) (c.map e ≫ z.colour.hom.app B) := by
    have h : P.IsHomLift (𝟙 (PlainOperator.colours.obj B.base)) (z.colour.hom.app B) :=
      z.isHomLift_colour B
    rw [CategoryTheory.Functor.map_id] at h₂
    infer_instance
  have h₅ : P.IsStronglyCocartesian (PlainOperator.colours.map a.base ≫
      𝟙 (PlainOperator.colours.obj B.base)) (c.map φ ≫ c.map e ≫ z.colour.hom.app B) := by
    have e₁ : c.map (z.alone.map a) ≫ z.colour.hom.app B = z.colour.hom.app A ≫ a.total :=
      z.colour.hom.naturality a
    rw [← Category.assoc, ← c.map_comp, he', Category.comp_id, e₁,
      ← Category.id_comp (PlainOperator.colours.map a.base)]
    exact @Functor.IsStronglyCocartesian.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ h₃ ha
  have h₆ : P.IsStronglyCocartesian (𝟙 (PlainOperator.colours.obj B.base))
      (c.map e ≫ z.colour.hom.app B) :=
    @Functor.IsStronglyCocartesian.of_comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ h₁ h₅ h₄
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso P
    (𝟙 (PlainOperator.colours.obj B.base)) (c.map e ≫ z.colour.hom.app B)
  exact IsIso.of_isIso_comp_right (c.map e) (z.colour.hom.app B)

end SatakeTheory
