import Canon.Lemmas.MainEquivalence.Hecke.ColoursAlone

/-!
# The module beside colours alone

Colours alone stand beside a module that is not there: it has one endomorphism.

## Main results

* `SatakeTheory.ColoursAlone.obj_eq`: the tuple of colours alone.
* `SatakeTheory.ColoursAlone.eq_id`: the module beside them.
-/

universe w

open CategoryTheory LanglandsStatement
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

theorem ColoursAlone.obj_eq (z : ColoursAlone P P' c) (C : BaseChange PlainOperator.colours P) :
    P'.obj (z.alone.obj C) = C.base :=
  have := z.isHomLift_map (𝟙 C)
  IsHomLift.domain_eq P' (𝟙 C.base) (z.alone.map (𝟙 C))

/-- **The module beside colours alone** has one endomorphism. -/
theorem ColoursAlone.eq_id (z : ColoursAlone P P' c) (hc : IsColouring P P' c)
    {C : BaseChange PlainOperator.colours P} {v : 𝒴} {a : z.alone.obj C ⟶ v}
    (ha : P'.IsStronglyCocartesian C.base.toModule a) {b : v ⟶ v}
    (hb : P'.IsHomLift (𝟙 (PlainOperator.moduleObject C.base.size)) b) : b = 𝟙 v := by
  have hC := z.obj_eq C
  have hi : P'.IsHomLift (𝟙 C.base) (𝟙 (z.alone.obj C)) := IsHomLift.id hC
  have h₁ := hc.isHomLift hi
  have h₂ : P'.IsHomLift (𝟙 C.base ≫ C.base.toModule) (a ≫ b) := by
    have : P'.IsHomLift (C.base.toModule ≫ 𝟙 _) (a ≫ b) := inferInstance
    rwa [Category.comp_id, ← Category.id_comp C.base.toModule] at this
  obtain ⟨g, ⟨hg, hg', hg''⟩, -⟩ := hc.existsUnique ha (𝟙 C.base) h₁ h₂
  have h₃ : P.IsHomLift (PlainOperator.colours.map (𝟙 C.base)) (z.colour.hom.app C) := by
    rw [CategoryTheory.Functor.map_id]
    exact z.isHomLift_colour C
  obtain rfl : g = 𝟙 _ := (z.existsUnique (𝟙 C.base) hC h₃).unique
    ⟨hg, (congrArg (· ≫ _) (hg'.trans (c.map_id _))).trans (Category.id_comp _)⟩
    ⟨hi, (congrArg (· ≫ _) (c.map_id _)).trans (Category.id_comp _)⟩
  have h₄ : P'.IsHomLift (𝟙 (PlainOperator.moduleObject C.base.size)) (𝟙 v) :=
    IsHomLift.id (IsHomLift.codomain_eq P' C.base.toModule a)
  have h₅ : P'.IsHomLift C.base.toModule (a ≫ b) := by rwa [Category.id_comp] at h₂
  exact (Functor.IsStronglyCocartesian.universal_property (p := P') (f := C.base.toModule)
    (φ := a) (𝟙 _) C.base.toModule (Category.comp_id _).symm (a ≫ b)).unique ⟨hb, rfl⟩
      ⟨h₄, (Category.comp_id a).trans ((Category.id_comp a).symm.trans hg'')⟩

end SatakeTheory
