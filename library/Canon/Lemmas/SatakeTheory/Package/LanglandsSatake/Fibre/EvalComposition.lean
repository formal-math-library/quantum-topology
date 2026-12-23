import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Fibre.ClassFamilies
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackHomExt
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# Classes of the spaces in the classes out of a base

Evaluation identifies the inverse image of the functions with the functions, compatibly with the
comparison of a composite. So a class of the functions of a space is one of the inverse image of
those of a base, and these correspond under inverse image when the classes of the spaces do.

## Main results

* `LanglandsSatake.comp_map_transferPullbackEvalIso`: evaluation and composites.
* `LanglandsSatake.comp_mapExactFunctor_conj`: classes correspond.
* `LanglandsSatake.gradedPre_gradedMap_gradedSingle`: as families of classes.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.Abelian Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Graded

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D : C} {q : ℕ}

/-- Corresponding classes give corresponding families. -/
theorem gradedPre_gradedMap_gradedSingle {C' : Type*} [Category C'] [Abelian C'] [HasExt.{w} C']
    (F : C' ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {O : C'}
    (e : Ext.{w} O O q) (e' : Ext.{w} A A q) (g : A ⟶ F.obj O)
    (h : (Ext.mk₀ g).comp (e.mapExactFunctor F) (zero_add q) =
      e'.comp (Ext.mk₀ g) (add_zero q)) :
    gradedPre g (LanglandsSatake.gradedMap F (gradedSingle e)) = gradedPost (gradedSingle
        e') g := by
  rw [gradedMap_gradedSingle, gradedPre_gradedSingle, gradedPost_gradedSingle, h]

end Graded

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}

omit [Smooth X.hom] in
/-- **Evaluation is compatible with composites.** -/
theorem comp_map_transferPullbackEvalIso (hfg : f ≫ g = h)
    {γ : transferPullback h (structureModule Z) ⟶
      transferPullback f (transferPullback g (structureModule Z))}
    (hγ : IsPullbackComposition hfg (structureModule Z) γ) :
    γ ≫ (modulePullback f).map (transferPullbackEvalIso g).hom ≫
        (transferPullbackEvalIso f).hom = (transferPullbackEvalIso h).hom := by
  subst hfg
  refine transferPullback_hom_ext _ fun V a => ?_
  have hW : (f ≫ g).left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (g.left ⁻¹ᵁ V) := le_rfl
  have e₁ := hγ _ V a le_rfl hW
  have e₂ := transferPullback_map_transferUnitOn f (transferPullbackEval g) hW
    (transferUnitOn g (structureModule Z) le_rfl a)
  have e₃ := transferPullbackEval_transferUnitOn g (W := g.left ⁻¹ᵁ V) le_rfl a
  have e₄ := transferPullbackEval_transferUnitOn f hW
    (pullbackSections g (le_refl (g.left ⁻¹ᵁ V)) a)
  have e₅ := transferPullbackEval_transferUnitOn (f ≫ g) (W := (f ≫ g).left ⁻¹ᵁ V) le_rfl a
  have e₆ : pullbackSections f hW (pullbackSections g (le_refl (g.left ⁻¹ᵁ V)) a) =
      pullbackSections (f ≫ g) (le_refl ((f ≫ g).left ⁻¹ᵁ V)) a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f.left g.left V (g.left ⁻¹ᵁ V)
      ((f ≫ g).left ⁻¹ᵁ V) le_rfl hW) a
  rw [e₃] at e₂
  rw [SheafOfModules.comp_val, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    PresheafOfModules.comp_app]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, e₁]
  erw [e₂]
  exact e₄.trans (e₆.trans e₅.symm)

/-- **Classes correspond.** If the inverse image of `c` is `c'`, the same holds of their conjugates
by evaluation out of the functions of a base. -/
theorem comp_mapExactFunctor_conj (hfg : f ≫ g = h)
    {γ : transferPullback h (structureModule Z) ⟶
      transferPullback f (transferPullback g (structureModule Z))}
    (hγ : IsPullbackComposition hfg (structureModule Z) γ)
    [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
    {a : ℕ} {c : Ext (structureModule Y) (structureModule Y) a}
    {c' : Ext (structureModule X) (structureModule X) a}
    (hc : (c.mapExactFunctor (modulePullback f)).comp
        (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero a) =
      (Ext.mk₀ (transferPullbackEvalIso f).hom).comp c' (zero_add a)) :
    (Ext.mk₀ γ).comp (((Ext.mk₀ (transferPullbackEvalIso g).hom).comp
        (c.comp (Ext.mk₀ (transferPullbackEvalIso g).inv) (add_zero a))
        (zero_add a)).mapExactFunctor (modulePullback f)) (zero_add a) =
      ((Ext.mk₀ (transferPullbackEvalIso h).hom).comp
        (c'.comp (Ext.mk₀ (transferPullbackEvalIso h).inv) (add_zero a)) (zero_add a)).comp
          (Ext.mk₀ γ) (add_zero a) := by
  let α := (modulePullback f).mapIso (transferPullbackEvalIso g)
  have hh : γ ≫ α.hom ≫ (transferPullbackEvalIso f).hom = (transferPullbackEvalIso h).hom :=
    comp_map_transferPullbackEvalIso hfg hγ
  have hinv : (transferPullbackEvalIso h).inv ≫ γ =
      (transferPullbackEvalIso f).inv ≫ α.inv := by
    rw [← cancel_mono α.hom, ← cancel_mono (transferPullbackEvalIso f).hom]
    simp [Category.assoc, hh]
  have hc' : c.mapExactFunctor (modulePullback f) = (Ext.mk₀ (transferPullbackEvalIso f).hom).comp
      (c'.comp (Ext.mk₀ (transferPullbackEvalIso f).inv) (add_zero a)) (zero_add a) := by
    rw [← Ext.comp_assoc_of_third_deg_zero, ← hc, Ext.comp_assoc_of_second_deg_zero]
    simp
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hc',
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]
  rw [hinv, ← hh]
  rfl

end SatakePackage.LanglandsSatake

end
