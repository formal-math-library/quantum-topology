import Canon.Lemmas.LanglandsSatake.Fibre.FactorUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceProductGysin

/-!
# The class of a fibre of products at a slice

At an isomorphic source the class of a fibre of products is followed by the image of the
isomorphism. Where products exchange inverse images and cuts the class of a slice goes to the cut
of the inverse image, and followed by the image of a map it stays a cut.

## Main results

* `LanglandsSatake.ProductFibre.ofUnitIso_class`
* `LanglandsSatake.mapExactFunctor_sliceClass_exchange`
* `LanglandsSatake.comp_mk₀_map_of_eq`
-/

noncomputable section

universe t w v v₀ v₁ v₁' v₂ u u₀ u₁ u₁' u₂

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Abstract

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  {B : C₁ ⥤ C₂ ⥤ D} [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {B₀ : C₁₀ ⥤ C₂ ⥤ D₀} [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]

omit [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k] [∀ X, (B₀.obj X).Linear k]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)] in
/-- The class of a fibre of products at an isomorphic source. -/
theorem ProductFibre.ofUnitIso_class {X X' : C₁} {X₀ Y₀ X₀' : C₁₀}
    {F : FactorFibre.{t, w} k X X' X₀ X₀'} {N N' : C₂}
    (P : ProductFibre.{t, w} k B B₀ F N N') (e : X₀ ≅ Y₀) :
    ((F.ofUnitIso e).γ.mapExactFunctor (B.flip.obj N)).comp
        (Ext.mk₀ (((P.ofUnitIso e).exchange.app Y₀).app N)) (add_zero 1) =
      ((F.γ.mapExactFunctor (B.flip.obj N)).comp
        (Ext.mk₀ ((P.exchange.app X₀).app N)) (add_zero 1)).comp
          (Ext.mk₀ (P.push.map ((B₀.map e.hom).app N))) (add_zero 1) := by
  have hn := congrArg (fun t => t.app N) (P.exchange.naturality e.hom)
  simp only [Functor.comp_map, NatTrans.comp_app, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app] at hn
  simp only [FactorFibre.ofUnitIso, ProductFibre.ofUnitIso, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Functor.flip_obj_map, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]
  rw [← hn]

end Abstract

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian

section Slices

variable {k : Type u} [Field k] [CharZero k] {Z₁ X₁ Y₁ W W₀ : Over (Spec (CommRingCat.of k))}
  [Smooth Z₁.hom] [Smooth X₁.hom] [Smooth Y₁.hom] [Smooth W.hom] [Smooth W₀.hom]
  {B : SheafOfModules.{u} (differentialOperatorSheaf Z₁) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y₁) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W)}
  [∀ N, (B.flip.obj N).Additive]
  [∀ N, PreservesFiniteLimits (B.flip.obj N)] [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  {B₀ : SheafOfModules.{u} (differentialOperatorSheaf X₁) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y₁) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W₀)}
  {p : Z₁ ⟶ X₁} {g : W ⟶ W₀}
  (π : modulePullback p ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight _ _ _).obj (modulePullback g))
  {s : Γ(Z₁.left, ⊤)} {s' : Γ(W.left, ⊤)}
  (lam : cutTarget s ⋙ B ≅ B ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget s'))
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y₁)}

omit [Smooth Y₁.hom] [Smooth W₀.hom] in
/-- Products carry the class of a slice to the cut of the inverse image. -/
theorem mapExactFunctor_sliceClass_exchange
    {γ : Ext.{u} (structureModule Z₁) ((sliceImage p s).obj (structureModule X₁)) 1}
    (hγ : γ = sliceClass p s)
    (hlam : ∀ L, ((cut.{u} s L).mapExactFunctor (B.flip.obj N)).comp
      (Ext.mk₀ ((lam.hom.app L).app N)) (add_zero 1) = cut s' ((B.obj L).obj N)) :
    (γ.mapExactFunctor (B.flip.obj N)).comp (Ext.mk₀
        (((Functor.whiskerRight (𝟙 (sliceImage p s)) B ≫ (cutExchange π lam).hom).app
          (structureModule X₁)).app N)) (add_zero 1) =
      (Ext.mk₀ ((B.flip.obj N).map (transferPullbackEvalIso p).inv ≫
        (π.hom.app (structureModule X₁)).app N)).comp (cut s' _) (zero_add 1) :=
  hγ ▸ mapExactFunctor_cutClass_exchange (shortExact_localisationSequence s) (cutProjection s)
      (shortExact_localisationSequence s') (cutProjection s') π lam (𝟙 (sliceImage p s))
      (transferPullbackEvalIso p).inv (sliceClass p s) (Ext.comp_mk₀_id _) (hlam _)

/-- A class that is a cut, followed by the target of the cut of a map, is a cut. -/
theorem comp_mk₀_cutTarget_map {A W₁ W₂ : SheafOfModules.{u} (differentialOperatorSheaf W)}
    (x : Ext.{u} A ((cutTarget s').obj W₁) 1) (a : A ⟶ W₁)
    (hx : x = (Ext.mk₀ a).comp (cut s' W₁) (zero_add 1)) (f : W₁ ⟶ W₂) :
    x.comp (Ext.mk₀ ((cutTarget s').map f)) (add_zero 1) =
      (Ext.mk₀ (a ≫ f)).comp (cut s' W₂) (zero_add 1) := by
  subst hx
  rw [← Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun z => (Ext.mk₀ a).comp z (zero_add 1))
    (cutClass_naturality (shortExact_localisationSequence s') (cutProjection s') f).symm

omit [Smooth W₀.hom] in
/-- The same for a functor equal to inverse image followed by the target of the cut. -/
theorem comp_mk₀_map_of_eq {F : SheafOfModules.{u} (differentialOperatorSheaf W₀) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W)}
    (hF : F = modulePullback g ⋙ cutTarget s')
    {A : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {V₁ V₂ : SheafOfModules.{u} (differentialOperatorSheaf W₀)} (x : Ext.{u} A (F.obj V₁) 1)
    (a : A ⟶ (modulePullback g).obj V₁)
    (hx : HEq x ((Ext.mk₀ a).comp (cut s' ((modulePullback g).obj V₁)) (zero_add 1)))
    (f : V₁ ⟶ V₂) :
    HEq (x.comp (Ext.mk₀ (F.map f)) (add_zero 1))
      ((Ext.mk₀ (a ≫ (modulePullback g).map f)).comp (cut s' ((modulePullback g).obj V₂))
        (zero_add 1)) := by
  subst hF
  exact heq_of_eq (comp_mk₀_cutTarget_map (W₁ := (modulePullback g).obj V₁)
    (W₂ := (modulePullback g).obj V₂) (s' := s') x a (eq_of_heq hx) ((modulePullback g).map f))

end Slices

end SatakePackage.LanglandsSatake

end
