import Canon.Lemmas.LanglandsSatake.Fibre.CutGysin
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceImage

/-!
# The Gysin map of a slice

For the projection `p` from the product of `X` with a line and a function `s` on the product, the
cut of the functions gives a class into the slice of those of `X`. Its Gysin map is bijective at a
holonomic module once following by the cut is bijective on the classes of its inverse image, and
then a map `θ₁` out of the cut of a module gives a fibre of the family.

## Main definitions

* `LanglandsSatake.sliceClass`: the class of the slice.
* `LanglandsSatake.sliceFactorFibre`: the fibre of a family at a slice.

## Main results

* `LanglandsSatake.bijective_gysinClass_sliceClass`
* `LanglandsSatake.bijective_comp_sliceFactorFibre_cls`
-/

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (p : Z ⟶ X) (s : Γ(Z.left, ⊤))
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

/-- The class of the slice: the cut of the inverse image of the functions. -/
def sliceClass : Ext.{w} (structureModule Z) ((sliceImage p s).obj (structureModule X)) 1 :=
  (Ext.mk₀ (transferPullbackEvalIso p).inv).comp
    (cut s ((modulePullback p).obj (structureModule X))) (zero_add 1)

variable
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] [(sliceImage p s).Additive]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [(sliceImage p s).Linear k] {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {K : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (θ₁ : (cutTarget s).obj K ≅ (sliceImage p s).obj N)

/-- **The fibre of a family at a slice.** -/
def sliceFactorFibre
    (hγ : ∀ m, Function.Bijective
      (gysinClass (sliceImage p s) (sliceClass p s) (N := N) (m := m) rfl)) :
    FactorFibre.{u, w} k (structureModule Z) K (structureModule X) N where
  push := sliceImage p s
  γ := sliceClass p s
  gysin_bijective := hγ
  cls := (cut s K).comp (Ext.mk₀ θ₁.hom) (add_zero 1)

/-- Following by the class of the fibre is bijective where following by the cut is. -/
theorem bijective_comp_sliceFactorFibre_cls (hγ) (n : ℕ)
    (hcut : Function.Bijective fun x : Ext.{w} (structureModule Z) K n =>
      x.comp (cut s K) rfl) :
    Function.Bijective fun x : Ext.{w} (structureModule Z) K n =>
      x.comp (sliceFactorFibre p s θ₁ hγ).cls rfl :=
  bijective_comp_cutClass_iso (shortExact_localisationSequence s) (cutProjection s) θ₁ hcut

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w'} k) {Z X : SmoothVariety k} [Smooth X.obj.hom] [Smooth Z.obj.hom]
  (p : Z ⟶ X) (f : Z ≅ pullbackVariety (toPoint affineLineVariety) (toPoint X))
  (hf : f.hom ≫ pullbackSnd (toPoint affineLineVariety) (toPoint X) = p)
  (s : Γ(Z.obj.left, ⊤))
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))]
  [PreservesFiniteLimits (modulePullback p.hom)]
  [PreservesFiniteColimits (modulePullback p.hom)]
  [(sliceImage p.hom s).Additive] [PreservesFiniteLimits (sliceImage p.hom s)]
  [PreservesFiniteColimits (sliceImage p.hom s)]

include P hf in
/-- **The Gysin map of a slice is bijective** at a holonomic module when following by the cut is,
on the classes of its inverse image. -/
theorem bijective_gysinClass_sliceClass (hO : IsHolonomicDModule (structureModule X.obj))
    {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hN : IsHolonomicDModule N) (m : ℕ)
    (hcut : Function.Bijective fun x : Ext.{w} (structureModule Z.obj)
      ((modulePullback p.hom).obj N) m => x.comp (cut s _) rfl) :
    Function.Bijective
      (gysinClass (sliceImage p.hom s) (sliceClass p.hom s) (N := N) (m := m) rfl) :=
  have : (modulePullback p.hom ⋙ cutTarget s).Additive :=
    inferInstanceAs (sliceImage p.hom s).Additive
  have : PreservesFiniteLimits (modulePullback p.hom ⋙ cutTarget s) :=
    inferInstanceAs (PreservesFiniteLimits (sliceImage p.hom s))
  have : PreservesFiniteColimits (modulePullback p.hom ⋙ cutTarget s) :=
    inferInstanceAs (PreservesFiniteColimits (sliceImage p.hom s))
  bijective_gysinClass_cutClass (shortExact_localisationSequence s) (cutProjection s)
    (modulePullback p.hom) (transferPullbackEvalIso p.hom).inv
    (bijective_comp_mapExactFunctor_lineProjection P p hO hN _ m f hf) hcut

end SatakePackage.LanglandsSatake

end
