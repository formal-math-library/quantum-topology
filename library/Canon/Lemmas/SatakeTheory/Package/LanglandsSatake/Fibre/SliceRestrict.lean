import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceFibre

/-!
# The restriction of classes to a slice is bijective

When following by the class of a fibre is bijective in every degree the restriction to the fibre
is bijective, so the classes of the family are those of the fibre. At a slice this holds once
following by the cut is bijective on the classes of the module.

## Main results

* `LanglandsSatake.FactorFibre.bijective_restrict`
* `LanglandsSatake.bijective_restrict_sliceFactorFibre`
-/

universe t w v v₁ u u₁

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Abstract

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Abelian C₀] [Linear k C₀] [HasExt.{w} C₀]
  {X X' : C} {X₀ X₀' : C₀}

/-- **The restriction to a fibre is bijective** when following by the class of the fibre is. -/
theorem FactorFibre.bijective_restrict (F : FactorFibre.{t, w} k X X' X₀ X₀')
    (h : ∀ n, Function.Bijective fun x : Ext.{w} X X' n => x.comp F.cls (add_comm n 1)) :
    Function.Bijective F.restrict :=
  ⟨injective_fibreRestrict k F.push F.gysin_bijective F.cls fun n => (h n).1,
    surjective_fibreRestrict k F.push F.gysin_bijective F.cls fun n => (h n).2⟩

end Abstract

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (p : Z ⟶ X) (s : Γ(Z.left, ⊤))
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] [(sliceImage p s).Additive]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [(sliceImage p s).Linear k] {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {K : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (θ₁ : (cutTarget s).obj K ≅ (sliceImage p s).obj N)

/-- **The restriction to a slice is bijective** when following by the cut is, on the classes of the
module of the family. -/
theorem bijective_restrict_sliceFactorFibre (hγ)
    (hcut : ∀ n, Function.Bijective fun x : Ext.{w} (structureModule Z) K n =>
      x.comp (cut s K) rfl) :
    Function.Bijective (sliceFactorFibre p s θ₁ hγ).restrict :=
  FactorFibre.bijective_restrict _ fun n => by
    suffices ∀ (m : ℕ) (hm : n + 1 = m), Function.Bijective
        fun x : Ext.{w} (structureModule Z) K n =>
          x.comp (sliceFactorFibre p s θ₁ hγ).cls hm from this _ (add_comm n 1)
    rintro _ rfl
    exact bijective_comp_sliceFactorFibre_cls p s θ₁ hγ n (hcut n)

end SatakePackage.LanglandsSatake

end
