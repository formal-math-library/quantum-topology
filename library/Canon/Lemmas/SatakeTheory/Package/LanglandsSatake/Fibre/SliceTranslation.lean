import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutNeg
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceFixed

/-!
# The direct images from two slices exchanged by an automorphism of the product

Let an automorphism `τ` of the product with the parameters be one `h` fixing the slice at the zero
of `r` followed by a map `m` over `t` which carries the function `r'` to `-r`.  Then the inverse
image along `τ` of the direct image from the slice of `r'` is on holonomic modules the direct image
from the slice of `r` of the inverse image along `t`, compatibly with classes.

## Main results

* `LanglandsSatake.nonempty_sliceImage_comp_pullback_translation_iso`: the natural part, along `m`.
* `LanglandsSatake.exists_sliceImage_exchange`: the exchange.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Formal

variable {C : Type*} [Category C] [Abelian C] [EnoughInjectives C] [HasExt.{u} C]
  {D : Type*} [Category D] [Abelian D] [HasExt.{u} D]
  (j j' G : C ⥤ D) (T : D ⥤ D) (t : C ⥤ C)
  [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
  (ν : j' ⋙ T ≅ t ⋙ G) (Q : ObjectProperty C) (ht : ∀ {M}, Q M → Q (t.obj M))
  (z : ∀ M, Q M → (G.obj M ≅ j.obj M))
  (hz : ∀ {M N} (hM : Q M) (hN : Q N) (n : ℕ) (x : Ext M N n),
    (x.mapExactFunctor G).comp (Ext.mk₀ (z N hN).hom) (add_zero n) =
      (Ext.mk₀ (z M hM).hom).comp (x.mapExactFunctor j) (zero_add n))

include hz ν ht in
/-- A natural exchange followed by isomorphisms compatible with classes is compatible with them. -/
theorem exists_exchange_of_natural :
    ∃ γ : ∀ M, Q M → (T.obj (j'.obj M) ≅ j.obj (t.obj M)),
      ∀ {M N} (hM : Q M) (hN : Q N) (n : ℕ) (y : Ext M N n),
        ((y.mapExactFunctor j').mapExactFunctor T).comp (Ext.mk₀ (γ N hN).hom) (add_zero n) =
          (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor t).mapExactFunctor j) (zero_add n) := by
  refine ⟨fun M hM => ν.app M ≪≫ z _ (ht hM), fun {M N} hM hN n y => ?_⟩
  simp only [Iso.trans_hom, Iso.app_hom, ← Ext.mk₀_comp_mk₀]
  rw [← Ext.comp_assoc_of_third_deg_zero, ExtAction.mapExactFunctor_square j' T t G ν.hom y,
    Ext.comp_assoc_of_third_deg_zero, hz (ht hM) (ht hN) n (y.mapExactFunctor t),
    ← Ext.comp_assoc_of_second_deg_zero]

end Formal

section Natural

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Z.hom] (p : Z ⟶ X) (τ h m : Z ⟶ Z) (hτ : h ≫ m = τ) (t : X ⟶ X) (hm : m ≫ p = p ≫ t)
  (s s' : Γ(Z.left, ⊤)) (hs : m.left.appTop s' = -s)
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

include hτ hm hs in
/-- **The natural part of the exchange**, read at opposite functions. -/
theorem nonempty_sliceImage_comp_pullback_translation_iso :
    Nonempty (sliceImage p s' ⋙ modulePullback τ ≅
      modulePullback t ⋙ sliceImage p s ⋙ modulePullback h) := by
  obtain ⟨κ, -⟩ := exists_cutTarget_iso_of_eq_neg.{u} hs
  have := isIso_cutTargetPullback m s'
  let c : cutTarget s' ⋙ modulePullback m ≅ modulePullback m ⋙ cutTarget s :=
    asIso (cutTargetPullback m s') ≪≫ Functor.isoWhiskerLeft _ κ
  let e : modulePullback p ⋙ modulePullback m ≅ modulePullback t ⋙ modulePullback p :=
    transferPullbackCompIso m p ≪≫ transferPullbackCongr hm ≪≫ (transferPullbackCompIso p t).symm
  exact ⟨Functor.isoWhiskerLeft (sliceImage p s')
      ((transferPullbackCompIso h m ≪≫ transferPullbackCongr hτ).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.associator (modulePullback p) (cutTarget s') (modulePullback m) ≪≫
      Functor.isoWhiskerLeft _ c ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _) (modulePullback h) ≪≫
    Functor.associator _ _ _⟩

end Natural

variable {k R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) (φ : R →ₐ[k] k) {r : R}
  (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  (X : SmoothVariety k) {Y : Over (Spec (CommRingCat.of k))} (hX : X.obj = Y) [Smooth Y.hom]
  [Smooth (Y ⨯ baseOver k R).hom]
  (τ h m : Y ⨯ baseOver k R ⟶ Y ⨯ baseOver k R) [IsIso h.left] (hτ : h ≫ m = τ)
  (hh : rationalSlice φ Y ≫ h = rationalSlice φ Y) (hhs : h ≫ prod.snd = prod.snd)
  (t : Y ⟶ Y) [IsIso t.left] (hm : m ≫ prod.fst = prod.fst ≫ t) {r' : R}
  (hr : m.left.appTop (parameterFunction Y r') = -parameterFunction Y r)
  {F F' : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (Y ⨯ baseOver k R))}
  (hF : sliceImage (prod.fst : Y ⨯ baseOver k R ⟶ _) (parameterFunction Y r) = F)
  (hF' : sliceImage (prod.fst : Y ⨯ baseOver k R ⟶ _) (parameterFunction Y r') = F')
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(modulePullback h).Additive] [PreservesFiniteLimits (modulePullback h)]
  [PreservesFiniteColimits (modulePullback h)]
  [(modulePullback τ).Additive] [PreservesFiniteLimits (modulePullback τ)]
  [PreservesFiniteColimits (modulePullback τ)]
  [(modulePullback t).Additive] [PreservesFiniteLimits (modulePullback t)]
  [PreservesFiniteColimits (modulePullback t)]

include I h0 huniq hd hτ hh hhs hm hr hX hF hF' in
/-- **The exchange of the direct images from the two slices**, compatible with classes. The
functors and the space are given up to equality, to keep them folded. -/
theorem exists_sliceImage_exchange :
    ∃ γ : ∀ M, IsHolonomicDModule M →
        ((modulePullback τ).obj (F'.obj M) ≅ F.obj ((modulePullback t).obj M)),
      ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
        (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
        ((y.mapExactFunctor F').mapExactFunctor (modulePullback τ)).comp
            (Ext.mk₀ (γ N hN).hom) (add_zero n) =
          (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor (modulePullback t)).mapExactFunctor F)
            (zero_add n) := by
  subst hX hF hF'
  have := enoughInjectives_differentialOperatorSheaf X.obj
  obtain ⟨z, hz⟩ := exists_iso_sliceImage_of_fixed I φ h0 huniq hd X h hh hhs
  obtain ⟨ν⟩ := nonempty_sliceImage_comp_pullback_translation_iso
    (prod.fst : X.obj ⨯ baseOver k R ⟶ _) τ h m
    hτ t hm _ _ hr
  exact exists_exchange_of_natural _ _ _ _ _ ν IsHolonomicDModule
    (fun hM => isHolonomicDModule_transferPullback t hM) z hz

end SatakePackage.LanglandsSatake

end
