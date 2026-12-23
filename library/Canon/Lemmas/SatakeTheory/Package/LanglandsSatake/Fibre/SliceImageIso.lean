import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LevelZeroProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceExchange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceImageClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapUnits
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightProductClasses

/-!
# Direct images from a slice read through an isomorphism with a product

Let `U` be an isomorphism of `Z` with the product of `X` with a curve of parameters and `γ` the
map from `X` to `Z` that `U` carries to the slice at a rational point, the only zero of the
function `r`. The direct image from the slice along `U ≫ fst` at `U^* r` is then that along the
projection followed by inverse image along `U`: it is exact and linear, on holonomic modules it is
the direct image along `γ`, and it is bijective on their classes.

## Main results

* `LanglandsSatake.exact_sliceImage_iso`
* `LanglandsSatake.nonempty_sliceImage_iso_pushforward_of_iso`
* `LanglandsSatake.bijective_mapExactFunctor_sliceImage_iso`
-/

noncomputable section

universe w u w₁ w₂ v₁ v₂ u₁ u₂

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- Isomorphic exact functors are bijective on the same classes. -/
theorem bijective_mapExactFunctor_of_natIso {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [EnoughInjectives C] [HasExt.{w₁} C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    [HasExt.{w₂} D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ≅ G) {X Y : C} {n : ℕ}
    (h : Function.Bijective fun a : Ext.{w₁} X Y n => a.mapExactFunctor F) :
    Function.Bijective fun a : Ext.{w₁} X Y n => a.mapExactFunctor G := by
  refine ⟨fun a a' ha => h.1 ?_, surjective_mapExactFunctor_of_natIso e h.2⟩
  have hn := ExtExternal.mapExactFunctor_naturality e.hom a
  have hn' := ExtExternal.mapExactFunctor_naturality e.hom a'
  dsimp only at ha ⊢
  rw [ha, ← hn'] at hn
  have h' := congrArg (fun c => c.comp (Ext.mk₀ (e.inv.app Y)) (add_zero n)) hn
  simpa using h'

attribute [local instance] SheafOfModules.hasExt

section Iso

variable {k : Type u} [Field k] [CharZero k] {Z W : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth W.hom] (U : Z ≅ W)

/-- Inverse image along an isomorphism undoes the pushforward along it. -/
theorem nonempty_pullback_pushforward_iso (N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    Nonempty ((modulePullback U.hom).obj ((pushforwardDModule U.hom).obj N) ≅ N) := by
  have : IsIso U.hom.left := inferInstanceAs (IsIso ((Over.forget _).map U.hom))
  have := isEquivalence_modulePullback_of_isIso U.hom
  let c := (modulePullback U.hom).objObjPreimageIso N
  obtain ⟨e⟩ := nonempty_pushforward_pullback_iso U.hom ((modulePullback U.hom).objPreimage N)
  exact ⟨(modulePullback U.hom).mapIso ((pushforwardDModule U.hom).mapIso c.symm ≪≫ e) ≪≫ c⟩

end Iso

variable {k R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] (X : SmoothVariety k) [Smooth X.obj.hom]
  [Smooth (X.obj ⨯ baseOver k R).hom] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  (U : Z ≅ X.obj ⨯ baseOver k R) {p' : Z ⟶ X.obj} (hp : U.hom ≫ prod.fst = p') {r : R}
  {s' : Γ(Z.left, ⊤)} (hs : U.hom.left.appTop (parameterFunction X.obj r) = s')

omit [IsAlgClosed k] [Algebra.Smooth k R] in
include hp hs in
/-- **The direct image from a slice through an isomorphism** is that along the projection followed
by inverse image. -/
theorem nonempty_sliceImage_comp_pullback_iso :
    Nonempty (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r) ⋙
      modulePullback U.hom ≅ sliceImage p' s') :=
  ⟨sliceImageExchange (hp.trans (Category.comp_id _).symm) hs ≪≫
    Functor.isoWhiskerRight (transferPullbackIdIso X.obj) _ ≪≫ Functor.leftUnitor _⟩

omit [IsAlgClosed k] in
include U hp hs in
/-- **It is exact and linear.** -/
theorem exact_sliceImage_iso :
    PreservesFiniteLimits (sliceImage p' s') ∧ PreservesFiniteColimits (sliceImage p' s') ∧
      (sliceImage p' s').Additive ∧ (sliceImage p' s').Linear k := by
  obtain ⟨_, _, _, _⟩ := exact_sliceImage_parameterFunction X r
  have : IsIso U.hom.left := inferInstanceAs (IsIso ((Over.forget _).map U.hom))
  have := isEquivalence_modulePullback_of_isIso U.hom
  have : (modulePullback U.hom).Linear k := linear_transferPullback U.hom
  obtain ⟨i⟩ := nonempty_sliceImage_comp_pullback_iso X U hp hs
  have : PreservesFiniteLimits (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
      (parameterFunction X.obj r) ⋙ modulePullback U.hom) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
      (parameterFunction X.obj r) ⋙ modulePullback U.hom) := comp_preservesFiniteColimits _ _
  exact ⟨preservesFiniteLimits_of_natIso i, preservesFiniteColimits_of_natIso i,
    Functor.additive_of_iso i, Functor.linear_of_iso k i⟩

variable [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) (φ : R →ₐ[k] k)
  (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)

include I h0 huniq hd hp hs in
/-- **On holonomic modules it is the direct image along the slice.** -/
theorem nonempty_sliceImage_iso_pushforward_of_iso (γ : X.obj ⟶ Z) [IsClosedImmersion γ.left]
    (hγ : γ ≫ U.hom = rationalSlice φ X.obj)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M) :
    Nonempty ((sliceImage p' s').obj M ≅ (pushforwardDModule γ).obj M) := by
  obtain ⟨i⟩ := nonempty_sliceImage_comp_pullback_iso X U hp hs
  obtain ⟨a⟩ := nonempty_sliceImage_iso_pushforward I φ h0 huniq hd X hM
  have : IsIso U.hom.left := inferInstanceAs (IsIso ((Over.forget _).map U.hom))
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso γ U.hom
  obtain ⟨d⟩ := nonempty_pullback_pushforward_iso U ((pushforwardDModule γ).obj M)
  exact ⟨i.symm.app M ≪≫ (modulePullback U.hom).mapIso
    (a ≪≫ eqToIso (congrArg (fun f => (pushforwardDModule f).obj M) hγ.symm) ≪≫ (c.app M).symm) ≪≫
      d⟩

variable [(sliceImage p' s').Additive] [PreservesFiniteLimits (sliceImage p' s')]
  [PreservesFiniteColimits (sliceImage p' s')]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]

include U I h0 huniq hd hp hs in
/-- **It is bijective on classes of holonomic modules.** -/
theorem bijective_mapExactFunctor_sliceImage_iso
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (n : ℕ) :
    Function.Bijective fun x : Ext M N n => x.mapExactFunctor (sliceImage p' s') := by
  obtain ⟨_, _, _, -⟩ := exact_sliceImage_parameterFunction X r
  have : IsIso U.hom.left := inferInstanceAs (IsIso ((Over.forget _).map U.hom))
  have := isEquivalence_modulePullback_of_isIso U.hom
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (X.obj ⨯ baseOver k R))
  obtain ⟨i⟩ := nonempty_sliceImage_comp_pullback_iso X U hp hs
  have : PreservesFiniteLimits (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
      (parameterFunction X.obj r) ⋙ modulePullback U.hom) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
      (parameterFunction X.obj r) ⋙ modulePullback U.hom) := comp_preservesFiniteColimits _ _
  refine bijective_mapExactFunctor_of_natIso i ?_
  have e : ∀ x : Ext M N n, x.mapExactFunctor
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r) ⋙
        modulePullback U.hom) =
      (x.mapExactFunctor (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
        (parameterFunction X.obj r))).mapExactFunctor (modulePullback U.hom) := fun x =>
    ExtAction.mapExactFunctor_comp_functor _ _ x
  rw [funext e]
  exact (Functor.mapExt_bijective_of_preservesInjectiveObjects (modulePullback U.hom) _ _ n).comp
    (bijective_mapExactFunctor_sliceImage I φ h0 huniq hd X hM hN n)

end SatakePackage.LanglandsSatake

end
