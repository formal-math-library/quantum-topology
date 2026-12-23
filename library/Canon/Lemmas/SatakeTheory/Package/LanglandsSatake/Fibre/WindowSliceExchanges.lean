import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutExchange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairSliceFacts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# The exchanges of the slices with products in the system of smooth spaces

External products with the modules of a second space commute with inverse images of the first
factor and with the targets of the cuts, carrying cuts to cuts.  These exchanges are stated here for
the external products of the system of smooth spaces, along the product `p × 1` of a map and at
the function `s` of the first factor.  For the retraction of a window times the parameters onto
its slice the inverse images along the product and the slice images on it are exact and linear.

## Main definitions

* `LanglandsSatake.systemBaseExchange`, `LanglandsSatake.systemCutExchange`

## Main results

* `LanglandsSatake.mapExactFunctor_cut_systemCutExchange`
* `LanglandsSatake.exact_modulePullback_systemPairMap`
* `LanglandsSatake.exact_systemPairSlice`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

section Spaces

variable {T X : SmoothSpace k} (p : T.toOver ⟶ X.toOver) (s : Γ(T.toOver.left, ⊤))
  (Y : SmoothSpace k)

/-- The product of a map with a second space, between the products of the system. -/
abbrev systemPairMap :
    (((smoothExternalSystem k).tensor.obj T).obj Y).toOver ⟶
      (((smoothExternalSystem k).tensor.obj X).obj Y).toOver :=
  Limits.prod.map p (𝟙 Y.toOver)

/-- The projection to the first factor of a product of the system. -/
abbrev systemFst : (((smoothExternalSystem k).tensor.obj T).obj Y).toOver ⟶ T.toOver :=
  prod.fst

/-- A function of the first factor, on the product of the system. -/
abbrev systemPairFunction :
    Γ((((smoothExternalSystem k).tensor.obj T).obj Y).toOver.left, ⊤) :=
  (systemFst Y).left.appTop s

/-- The products of the system are tensor products of inverse images. -/
theorem ext_eq_comp :
    (smoothExternalSystem k).ext T Y =
      (transferBimodule (systemFst Y)).sheafTensorOnSheaves ⋙
        tensorFunctor (((smoothExternalSystem k).tensor.obj T).obj Y).toOver ⋙
          (Functor.whiskeringLeft _ _ _).obj (transferBimodule
            (prod.snd : (((smoothExternalSystem k).tensor.obj T).obj Y).toOver ⟶
              Y.toOver)).sheafTensorOnSheaves :=
  externalProduct_eq_comp Y.toOver

/-- **Products of the system commute with inverse images of the first factor.** -/
def systemBaseExchange :
    modulePullback p ⋙ (smoothExternalSystem k).ext T Y ≅
      (smoothExternalSystem k).ext X Y ⋙
        (Functor.whiskeringRight _ _ _).obj (modulePullback (systemPairMap p Y)) :=
  externalProductBaseExchange p

/-- **Products of the system commute with the targets of the cuts.** -/
def systemCutExchange :
    cutTarget s ⋙ (smoothExternalSystem k).ext T Y ≅
      (smoothExternalSystem k).ext T Y ⋙
        (Functor.whiskeringRight _ _ _).obj (cutTarget (systemPairFunction s Y)) :=
  cutTargetExchangeOf (g := systemFst Y) (ext_eq_comp Y) s

/-- Products carry the cut of a module to the cut of its product, in any system whose products are
tensor products of inverse images. -/
private theorem mapExactFunctor_cut_of_ext_eq (E : ExternalSystem (smoothPullbackSystem k))
    {g : ((E.tensor.obj T).obj Y).toOver ⟶ T.toOver}
    {h : ((E.tensor.obj T).obj Y).toOver ⟶ Y.toOver}
    (e : E.ext T Y = (transferBimodule g).sheafTensorOnSheaves ⋙
      tensorFunctor ((E.tensor.obj T).obj Y).toOver ⋙
        (Functor.whiskeringLeft _ _ _).obj (transferBimodule h).sheafTensorOnSheaves)
    {I : cutTarget s ⋙ E.ext T Y ≅
      E.ext T Y ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget (g.left.appTop s))}
    (hI : I = cutTargetExchangeOf e s) (L : T.Modules) (N : Y.Modules) :
    ((cut.{u} s L).mapExactFunctor ((E.ext T Y).flip.obj N)).comp
        (Ext.mk₀ ((I.hom.app L).app N)) (add_zero 1) =
      cut (g.left.appTop s) (((E.ext T Y).obj L).obj N) :=
  mapExactFunctor_cut_of_eq e s hI L N

/-- **Products of the system carry the cut of a module to the cut of its product.** -/
theorem mapExactFunctor_cut_systemCutExchange (L : T.Modules) (N : Y.Modules) :
    ((cut.{u} s L).mapExactFunctor (((smoothExternalSystem k).ext T Y).flip.obj N)).comp
        (Ext.mk₀ (((systemCutExchange s Y).hom.app L).app N)) (add_zero 1) =
      cut (systemPairFunction s Y) ((((smoothExternalSystem k).ext T Y).obj L).obj N) :=
  mapExactFunctor_cut_of_ext_eq s Y (smoothExternalSystem k) (g := systemFst Y) (ext_eq_comp Y)
    (I := systemCutExchange s Y) rfl L N

/-- **Inverse images along the product of a smooth map are exact and linear.** -/
theorem exact_modulePullback_systemPairMap [Smooth p.left] :
    PreservesFiniteLimits (modulePullback (systemPairMap p Y)) ∧
      PreservesFiniteColimits (modulePullback (systemPairMap p Y)) ∧
      (modulePullback (systemPairMap p Y)).Linear k :=
  let f : T ⟶ X := ⟨p, ‹_›⟩
  ⟨SmoothSpace.preservesFiniteLimits_pullback (SmoothSpace.prodMap f (𝟙 Y)),
    SmoothSpace.preservesFiniteColimits_pullback (SmoothSpace.prodMap f (𝟙 Y)),
    linear_transferPullback _⟩

end Spaces

section Windows

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {R : Type u}
  [CommRing R] [Algebra k R] [Algebra.Smooth k R] (a b : ℕ) (σ r : R) (φ : R →ₐ[k] k)

omit [CharZero k] in
/-- **The retraction of a window times the parameters onto its slice is smooth.** -/
theorem smooth_windowRetraction :
    Smooth (sliceRetraction (familyShiftIso ρ a b σ) φ).left :=
  MorphismProperty.of_isPullback
    (isPullback_sliceRetraction (X := graphVariety ρ a b) (familyShiftIso ρ a b σ) φ
      (familyShiftIso_snd ρ a b σ)).flip (parameterVariety k R).property.1

variable [Smooth (graphAmbient ρ a b ⨯ baseOver k R).hom]

/-- **The slice images on the products of a window times the parameters are exact and linear**, in
the system of smooth spaces. -/
theorem exact_systemPairSlice :
    let T : SmoothSpace k := ⟨graphAmbient ρ a b ⨯ baseOver k R, inferInstance⟩
    let X : SmoothSpace k := ⟨graphAmbient ρ a b, smooth_graphAmbient ρ a b⟩
    let Y : SmoothSpace k := ⟨graphAmbient ρ 0 a, smooth_graphAmbient ρ 0 a⟩
    let p : T.toOver ⟶ X.toOver := sliceRetraction (familyShiftIso ρ a b σ) φ
    let F := modulePullback (systemPairMap p Y) ⋙
      cutTarget (systemPairFunction (T := T) (parameterFunction (graphAmbient ρ a b) r) Y)
    PreservesFiniteLimits (modulePullback (systemPairMap p Y)) ∧
      PreservesFiniteColimits (modulePullback (systemPairMap p Y)) ∧
      (modulePullback (systemPairMap p Y)).Linear k ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧ F.Additive ∧ F.Linear k := by
  intro T X Y p F
  have : Smooth p.left := smooth_windowRetraction ρ a b σ φ
  obtain ⟨h₁, h₂, h₃⟩ := exact_modulePullback_systemPairMap p Y
  have : Smooth ((graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a).hom :=
    (T.prod Y).smooth
  have : Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom := (X.prod Y).smooth
  have : Smooth ((graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) ⨯ baseOver k R).hom :=
    (SmoothSpace.prod (X.prod Y) ⟨baseOver k R, (parameterVariety k R).property.1⟩).smooth
  exact ⟨h₁, h₂, h₃, exact_sliceImage_pairSlice ρ a b σ φ (r := r)⟩

end Windows

end SatakePackage.LanglandsSatake

end
