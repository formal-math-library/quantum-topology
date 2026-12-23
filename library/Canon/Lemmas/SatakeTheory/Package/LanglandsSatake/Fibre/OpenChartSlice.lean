import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RationalSliceZeros

/-!
# The fibre of a family where it is a product

Let the restriction of `M` to an open part be `σ_* q^! K` with `σ` a closed immersion and `K` a
module `N` in degree `d`, and let a slice `i` through the open part meet the source of `σ` in a
section of `q`. Then `i^! M` is `σ₀_* N` in degree `d`, `σ₀` the fibre of `σ`; for parameters of
dimension one the cut of the module of `M` is that of the inverse image of `σ₀_* N`.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_iso_of_openChart`
* `LanglandsSatake.nonempty_cutTarget_iso_sliceImage_of_openChart`
* `LanglandsSatake.nonempty_cutTarget_iso_sliceImage_of_parameterChange`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

section General

variable {T₀ T U T₁ V : SmoothVariety k} (i : T₀ ⟶ T) (iU : T₀ ⟶ U) (j : U ⟶ T)
  (hi : iU ≫ j = i) (σ : T₁ ⟶ U) (q : T₁ ⟶ V) (s : V ⟶ T₁) (hs : s ≫ q = 𝟙 V) (σ₀ : V ⟶ T₀)
  [IsClosedImmersion (toSchemeHom σ₀)]
  (hsq : IsPullback (toSchemeHom s) (toSchemeHom σ₀) (toSchemeHom σ) (toSchemeHom iU))
  {M : Hol.{w} T} {K : Hol.{w} V} {d : ℕ}
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  (eK : K.obj ≅ ((singleFunctor _ 0).obj N)⟦-(d : ℤ)⟧)
  (a : (P.holPull j).obj M ≅ (P.holPush σ).obj ((P.holPull q).obj K))

include I hi hs hsq eK a in
/-- **The fibre of a family where it is a product.** -/
theorem nonempty_shriekPullback_iso_of_openChart :
    Nonempty (((P.holPull i).obj M).obj ≅
      (singleFunctor _ (d : ℤ)).obj ((pushforwardDModule σ₀.hom).obj N)) := by
  have := T₀.property.1
  have := V.property.1
  have : IsClosedImmersion σ₀.hom.left := ‹IsClosedImmersion (toSchemeHom σ₀)›
  obtain ⟨c⟩ := I.operations.pullComp iU j
  obtain ⟨b⟩ := I.operations.baseChange s σ₀ σ iU hsq
  obtain ⟨c'⟩ := I.operations.pullComp s q
  obtain ⟨p⟩ := I.operations.pull_id V
  let e : (P.holPull i).obj M ≅ (P.holPush σ₀).obj K :=
    (eqToIso (congrArg P.holPull hi.symm)).app M ≪≫ (c.app M).symm ≪≫
      (P.holPull iU).mapIso a ≪≫ b.app _ ≪≫
      (P.holPush σ₀).mapIso (c'.app K ≪≫ (eqToIso (congrArg P.holPull hs)).app K ≪≫ p.app K)
  obtain ⟨t⟩ := nonempty_directImage_singleObj_iso σ₀.hom N
  exact ⟨(holonomicComplexes T₀.obj).ι.mapIso e ≪≫ (directImage σ₀.hom).mapIso eK ≪≫
    ((directImage σ₀.hom).commShiftIso (-(d : ℤ))).app _ ≪≫ (shiftFunctor _ (-(d : ℤ))).mapIso t ≪≫
      ((singleFunctors _).shiftIso (-(d : ℤ)) (d : ℤ) 0 (by omega)).app _⟩

end General

omit [IsAlgClosed k] in
/-- The inverse image of a module in degree zero, the map and the module given on an equal space. -/
theorem nonempty_shriekPullback_single_iso_of_eq {T₀ T : SmoothVariety k} (i : T₀ ⟶ T)
    {M : Hol.{w} T}
    {A : DerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj))}
    (e : ((P.holPull i).obj M).obj ≅ A)
    {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (eM : M.obj ≅ (singleFunctor _ 0).obj L)
    {Y : Over (Spec (CommRingCat.of k))} {hs : Smooth Y.hom} (hY : T.obj = Y) {i' : T₀.obj ⟶ Y}
    (hi : HEq i.hom i')
    {L' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hL : HEq L L') :
    Nonempty ((shriekPullback i').obj ((singleFunctor _ 0).obj L') ≅ A) := by
  subst hY
  cases hi
  cases hL
  exact ⟨(shriekPullback i.hom).mapIso eM.symm ≪≫ e⟩

section Cut

attribute [local instance] SheafOfModules.hasExt

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] (φ : R →ₐ[k] k) {r : R}
  (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) (X : SmoothVariety k) [Smooth X.obj.hom]
  [Smooth (X.obj ⨯ baseOver k R).hom] {U T₁ V : SmoothVariety k}
  (iU : X ⟶ U) (j : U ⟶ prodVariety X (parameterVariety k R))
  (hi : (iU ≫ j).hom = rationalSlice φ X.obj) (σ : T₁ ⟶ U) (q : T₁ ⟶ V) (s : V ⟶ T₁)
  (hs : s ≫ q = 𝟙 V) (σ₀ : V ⟶ X) [IsClosedImmersion (toSchemeHom σ₀)]
  (hsq : IsPullback (toSchemeHom s) (toSchemeHom σ₀) (toSchemeHom σ) (toSchemeHom iU))
  {M : Hol.{w} (prodVariety X (parameterVariety k R))} {K : Hol.{w} V}
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ baseOver k R))}
  (hL : IsHolonomicDModule L)
  (eM : M.obj ≅ (singleFunctor _ 0).obj L)
  (eK : K.obj ≅ ((singleFunctor _ 0).obj N)⟦-((1 : ℕ) : ℤ)⟧)
  (a : (P.holPull j).obj M ≅ (P.holPush σ).obj ((P.holPull q).obj K))

include I h0 huniq hd hi hs hsq hL eM eK a in
/-- **The cut of the module of a family where it is a product.** -/
theorem nonempty_cutTarget_iso_sliceImage_of_openChart :
    Nonempty ((cutTarget (parameterFunction X.obj r)).obj L ≅
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).obj
        ((pushforwardDModule σ₀.hom).obj N)) := by
  have := V.property.1
  let i : X ⟶ prodVariety X (parameterVariety k R) := ObjectProperty.homMk (rationalSlice φ X.obj)
  obtain ⟨e⟩ := nonempty_shriekPullback_iso_of_openChart I i iU j
    (ObjectProperty.hom_ext _ hi) σ q s hs σ₀ hsq eK a
  obtain ⟨e'⟩ := nonempty_shriekPullback_single_iso_of_eq i e eM (Y := X.obj ⨯ baseOver k R) rfl
    (i' := rationalSlice φ X.obj) HEq.rfl (L' := L) HEq.rfl
  exact nonempty_cutTarget_iso_sliceImage_rationalSlice φ I h0 huniq hd X hL e'

end Cut

section Parameters

attribute [local instance] SheafOfModules.hasExt

variable {R R' : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing R']
  [Algebra k R'] [Algebra.Smooth k R'] (ι : R →ₐ[k] R') (ψ : R' →ₐ[k] k) {r : R}
  (h0 : ψ (ι r) = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = ψ.comp ι)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) (V X : SmoothVariety k)
  [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom]
  (σ : prodVariety V (parameterVariety k R') ⟶ prodVariety X (parameterVariety k R'))
  [IsClosedImmersion (toSchemeHom σ)] (hσ : σ.hom ≫ prod.snd = prod.snd)
  {M : Hol.{w} (prodVariety X (parameterVariety k R))} {K : Hol.{w} V}
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ baseOver k R))}
  (hL : IsHolonomicDModule L)
  (eM : M.obj ≅ (singleFunctor _ 0).obj L)
  (eK : K.obj ≅ ((singleFunctor _ 0).obj N)⟦-((1 : ℕ) : ℤ)⟧)
  (a : (P.holPull (ObjectProperty.homMk (prod.map (𝟙 X.obj) (baseMap k ι)) :
      prodVariety X (parameterVariety k R') ⟶ prodVariety X (parameterVariety k R))).obj M ≅
    (P.holPush σ).obj ((P.holPull (prodVarietyFst V (parameterVariety k R'))).obj K))

include I h0 huniq hd hσ hL eM eK a in
/-- **The cut at a point of the module of a family which is a product over changed parameters**:
the direct image of `N` along the slice of the product. -/
theorem nonempty_cutTarget_iso_sliceImage_of_parameterChange :
    Nonempty ((cutTarget (parameterFunction X.obj r)).obj L ≅
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).obj
        ((pushforwardDModule (rationalSlice ψ V.obj ≫ σ.hom ≫ prod.fst)).obj N)) := by
  let σ₀ : V ⟶ X := ObjectProperty.homMk (rationalSlice ψ V.obj ≫ σ.hom ≫ prod.fst)
  have h : rationalSlice ψ V.obj ≫ σ.hom = σ₀.hom ≫ rationalSlice ψ X.obj :=
    rationalSlice_comp_eq ψ _ hσ
  have hsq := isPullback_rationalSlice ψ σ.hom hσ σ₀.hom h
  have : IsClosedImmersion (toSchemeHom σ₀) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq ‹IsClosedImmersion (toSchemeHom σ)›
  let iU : X ⟶ prodVariety X (parameterVariety k R') :=
    ObjectProperty.homMk (rationalSlice ψ X.obj)
  let j : prodVariety X (parameterVariety k R') ⟶ prodVariety X (parameterVariety k R) :=
    ObjectProperty.homMk (prod.map (𝟙 X.obj) (baseMap k ι))
  let t : V ⟶ prodVariety V (parameterVariety k R') :=
    ObjectProperty.homMk (rationalSlice ψ V.obj)
  exact nonempty_cutTarget_iso_sliceImage_of_openChart I (ψ.comp ι) h0 huniq hd X iU j
    (triangle_of_heq (rationalSlice_comp_parameterChange ι ψ X.obj) (by exact rfl) (by exact rfl)
      (by exact rfl) (by exact HEq.rfl) (by exact HEq.rfl) (by exact HEq.rfl)) σ
    (prodVarietyFst V (parameterVariety k R')) t
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _)) σ₀ hsq hL eM eK a

end Parameters

end SatakePackage.LanglandsSatake

end
