import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericGysin
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionExchange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceImageClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceMapsBijective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationShear

/-!
# Automorphisms of a product that fix a slice

Let an automorphism of the product with the parameters keep the parameters and fix the slice at
the only zero of `r`.  The inverse image along it of the direct image from the slice has the same
left inverse as that direct image, so on holonomic modules the two are isomorphic, by isomorphisms
that carry the classes moved by one to those moved by the other.

## Main results

* `LanglandsSatake.nonempty_leftInverse_of_fixed`: the left inverse.
* `LanglandsSatake.exists_iso_sliceImage_of_fixed`: the isomorphisms.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section

variable {k R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) (φ : R →ₐ[k] k) {r : R}
  (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  (X : SmoothVariety k) [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom]
  (h : X.obj ⨯ baseOver k R ⟶ X.obj ⨯ baseOver k R) [IsIso h.left]
  (hh : rationalSlice φ X.obj ≫ h = rationalSlice φ X.obj) (hhs : h ≫ prod.snd = prod.snd)

include I h0 huniq hd hh in
/-- **The left inverse survives an automorphism fixing the slice.** -/
theorem nonempty_leftInverse_of_fixed :
    Nonempty ((sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r) ⋙
        modulePullback h) ⋙ singleFunctor _ 0 ⋙ derivedInverseImage (rationalSlice φ X.obj) ⋙
          shiftFunctor _ (-1 : ℤ) ≅ singleFunctor _ 0) := by
  obtain ⟨η⟩ := nonempty_sliceImage_leftInverse I φ h0 huniq hd X
  let G := sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)
  let S := singleFunctor
    (SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ baseOver k R))) 0
  let Li := derivedInverseImage (rationalSlice φ X.obj)
  have hb : ∀ M, TStructure.t.bounded (S.obj M) := fun M => ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
  let L := ObjectProperty.lift _ S hb
  let ε : S ≅ L ⋙ TStructure.t.bounded.ι := (ObjectProperty.liftCompιIso _ _ hb).symm
  let κ : (S ⋙ derivedInverseImage h) ⋙ Li ≅ S ⋙ Li :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerRight ε _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft L (derivedInverseImageCompIso (rationalSlice φ X.obj) h) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ε.symm _ ≪≫
      Functor.isoWhiskerLeft S (eqToIso (congrArg _ hh))
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G
    ((Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerRight (derivedInverseImageSingleIso h 0).symm Li ≪≫
        κ) (shiftFunctor _ (-1 : ℤ)) ≪≫ Functor.associator _ _ _) ≪≫ η⟩

end

section Projection

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]

omit [Algebra.Smooth k R] in
/-- The identity of the parameters changes nothing. -/
theorem comp_baseMap_id {Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ baseOver k R) :
    f ≫ baseMap k (AlgHom.id k R) = f := by
  rw [show baseMap k (AlgHom.id k R) = 𝟙 _ from Over.OverMorphism.ext (Spec.map_id _),
    Category.comp_id]

/-- The projection after an automorphism of the product is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_comp_fst {X : SmoothVariety k}
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
    (h : X.obj ⨯ baseOver k R ⟶ X.obj ⨯ baseOver k R) [IsIso h.left] :
    SmoothOfRelativeDimension 1 (h ≫ (prod.fst : X.obj ⨯ baseOver k R ⟶ _)).left := by
  have : SmoothOfRelativeDimension 1 (prod.fst : X.obj ⨯ baseOver k R ⟶ _).left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_prodVariety X (parameterVariety k R)).flip hd
  exact (inferInstance : SmoothOfRelativeDimension (0 + 1)
    (h.left ≫ (prod.fst : X.obj ⨯ baseOver k R ⟶ _).left))

/-- The slice has codimension one. -/
theorem dimensionPairLocus_rationalSlice [CharZero k] {X : SmoothVariety k} [Smooth X.obj.hom]
    [Smooth (X.obj ⨯ baseOver k R).hom] (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
    (φ : R →ₐ[k] k) (p : ℕ × ℕ)
    (hp : dimensionPairLocus (rationalSlice φ X.obj) p ≠ ⊥) : (p.1 : ℤ) - p.2 = -1 := by
  have : SmoothOfRelativeDimension 1 (prod.fst : X.obj ⨯ baseOver k R ⟶ _).left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_prodVariety X (parameterVariety k R)).flip hd
  obtain ⟨x, h₁, h₂⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hp
  have hx : (prod.fst : X.obj ⨯ baseOver k R ⟶ _).left ((rationalSlice φ X.obj).left x) = x :=
    congrArg (fun f : X.obj ⟶ X.obj => f.left x) (prod.lift_fst (𝟙 X.obj) _)
  have h₃ : (rationalSlice φ X.obj).left x ∈
      (prod.fst : X.obj ⨯ baseOver k R ⟶ _).left ⁻¹ᵁ dimensionLocus X.obj p.1 := by
    show _ ∈ dimensionLocus X.obj p.1
    rw [hx]
    exact h₁
  rw [dimensionLocus_unique h₂ (preimage_dimensionLocus_le_add
    (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (d := 1) p.1 h₃)]
  push_cast
  ring

end Projection

section LeftInverse

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Y : SmoothVariety k}
  [Smooth X.obj.hom] [Smooth Y.obj.hom] (i : X ⟶ Y) [IsClosedImmersion (toSchemeHom i)]
  [PreservesFiniteLimits (pushforwardDModule i.hom)]
  [PreservesFiniteColimits (pushforwardDModule i.hom)]
  {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] (hZ : Y.obj = Z) (i₀ : X.obj ⟶ Z)
  (hi₀ : i.hom ≫ eqToHom hZ = i₀)
  (hc : ∀ p : ℕ × ℕ, dimensionPairLocus i₀ p ≠ ⊥ → (p.1 : ℤ) - p.2 = -1)
  (G G' : SheafOfModules.{u} (differentialOperatorSheaf X.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z))
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  (η : G ⋙ singleFunctor _ 0 ⋙ derivedInverseImage i₀ ⋙ shiftFunctor _ (-1 : ℤ) ≅
    singleFunctor _ 0)
  (η' : G' ⋙ singleFunctor _ 0 ⋙ derivedInverseImage i₀ ⋙ shiftFunctor _ (-1 : ℤ) ≅
    singleFunctor _ 0)
  (he : ∀ M, IsHolonomicDModule M → Nonempty (G.obj M ≅ (pushforwardDModule i₀).obj M))
  (he' : ∀ M, IsHolonomicDModule M → Nonempty (G'.obj M ≅ (pushforwardDModule i₀).obj M))

include I hZ hi₀ hc η η' he he' in
omit [IsAlgClosed k] in
/-- Two functors that are the direct image from a closed subscheme on holonomic modules and have
the inverse image as left inverse agree there, with their classes. The space of the values is
given up to equality, to keep it folded. -/
theorem exists_iso_of_pushforward_of_leftInverse :
    ∃ z : ∀ M, IsHolonomicDModule M → (G.obj M ≅ G'.obj M),
      ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
        (hN : IsHolonomicDModule N) (n : ℕ) (x : Ext M N n),
        (x.mapExactFunctor G).comp (Ext.mk₀ (z N hN).hom) (add_zero n) =
          (Ext.mk₀ (z M hM).hom).comp (x.mapExactFunctor G') (zero_add n) := by
  subst hZ
  rw [eqToHom_refl, Category.comp_id] at hi₀
  subst hi₀
  let D := DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))
  let := Pretriangulated.shiftFunctorCommShift D (-1 : ℤ)
  have := Pretriangulated.isTriangulated_shiftFunctor (C := D) (-1 : ℤ)
  let S := shiftFunctor D (-1 : ℤ)
  have b₀ := fun {A B} {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
      (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N)
      (a : A ≅ (pushforwardDModule i.hom).obj M) (b : B ≅ (pushforwardDModule i.hom).obj N) =>
    bijective_derivedInverseImage_map_of_iso_push I i (-1) hc
      (L := ⟨_, holonomicComplexes_single _ hM⟩) (L' := ⟨_, holonomicComplexes_single _ hN⟩)
      ((singleFunctor _ 0).mapIso a ≪≫ (nonempty_directImage_singleObj_iso i.hom M).some.symm)
      ((singleFunctor _ 0).mapIso b ≪≫ (nonempty_directImage_singleObj_iso i.hom N).some.symm)
  let e := fun M hM => (he M hM).some
  let e' := fun M hM => (he' M hM).some
  exact exists_iso_mapExactFunctor G G' (derivedInverseImage i.hom ⋙ S) η η' IsHolonomicDModule
    (fun {M N} hM hN n f g hfg => (bijective_derivedInverseImage_map_pushforward I i (-1) hc hM hN
      (e M hM) (e' N hN) n).1 (S.map_injective hfg))
    (fun {M} hM y => by
      obtain ⟨z, hz⟩ := S.map_surjective y
      exact ((b₀ hM hM (e M hM) (e' M hM)).2 z).imp fun f hf => (congrArg S.map hf).trans hz)
    (fun {M} hM y => by
      obtain ⟨z, hz⟩ := S.map_surjective y
      exact ((b₀ hM hM (e' M hM) (e M hM)).2 z).imp fun f hf => (congrArg S.map hf).trans hz)
    (fun {M} hM f g hfg => (b₀ hM hM (e M hM) (e M hM)).1 (S.map_injective hfg))
    (fun {M} hM f g hfg => (b₀ hM hM (e' M hM) (e' M hM)).1 (S.map_injective hfg))

end LeftInverse

section Pushforward

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Y : SmoothVariety k}
  [Smooth X.obj.hom] [Smooth Y.obj.hom] (i : X ⟶ Y) [IsClosedImmersion (toSchemeHom i)]
  (s : Γ(Y.obj.left, ⊤)) (hs : toSchemeHom i ⁻¹ᵁ Y.obj.left.basicOpen s = ⊥)
  (hscov : ∀ x : point ⟶ Y, pointImage x ∉ Y.obj.left.basicOpen s → ∃ x', x' ≫ i = x)
  (g : Y.obj ⟶ Y.obj) (hgs : g.left.appTop s = s) (q : Y.obj ⟶ X.obj)
  (p : Y ⟶ X) (hp : g ≫ q = p.hom) [SmoothOfRelativeDimension 1 (toSchemeHom p)]
  (hip : i ≫ p = 𝟙 X) {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  (hM : IsHolonomicDModule M)

include I hs hscov hgs hp hip hM in
/-- The inverse image along an automorphism of a cut read by a projection is the direct image from
the zeros, when the projection after the automorphism retracts them. -/
theorem nonempty_pullback_sliceImage_iso_pushforward :
    Nonempty ((modulePullback g).obj ((sliceImage q s).obj M) ≅
      (pushforwardDModule i.hom).obj M) := by
  have : Smooth p.hom.left :=
    haveI : SmoothOfRelativeDimension 1 p.hom.left := ‹SmoothOfRelativeDimension 1 (toSchemeHom p)›
    SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨e⟩ := nonempty_holPull_section_iso I i p hip 1 (holonomicComplexes_single _ hM)
  have hK := isHolonomicDModule_transferPullback p.hom hM
  have := mono_localisationUnit_of_shriekPullback I i s hs hscov hK e
  obtain ⟨a⟩ := nonempty_cutTarget_iso_pushforward I i s hs hscov hK e
  have := isIso_cutTargetPullback g s
  let K := (modulePullback g).obj ((modulePullback q).obj M)
  let c : K ≅ (modulePullback p.hom).obj M :=
    (transferPullbackCompIso g q ≪≫ transferPullbackCongr hp).app M
  let e₁ : (modulePullback g).obj ((cutTarget s).obj ((modulePullback q).obj M)) ≅
      (cutTarget (g.left.appTop s)).obj K :=
    (asIso (cutTargetPullback g s)).app ((modulePullback q).obj M)
  let e₂ : (cutTarget (g.left.appTop s)).obj K ≅ (cutTarget s).obj K :=
    eqToIso (congrArg (fun t => (cutTarget t).obj K) hgs)
  exact ⟨e₁ ≪≫ e₂ ≪≫ (cutTarget s).mapIso c ≪≫ a⟩

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The comparison of a cut with a direct image at another spelling of the space. -/
theorem nonempty_pullback_sliceImage_iso_of_eq {T Z W : Over (Spec (CommRingCat.of k))}
    [Smooth T.hom] [Smooth Z.hom] [Smooth W.hom] (e : Z = W) {g : Z ⟶ Z} {g' : W ⟶ W}
    (hg : HEq g g') {q : Z ⟶ T} {q' : W ⟶ T} (hq : HEq q q') {s : Γ(Z.left, ⊤)}
    {s' : Γ(W.left, ⊤)} (hs : HEq s s') {i : T ⟶ Z} {i' : T ⟶ W} (hi : HEq i i')
    {M : SheafOfModules.{u} (differentialOperatorSheaf T)}
    (H : Nonempty ((modulePullback g).obj ((sliceImage q s).obj M) ≅
      (pushforwardDModule i).obj M)) :
    Nonempty ((modulePullback g').obj ((sliceImage q' s').obj M) ≅
      (pushforwardDModule i').obj M) := by
  subst e
  cases hg; cases hq; cases hs; cases hi
  exact H

end Pushforward

section

variable {k R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) (φ : R →ₐ[k] k) {r : R}
  (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  (X : SmoothVariety k) [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom]
  (h : X.obj ⨯ baseOver k R ⟶ X.obj ⨯ baseOver k R) [IsIso h.left]
  (hh : rationalSlice φ X.obj ≫ h = rationalSlice φ X.obj) (hhs : h ≫ prod.snd = prod.snd)

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)

include I h0 huniq hd hh hhs hM in
/-- The inverse image along the automorphism of the direct image from the slice is the direct
image along the slice. -/
theorem nonempty_iso_pushforward_of_fixed :
    Nonempty ((modulePullback h).obj ((sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
        (parameterFunction X.obj r)).obj M) ≅
      (pushforwardDModule (rationalSlice φ X.obj)).obj M) := by
  let S := parameterVariety k R
  let i : X ⟶ prodVariety X S := ObjectProperty.homMk (rationalSlice φ X.obj)
  let p : prodVariety X S ⟶ X := ObjectProperty.homMk (h ≫ prod.fst)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  have := (prodVariety X S).property.1
  have : SmoothOfRelativeDimension 1 (toSchemeHom p) := smoothOfRelativeDimension_comp_fst hd h
  have hip : i ≫ p = 𝟙 X := ObjectProperty.hom_ext _
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.fst) hh).trans (prod.lift_fst _ _)))
  have H := nonempty_pullback_sliceImage_iso_pushforward I i (parameterFunction X.obj r)
    (preimage_rationalSlice_basicOpen φ h0 X.obj) (exists_comp_rationalSlice_eq φ huniq X) h
    (appTop_parameterFunction (AlgHom.id k R) h
      (hhs.trans (comp_baseMap_id prod.snd).symm) r) prod.fst p rfl hip hM
  exact nonempty_pullback_sliceImage_iso_of_eq (Z := (prodVariety X S).obj)
    (W := X.obj ⨯ baseOver k R) rfl (g := h) (g' := h) HEq.rfl (q := prod.fst) (q' := prod.fst)
    HEq.rfl (s' := parameterFunction X.obj r) HEq.rfl
    (i' := rationalSlice φ X.obj) HEq.rfl H

variable [(sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).Additive]
  [PreservesFiniteLimits
    (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r))]
  [PreservesFiniteColimits
    (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r))]
  [(modulePullback h).Additive] [PreservesFiniteLimits (modulePullback h)]
  [PreservesFiniteColimits (modulePullback h)]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]

include I h0 huniq hd hh hhs in
/-- **The isomorphisms with the direct image from the slice**, compatible with classes. -/
theorem exists_iso_sliceImage_of_fixed :
    ∃ z : ∀ M, IsHolonomicDModule M →
        ((sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r) ⋙
          modulePullback h).obj M ≅
        (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).obj M),
      ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
        (hN : IsHolonomicDModule N) (n : ℕ) (x : Ext M N n),
        (x.mapExactFunctor (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
            (parameterFunction X.obj r) ⋙ modulePullback h)).comp
            (Ext.mk₀ (z N hN).hom) (add_zero n) =
          (Ext.mk₀ (z M hM).hom).comp (x.mapExactFunctor (sliceImage
            (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r))) (zero_add n) := by
  obtain ⟨η⟩ := nonempty_leftInverse_of_fixed I φ h0 huniq hd X h hh
  obtain ⟨η'⟩ := nonempty_sliceImage_leftInverse I φ h0 huniq hd X
  let i : X ⟶ prodVariety X (parameterVariety k R) := ObjectProperty.homMk (rationalSlice φ X.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  have := (prodVariety X (parameterVariety k R)).property.1
  obtain ⟨_, _⟩ : PreservesFiniteLimits (pushforwardDModule i.hom) ∧
      PreservesFiniteColimits (pushforwardDModule i.hom) :=
    (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion
      i.hom).preservesFiniteLimits_colimits_embeddingImage (toSchemeHom i).isClosedEmbedding
  let S : SheafOfModules.{u} (differentialOperatorSheaf X.obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ baseOver k R)) :=
    sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)
  have : PreservesFiniteLimits (S ⋙ modulePullback h) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (S ⋙ modulePullback h) := comp_preservesFiniteColimits _ _
  exact exists_iso_of_pushforward_of_leftInverse I i (Z := X.obj ⨯ baseOver k R) rfl
    (rationalSlice φ X.obj) (Category.comp_id _) (dimensionPairLocus_rationalSlice (X := X) hd φ)
    (S ⋙ modulePullback h) S η η'
    (fun M hM => nonempty_iso_pushforward_of_fixed I φ h0 huniq hd X h hh hhs hM)
    (fun M hM => nonempty_sliceImage_iso_pushforward I φ h0 huniq hd X hM)

end

end SatakePackage.LanglandsSatake

end
