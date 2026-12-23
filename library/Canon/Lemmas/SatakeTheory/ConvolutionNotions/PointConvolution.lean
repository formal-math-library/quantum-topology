/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.BasePointUnit
import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveLeft
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.LoopOrbit

/-!
# Convolution with a delta module

Let `δ_g` be the delta module at the lattice of a loop `g` of level `N` and `B` a module on the
window of level `a` that is invariant under the jets. Then the twisted exterior product of `δ_g`
and `B` is the image of `B` under `v ↦ (g Λ₀, g v)`, so the convolution `δ_g ⋆ B` is the translate
of `B` by `g`.

## Main results

* `SatakeTheory.nonempty_twistedProduct_loopPointModule_iso`
* `SatakeTheory.nonempty_convolution_loopPointModule_iso`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakeTheory

section Geometry

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a : ℕ) {N : ℕ} {g : LoopGroup k H k}

/-- The jets times the window, as the orbit of a loop beside the window. -/
abbrev orbitWindow (hg : ρ.IsBounded N g) :
    familySource ρ (JetAlgebra k H (2 * a)) a ⟶ graphAmbient ρ a (a + N) ⨯ ρ.latticeAmbient a k :=
  prod.lift (jetParameter ρ a ≫ loopOrbit ρ a hg) (ρ.ambientProjection a (JetAlgebra k H (2 * a)))

/-- The pairs of `g Λ₀` and a lattice translated by `g`. -/
abbrev loopPair (hg : ρ.IsBounded N g) :
    ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient (a + N) k :=
  prod.lift (toBaseOver _ ≫ ρ.loopPoint (a + N) g) (loopTranslation ρ a hg)

/-- On the orbit of `g` the graphs act as the jets, then `g`. -/
theorem orbitWindow_graphAct (hg : ρ.IsBounded N g) :
    orbitWindow ρ a hg ≫ graphAct ρ a (a + N) = ρ.ambientAction a ≫ loopTranslation ρ a hg := by
  have h : ρ.ambientAction a = prod.lift (jetParameter ρ a ≫ jetGraph ρ a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) ≫ graphAct ρ a a :=
    (lift_translationGraph_act ρ (fun j => ρ.jetMatrix j a)
      fun j => ρ.jetMatrix_rightInverse j a).symm
  have e : jetParameter ρ a ≫ loopOrbit ρ a hg =
      prod.lift (toBaseOver _ ≫ graphPoint ρ a N g hg) (jetParameter ρ a ≫ jetGraph ρ a) ≫
        graphComp ρ a a (a + N) := by
    rw [loopOrbit, rightJetAction, prod.comp_lift_assoc, Category.comp_id, prod.lift_map_assoc,
      Category.comp_id, ← Category.assoc, comp_toBaseOver]
  rw [comp_graphTranslation, h, orbitWindow, e, lift_graphComp_act]

/-- The pair of lattices of a point of the orbit. -/
theorem orbitWindow_graphPair (hg : ρ.IsBounded N g) :
    orbitWindow ρ a hg ≫ graphPair ρ a (a + N) = ρ.ambientAction a ≫ loopPair ρ a hg := by
  rw [graphPair, prod.comp_lift, prod.comp_lift, orbitWindow_graphAct, prod.lift_fst_assoc,
    Category.assoc, loopOrbit_graphLattice]
  congr 1
  rw [← Category.assoc, ← Category.assoc, comp_toBaseOver, comp_toBaseOver]

/-- The pairs are a closed subvariety. -/
theorem isClosedImmersion_loopPair (hg : ρ.IsBounded N g) :
    IsClosedImmersion (loopPair ρ a hg).left := by
  have := isClosedImmersion_loopTranslation ρ a hg
  have := ρ.isProper_latticeAmbient (a + N) k
  have : IsSeparated (prod.snd : pairAmbient ρ (a + N) ⟶ ρ.latticeAmbient (a + N) k).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  have : IsClosedImmersion ((loopPair ρ a hg).left ≫
      (prod.snd : pairAmbient ρ (a + N) ⟶ ρ.latticeAmbient (a + N) k).left) := by
    rw [← Over.comp_left, prod.lift_snd]
    infer_instance
  exact IsClosedImmersion.of_comp _
    (prod.snd : pairAmbient ρ (a + N) ⟶ ρ.latticeAmbient (a + N) k).left

/-- The jets times the window are their product. -/
theorem isIso_jetParameter_lift :
    IsIso (prod.lift (jetParameter ρ a) (ρ.ambientProjection a (JetAlgebra k H (2 * a)))) := by
  have := isIso_familySource_lift ρ (JetAlgebra k H (2 * a)) a
  have h : prod.lift (jetParameter ρ a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) =
      prod.lift (ρ.ambientProjection a (JetAlgebra k H (2 * a)))
        (familyParameter ρ (JetAlgebra k H (2 * a)) a) ≫ (prod.braiding _ _).hom := by
    rw [prod.braiding_hom, prod.comp_lift, prod.lift_snd, prod.lift_fst]
    rfl
  rw [h]
  exact IsIso.comp_isIso' this (prod.braiding _ _).isIso_hom

/-- The orbit times the window is closed. -/
theorem isClosedImmersion_loopOrbit_map (hg : ρ.IsBounded N g) :
    IsClosedImmersion (prod.map (loopOrbit ρ a hg) (𝟙 (ρ.latticeAmbient a k))).left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_prod_map_left (loopOrbit ρ a hg) _ |>.map (Over.forget _))
    (isClosedImmersion_loopOrbit ρ a hg)

/-- The orbit beside the window is the product of the orbit and the window. -/
theorem orbitWindow_eq (hg : ρ.IsBounded N g) : orbitWindow ρ a hg =
    prod.lift (jetParameter ρ a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) ≫
      prod.map (loopOrbit ρ a hg) (𝟙 _) := by
  rw [prod.lift_map, Category.comp_id]

/-- The orbit beside the window is closed. -/
theorem isClosedImmersion_orbitWindow (hg : ρ.IsBounded N g) :
    IsClosedImmersion (orbitWindow ρ a hg).left := by
  have := isIso_jetParameter_lift ρ a
  have := isIso_over_left (prod.lift (jetParameter ρ a)
    (ρ.ambientProjection a (JetAlgebra k H (2 * a))))
  have := isClosedImmersion_loopOrbit_map ρ a hg
  rw [orbitWindow_eq, Over.comp_left]
  infer_instance

end Geometry

/-- The lowest direct image of a generic fibre, for spaces over the base. -/
theorem nonempty_lowest_push_factor_iso_over {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [∀ V : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf V))]
    {S T S₀ T₀ : Over (Spec (CommRingCat.of k))}
    (hS : smoothSeparated k S) (hT : smoothSeparated k T) (hS₀ : smoothSeparated k S₀)
    (hT₀ : smoothSeparated k T₀) [iS : Smooth S.hom] [iT : Smooth T.hom] [iS₀ : Smooth S₀.hom]
    [iT₀ : Smooth T₀.hom]
    (π : S ⟶ T) (γ : S₀ ⟶ S) [IsClosedImmersion γ.left]
    (ι : T₀ ⟶ T) [IsClosedImmersion ι.left] (h : S₀ ⟶ T₀) (hcomm : γ ≫ π = h ≫ ι) (d : ℕ)
    [SmoothOfRelativeDimension d h.left] {K : Type u} [CommRing K] [Algebra k K]
    [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) (q : S₀.left ⟶ Spec (CommRingCat.of K))
    (hq : IsPullback h.left q T₀.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀)} (hM : IsHolonomicDModule M)
    {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S)}
    (eK : K₀ ≅ (pushforwardDModule γ).obj ((modulePullback h).obj M)) :
    Nonempty ((homologyFunctor _ (-(d : ℤ))).obj
        ((directImage π).obj ((singleFunctor _ 0).obj K₀)) ≅ (pushforwardDModule ι).obj M) := by
  obtain ⟨S, rfl⟩ : ∃ S' : SmoothVariety k, S'.obj = S := ⟨⟨S, hS⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T' : SmoothVariety k, T'.obj = T := ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨S₀, rfl⟩ : ∃ S' : SmoothVariety k, S'.obj = S₀ := ⟨⟨S₀, hS₀⟩, rfl⟩
  obtain ⟨T₀, rfl⟩ : ∃ T' : SmoothVariety k, T'.obj = T₀ := ⟨⟨T₀, hT₀⟩, rfl⟩
  obtain ⟨π, rfl⟩ : ∃ π' : S ⟶ T, π'.hom = π := ⟨ObjectProperty.homMk π, rfl⟩
  obtain ⟨γ, rfl⟩ : ∃ γ' : S₀ ⟶ S, γ'.hom = γ := ⟨ObjectProperty.homMk γ, rfl⟩
  obtain ⟨ι, rfl⟩ : ∃ ι' : T₀ ⟶ T, ι'.hom = ι := ⟨ObjectProperty.homMk ι, rfl⟩
  obtain ⟨h, rfl⟩ : ∃ h' : S₀ ⟶ T₀, h'.hom = h := ⟨ObjectProperty.homMk h, rfl⟩
  obtain rfl : iS = S.property.1 := rfl
  obtain rfl : iT = T.property.1 := rfl
  obtain rfl : iS₀ = S₀.property.1 := rfl
  obtain rfl : iT₀ = T₀.property.1 := rfl
  have : IsClosedImmersion (toSchemeHom γ) := ‹IsClosedImmersion γ.hom.left›
  have : IsClosedImmersion (toSchemeHom ι) := ‹IsClosedImmersion ι.hom.left›
  have : SmoothOfRelativeDimension d (toSchemeHom h) := ‹SmoothOfRelativeDimension d h.hom.left›
  exact (nonempty_lowest_push_factor_iso π γ ι h (ObjectProperty.hom_ext _ hcomm) d ε q hq hM
    eK).2.2

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod
  LanglandsSatake.smooth_rationalPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (a : ℕ) {N : ℕ} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hB : IsHolonomicDModule B)
  (hinv : IsInvariantAlong (ρ.ambientAction a)
    (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B)

include hG P hB hinv in
/-- **The lift of a delta module times `B`** is the image of the inverse image of `B` along the
action of the jets. -/
theorem nonempty_loopPointModule_product_iso [Algebra.Smooth k (JetAlgebra k H (2 * a))] :
    haveI := (smoothSeparated_familySource ρ (JetAlgebra k H (2 * a)) a).1
    haveI := smooth_graphAmbient ρ a (a + N)
    Nonempty (((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj (loopPointModule ρ (a + N) g))).obj B ≅
      (pushforwardDModule (orbitWindow ρ a hg)).obj
        ((modulePullback (ρ.ambientAction a)).obj B)) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := (smoothSeparated_familySource ρ (JetAlgebra k H (2 * a)) a).1
  have := smooth_graphAmbient ρ a (a + N)
  have := smoothOfRelativeDimension_jets hG (2 * a)
  have : Smooth (affineJetScheme k H (2 * a)).hom :=
    SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * a)) _
  let J : SmoothVariety k := ⟨affineJetScheme k H (2 * a), ‹_›,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let i : J ⟶ graphVariety ρ a (a + N) := ObjectProperty.homMk (loopOrbit ρ a hg)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_loopOrbit ρ a hg
  obtain ⟨eD⟩ := nonempty_graphLift_loopPointModule_iso ρ a hG P hg
  obtain ⟨eB⟩ := nonempty_externalProduct_pushforward_structureModule_iso i
    (Y := ambientVariety ρ a) hB
  let θ := prod.lift (jetParameter ρ a) (ρ.ambientProjection a (JetAlgebra k H (2 * a)))
  have := isIso_jetParameter_lift ρ a
  have := isIso_over_left θ
  have := isClosedImmersion_loopOrbit_map ρ a hg
  let M := (modulePullback
    (prod.snd : affineJetScheme k H (2 * a) ⨯ ρ.latticeAmbient a k ⟶ _)).obj B
  obtain ⟨eI⟩ := nonempty_pushforward_pullback_iso θ M
  obtain ⟨eC⟩ := nonempty_pushforwardDModule_comp_iso θ (prod.map (loopOrbit ρ a hg) (𝟙 _))
  obtain ⟨eA⟩ := nonempty_transferPullback_iso_of_isInvariantAlong _ _ hB.1.1 hinv
  let ep : (modulePullback θ).obj M ≅
      (modulePullback (ρ.ambientProjection a (JetAlgebra k H (2 * a)))).obj B :=
    (transferPullbackCompIso _ _).app B ≪≫ (transferPullbackCongr (prod.lift_snd _ _)).app B
  exact ⟨((externalProduct _ _).mapIso eD).app _ ≪≫ eB ≪≫
    (pushforwardDModule (prod.map (loopOrbit ρ a hg) (𝟙 _))).mapIso eI.symm ≪≫ eC.app _ ≪≫
    (pushforwardDModule _).mapIso (ep ≪≫ eA.symm) ≪≫
    eqToIso (congrArg (fun f => (pushforwardDModule f).obj
      ((modulePullback (ρ.ambientAction a)).obj B)) (orbitWindow_eq ρ a hg).symm)⟩

include hG P hB hinv in
/-- **The twisted exterior product with a delta module** is the image of `B` under
`v ↦ (g Λ₀, g v)`. -/
theorem nonempty_twistedProduct_loopPointModule_iso :
    Nonempty (((twistedProduct ρ a (a + N)).obj (loopPointModule ρ (a + N) g)).obj B ≅
      (pushforwardDModule (loopPair ρ a hg)).obj B) := by
  let : ∀ V : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf V)) :=
    fun _ => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  let K := JetAlgebra k H (2 * a)
  have : Algebra.Smooth k K := JetAlgebra.smooth k H (2 * a)
  have : IsDomain K := JetAlgebra.isDomain_of_smooth k H (2 * a)
  have hd := smoothOfRelativeDimension_jets hG (2 * a)
  have := smooth_graphAmbient ρ a (a + N)
  have hGa := smoothSeparated_graphAmbient ρ a (a + N)
  have hWa := smoothSeparated_latticeAmbient ρ a
  have hWb := smoothSeparated_latticeAmbient ρ (a + N)
  have hF := smoothSeparated_familySource ρ K a
  have := hF.1
  have hq : IsPullback (ρ.ambientAction a).left (ρ.latticeAmbient a K).hom
      (ρ.latticeAmbient a k).hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    isPullback_familyMap ρ a (Algebra.ofId k K) (fun j => ρ.jetMatrix j a)
      fun j => ρ.jetMatrix_rightInverse j a
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (ρ.ambientAction a).left :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (jetsDimension k H (2 * a))
    MorphismProperty.of_isPullback hq.flip hd
  have := isClosedImmersion_orbitWindow ρ a hg
  have := isClosedImmersion_loopPair ρ a hg
  obtain ⟨e⟩ := nonempty_loopPointModule_product_iso hG P ρ a hg hB hinv
  obtain ⟨t⟩ := nonempty_lowest_push_factor_iso_over (smoothSeparated_prod hGa hWa)
    (smoothSeparated_prod hWb hWb) hF hWa (graphPair ρ a (a + N)) (orbitWindow ρ a hg)
    (loopPair ρ a hg) (ρ.ambientAction a) (orbitWindow_graphPair ρ a hg)
    (jetsDimension k H (2 * a)) (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a))
    (ρ.latticeAmbient a K).hom hq hB e
  have hT : twistedProduct ρ a (a + N) = graphLift ρ a (a + N) ⋙
      externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k) ⋙
        (Functor.whiskeringRight _ _ _).obj (pairDescent ρ a (a + N)) := rfl
  rw [hT]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  rw [pairDescent, Functor.comp_obj, Functor.comp_obj]
  exact ⟨t⟩

include hG P hB hinv in
/-- **Convolution with a delta module is translation**: `δ_g ⋆ B = g_* B`, in degree zero. -/
theorem nonempty_convolution_loopPointModule_iso :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    Nonempty (((convolution ρ a (a + N)).obj (loopPointModule ρ (a + N) g)).obj B ≅
      (singleFunctor _ 0).obj ((pushforwardDModule (loopTranslation ρ a hg)).obj B)) := by
  let : ∀ V : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf V)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨t⟩ := nonempty_twistedProduct_loopPointModule_iso hG P ρ a hg hB hinv
  let p : pairAmbient ρ (a + N) ⟶ ρ.latticeAmbient (a + N) k := prod.snd
  have hp : loopPair ρ a hg ≫ p = loopTranslation ρ a hg := prod.lift_snd _ _
  have := isClosedImmersion_loopPair ρ a hg
  have : IsClosedImmersion (loopPair ρ a hg ≫ p).left := by
    rw [hp]
    exact isClosedImmersion_loopTranslation ρ a hg
  obtain ⟨d⟩ := nonempty_directImage_pushforward_iso (loopPair ρ a hg) p B
  have hF : convolution ρ a (a + N) = twistedProduct ρ a (a + N) ⋙
      (Functor.whiskeringRight _ _ _).obj (singleFunctor _ 0 ⋙ directImage p) := rfl
  rw [hF]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  exact ⟨(directImage p).mapIso ((singleFunctor _ 0).mapIso t) ≪≫ d ≪≫
    eqToIso (congrArg (fun f => (singleFunctor _ 0).obj ((pushforwardDModule f).obj B)) hp)⟩

end SatakeTheory

end
