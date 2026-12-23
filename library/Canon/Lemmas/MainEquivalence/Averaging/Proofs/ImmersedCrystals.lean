import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.MainEquivalence.Averaging.ImmersedImages
import Canon.Lemmas.MainEquivalence.Averaging.QuasicoherentComplexes
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.ProductCrystals
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SupportedComparison

/-!
# Crystals of direct images along immersions

Let `f : X ⟶ Y` be an immersion of smooth schemes of one codimension and `M` a holonomic complex of
D-modules on `X`.  The crystal of its direct image, up to a shift, is the extension by zero of the
crystal of `M`: it restricts to this crystal, and it vanishes off the image of `f`.

## Main results

* `SatakeTheory.MainEquivalence.exists_immersedCrystal`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsSatake
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.ProperComparison (SmoothVariety toSchemeHom)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open DerivedGeometry.SmoothCrystals (fromKFlat)
open LanglandsTheory.Kashiwara (avoiding cutOut_pointRange)
open SatakeTheory.OneLabel (ZeroOver crystalPullback)
open scoped ZeroObject

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {X : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule X.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)}
  (hE : IsCrystalComparison X E)

include hE

/-- **Crystals of complexes without maps from D-modules on a closed subset** vanish over the
subset. -/
theorem zeroOver_of_forall_eq_zero (S : Closeds X.obj.left) {K : DerivedCategory (DModule X.obj)}
    (m : ℤ) [K.IsGE m] (h : ∀ M, dModulesOff X S.compl M →
      ∀ (n : ℤ) (f : (singleFunctor _ n).obj M ⟶ K), f = 0) :
    ZeroOver {a | pointRange a ⊆ S} (E.obj K) := by
  have h0 : IsZero (0 : DerivedCategory (DModule X.obj)) := isZero_zero _
  have : (0 : DerivedCategory (DModule X.obj)).IsGE m :=
    (isGE_iff _ _).2 fun i _ => (homologyFunctor _ i).map_isZero h0
  have hc := hE.isIso_restrictPoints_of_single S (0 : 0 ⟶ K) m fun M hM n =>
    ⟨fun _ _ _ => h0.eq_of_tgt _ _, fun f => ⟨0, (comp_zero).trans (h M hM n f).symm⟩⟩
  have := hE.isEquivalence
  have h1 : IsZero (E.obj 0) := IsZero.of_full_of_faithful_of_isZero E.inv _
    (h0.of_iso (E.asEquivalence.unitIso.app _).symm)
  let G := restrictPointsι (schemePrestack X.obj) (fun a => pointRange a ⊆ S)
    fun f h => (pointRange_subset f).trans h
  have h2 : IsZero ((hoPullback G).obj (E.obj 0)) := isZero_iff_zeroOver_univ.2
    ((zeroOver_pullback_iff (G := G) (O := Set.univ)).2 fun y _ =>
      isZero_iff_zeroOver_univ.1 h1 y trivial)
  have h3 : IsZero ((hoPullback G).obj (E.obj K)) := h2.of_iso (@asIso _ _ _ _ _ hc).symm
  intro y hy
  exact (zeroOver_pullback_iff (G := G) (O := Set.univ)).1 (isZero_iff_zeroOver_univ.1 h3) y
    ⟨trivial, ⟨⟨_, hy⟩, rfl⟩⟩

/-- **Crystals of complexes with cohomology off an open part** vanish over this part. -/
theorem zeroOver_of_isZeroOn {K : DerivedCategory (DModule X.obj)} {U : X.obj.left.Opens}
    (h : ∀ n, IsZeroOn ((homologyFunctor _ n).obj K).obj U) :
    ZeroOver {a | pointRange a ⊆ U} (E.obj K) := fun y hy n =>
  ((hE.vanishesOn_iff (Iso.refl _) U).2 fun n W hW hWU => by
    have : Subsingleton ((SmoothCrystals.openSections hW).obj ((homologyFunctor _ n).obj K)) :=
      h n W hWU
    exact ModuleCat.isZero_of_subsingleton _ : VanishesOn U (E.obj K).as.as).homologyVanishes hy n

end

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w} (DModule X.obj)] [HasDerivedCategory.{w} (DModule Y.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)} [E.IsEquivalence]
  {E' : DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
  (hE' : IsCrystalComparison Y E') (f : X ⟶ Y) [IsImmersion f.hom.left]
  (W : MorphismProperty (isKFlatDModuleComplex Y.obj).FullSubcategory)
  [(fromKFlat Y.obj ⋙ Q).IsLocalization W]
  (i : transferKFlat f.hom ⋙ (fromKFlat X.obj ⋙ Q) ⋙ E ≅ ((fromKFlat Y.obj ⋙ Q) ⋙ E') ⋙
    crystalPullback (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f.hom)))

include hE' W i in
/-- **Crystals of direct images along immersions** are extensions by zero. -/
theorem exists_immersedCrystal {c : ℤ}
    (hc : ∀ p : ℕ × ℕ, dimensionPairLocus f.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = -c)
    {M : DerivedCategory (DModule X.obj)}
    (hM : holonomicComplexes X.obj ((isQuasicoherentDModule X.obj).ι.mapDerivedCategory.obj M)) :
    ∃ K : DerivedCategory (DModule Y.obj),
      Nonempty ((isQuasicoherentDModule Y.obj).ι.mapDerivedCategory.obj K ≅ (directImage f.hom).obj
        (((isQuasicoherentDModule X.obj).ι.mapDerivedCategory.obj M)⟦-c⟧)) ∧
      Nonempty ((crystalPullback (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
        f.hom))).obj (E'.obj K) ≅ E.obj M) ∧
      ZeroOver (avoiding _ {a | pointRange a ⊆ Set.range f.hom.left}) (E'.obj K) := by
  have := X.property.2.2
  have := Y.property.2.2
  let X' : SmoothVariety k := ⟨X.obj, X.property⟩
  let Y' : SmoothVariety k := ⟨Y.obj, Y.property⟩
  let f' : X' ⟶ Y' := ObjectProperty.homMk f.hom
  have : IsImmersion (toSchemeHom f') := ‹IsImmersion f.hom.left›
  have hM' := (holonomicComplexes X.obj).le_shift (-c) _ hM
  have h₁ : directImage f'.hom = directImage f.hom := rfl
  have h₂ : derivedInverseImage f'.hom = derivedInverseImage f.hom := rfl
  have hP := holonomicPreservation.push f' _ hM'
  obtain ⟨K, ⟨e⟩⟩ := exists_mapDerivedCategory_iso hP
  have hK := (holonomicComplexes Y.obj).prop_of_iso e.symm hP
  obtain ⟨j⟩ := nonempty_derivedInverseImage_directImage_iso f' hM' hc
  refine ⟨K, ⟨e ≪≫ (eqToIso h₁).app _⟩,
    nonempty_pullback_iso_of_derivedInverseImage f.hom W i hK.1 hM.1
      ((derivedInverseImage f.hom).mapIso e ≪≫ (eqToIso h₂.symm).app _ ≪≫ j ≪≫
        shiftNegShift _ c), ?_⟩
  have hb := bounded_of_mapDerivedCategory hK.1
  obtain ⟨m, hm⟩ := hb.1
  have : K.IsGE m := hm
  have hU : IsOpen (closure (Set.range f.hom.left))ᶜ := isClosed_closure.isOpen_compl
  refine (zeroOver_avoiding_iff (cutOut_pointRange Y.obj.hom hU) (cutOut_pointRange Y.obj.hom
    f.hom.left.coborderRange.isOpen) (fun g h => (pointRange_subset g).trans h) fun a _ => ?_).2
    ⟨zeroOver_of_isZeroOn hE' (U := ⟨_, hU⟩) fun n => ?_,
      zeroOver_of_forall_eq_zero hE' f.hom.left.coborderRange.compl m fun N hN n => ?_⟩
  · have h := congrArg (pointRange a ⊆ ·) (closure_inter_coborder (s := Set.range f.hom.left))
    exact (iff_of_eq h).symm.trans (Set.subset_inter_iff.trans
      (and_congr_left' (by rw [compl_compl]; rfl)))
  · exact (isZeroOn_homology_directImage f' hM' (U := ⟨_, hU⟩) (Opens.ext
      (Set.eq_empty_of_forall_notMem fun x hx => hx (subset_closure ⟨x, rfl⟩))) n).of_iso
      ((((isQuasicoherentDModule Y.obj).ι.mapDerivedHomologyIso n).app K).symm ≪≫
        (homologyFunctor _ n).mapIso e).symm
  · have hs : singleFunctor (DModule Y.obj) n =
      singleFunctor (isQuasicoherentDModule Y.obj).FullSubcategory n := rfl
    rw [Functor.congr_obj hs N]
    intro φ
    refine (bijective_map_dModule (bounded_singleFunctor_obj
      (C := (isQuasicoherentDModule Y.obj).FullSubcategory) n N) hb).1 ?_
    let H := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
      (toSchemeHom f').coborderRange (differentialOperatorSheaf Y.obj)))
    have hz := supportOutside_single (U := (toSchemeHom f').coborderRange)
      (R := differentialOperatorSheaf Y.obj) (N := N.obj)
      (fun x hx => Semipurity.isZero_stalkAb_of_isZeroOn
        (dModulesOff_iff_isZeroOn.1 (Opens.compl_compl f.hom.left.coborderRange ▸ hN)) hx) n
    have h := eq_zero_of_supportOutside_coborderRange f' hM' ((supportOutside _ _).prop_of_iso
      (((isQuasicoherentDModule Y.obj).ι.mapDerivedCategorySingleFunctor n).app N).symm hz)
      ((isQuasicoherentDModule Y.obj).ι.mapDerivedCategory.map φ ≫ e.hom)
    exact ((cancel_mono e.hom).1 (h.trans zero_comp.symm)).trans
      (Functor.map_zero (isQuasicoherentDModule Y.obj).ι.mapDerivedCategory _ _).symm

end SatakeTheory.MainEquivalence

end
