import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ClosedIntermediate
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.Proofs.ClosedClasses
import Canon.Lemmas.SatakeTheory.Existence.SmoothParts
import Canon.Lemmas.SatakeCategory.SmoothPullbackIntermediate

/-!
# Intermediate extensions along their strata

Let `C` be an irreducible locally closed part, of dimension `d`, of a smooth scheme of dimension
`d'`.  The intermediate extension of the functions on `C`, placed in the degree `m`, has a crystal
whose inverse images along maps with values in `C` are the functions in the degree `m + d - d'`.

## Main results

* `SatakeTheory.MainEquivalence.pullCrystalClass_of_isImmersion`: the inverse image to `C`.
* `SatakeTheory.MainEquivalence.nonempty_hoPull_intermediate_iso`: maps with values in `C`.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry TopologicalSpace InfinityCat
open ClassicalLanglands (IsIntermediateExtensionOfStructure dimensionLocus dimensionPairLocus
  dimensionLocus_eq_top_of_smoothOfRelativeDimension exists_irreducible_smooth_immersion
  preimage_dimensionLocus_le)
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field schemeDeRham structureSheaf underlyingPullback
  underlyingPullback_comp)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.CoarseFunctor (hoPull hoPull_obj_unitObject unitObject)
open SSet (hoObj)

namespace SatakeTheory.MainEquivalence

section Pullback

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Prestack k}

/-- Pullback keeps the shifts of the structure sheaf. -/
theorem nonempty_hoPull_unitObject_shift (f : X ⟶ Y) (n : ℤ) :
    Nonempty ((hoPull f).obj ((unitObject Y)⟦n⟧) ≅ (unitObject X)⟦n⟧) := by
  obtain ⟨_, _⟩ : ∃ _ : (hoPull f).CommShift ℤ, (hoPull f).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
      (hD := isStableCategory_qcoh X) (preservesSmallColimits_underlyingPullback_field f)
  exact ⟨((hoPull f).commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (eqToIso (hoPull_obj_unitObject f))⟩

/-- Pullbacks along composites. -/
private theorem hoPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) : hoPull (f ≫ g) = hoPull g ⋙ hoPull f :=
  (congrArg (StableHomotopy.map _ _) (underlyingPullback_comp f g)).trans
    (StableHomotopy.map_comp _ _)

end Pullback

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E X).obj ((singleFunctor _ 0).obj (DModule.structureSheaf X.obj)) ≅
      hoObj (structureSheaf (schemePrestack X.obj).deRham)))

omit [IsAlgClosed k] in
include hE hE₀ in
/-- The crystal of the module of functions, in any degree. -/
theorem nonempty_structureSheaf_iso_shift (Z : (smoothSeparatedFiniteType k).FullSubcategory)
    (n : ℤ) : Nonempty ((unitObject (schemePrestack Z.obj).deRham)⟦-n⟧ ≅
      (E Z).obj ((singleFunctor _ n).obj (DModule.structureSheaf Z.obj))) := by
  obtain ⟨F, ⟨a⟩⟩ := exists_nonempty_hoObj_iso
    ((E Z).obj ((singleFunctor _ n).obj (DModule.structureSheaf Z.obj)))
  obtain ⟨e₀⟩ := hE₀ Z
  have h := (hE Z).isShift (n := -n)
    (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by ring)).symm.app
      (DModule.structureSheaf Z.obj)) e₀ a.symm
  have hC := isStableCategory_qcoh (schemePrestack Z.obj).deRham
  obtain ⟨b⟩ : Nonempty ((shiftFunctor (StableHomotopy hC) (-n)).obj (hoObj _) ≅ hoObj _) :=
    let := suspensionHasShift hC
    (isShift_iff (suspensionShiftIso hC) hC _ _ _).1 h
  exact ⟨b ≪≫ a⟩

variable {Y : (smoothSeparatedFiniteType k).FullSubcategory} {M : DModule Y.obj} {d d' : ℕ}
  {m n : ℤ} (hmn : m + d = n + d')

section Immersion

variable {Z : (smoothSeparatedFiniteType k).FullSubcategory} [IrreducibleSpace Z.obj.left]
  (g : Z.obj ⟶ Y.obj) (hd : dimensionPairLocus g (d, d') = ⊤)

include hE hloc hpull hmn hd

/-- The intermediate extension of a closed smooth irreducible subscheme. -/
theorem pullCrystalClass_of_isClosedImmersion [IsClosedImmersion g.left]
    (hM : IsIntermediateExtensionOfStructure Y.obj (Set.range g.left) M.obj) :
    pullCrystalClass g (dModuleClass E M m) =
      dModuleClass E (DModule.structureSheaf Z.obj) n := by
  have h := hM.nonempty_iso_pushforwardDModule g
  refine pullCrystalClass_dModuleClass_pushforward hE hloc hpull g (d := d) (d' := d')
    (M := DModule.structureSheaf Z.obj) (N := M) (fun W hW => ?_) h hmn
  rw [hd, disjoint_top] at hW
  subst hW
  exact fun V hV => ⟨fun s t => dSections_ext_nhds fun x hx => (hV hx).elim⟩

/-- **The intermediate extension along its stratum**: the inverse image of its crystal is the
crystal of the functions, in one degree. -/
theorem pullCrystalClass_of_isImmersion [IsImmersion g.left]
    (hM : IsIntermediateExtensionOfStructure Y.obj (Set.range g.left) M.obj) :
    pullCrystalClass g (dModuleClass E M m) =
      dModuleClass E (DModule.structureSheaf Z.obj) n := by
  let U := g.left.coborderRange
  let j : Over.mk (U.ι ≫ Y.obj.hom) ⟶ Y.obj := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  let Y' : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨_, smoothSeparatedFiniteType_of_isOpenImmersion Y.property j⟩
  let g' : Z.obj ⟶ Y'.obj := Over.homMk g.left.liftCoborder
  have hg : g' ≫ j = g := Over.OverMorphism.ext g.left.liftCoborder_ι
  have : IsClosedImmersion g'.left := inferInstanceAs (IsClosedImmersion g.left.liftCoborder)
  have : IsNoetherian Y.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType Y.property
  have hr : j.left ⁻¹' Set.range g.left = Set.range g'.left := by
    rw [← hg, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.preimage_image_eq _ j.left.isOpenEmbedding.injective]
  have hd' : dimensionPairLocus g' (d, d') = ⊤ := by
    refine eq_top_iff.2 fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := hd.ge hx
    rw [← hg] at h₂
    exact ⟨h₁, preimage_dimensionLocus_le j d' h₂⟩
  have : Smooth (Over.mk (U.ι ≫ Y.obj.hom)).hom := Y'.property.1
  rw [← hg, pullCrystalClass_comp]
  exact (congrArg (pullCrystalClass g')
    (dModuleClass_transferDModule hloc hpull (Y := Y') (M := M) j m).symm).trans
      (pullCrystalClass_of_isClosedImmersion hE hloc hpull hmn g' hd' (hr ▸ hM.transferPullback j))

include hE₀ in
/-- The intermediate extension along an immersion onto its stratum. -/
theorem nonempty_hoPull_immersion_iso [IsImmersion g.left]
    (hM : IsIntermediateExtensionOfStructure Y.obj (Set.range g.left) M.obj) :
    Nonempty ((hoPull ((schemeDeRham k).map g)).obj ((E Y).obj ((singleFunctor _ m).obj M)) ≅
      (unitObject (schemePrestack Z.obj).deRham)⟦-n⟧) := by
  have key := pullCrystalClass_of_isImmersion hE hloc hpull hmn g hd hM
  obtain ⟨F, ⟨a⟩⟩ := exists_nonempty_hoObj_iso ((E Y).obj ((singleFunctor _ m).obj M))
  rw [← sheafClass_eq_dModuleClass_iff.2 ⟨a⟩, ← sheafClass_pullCrystal] at key
  obtain ⟨e⟩ := sheafClass_eq_dModuleClass_iff.1 key
  obtain ⟨b⟩ := nonempty_structureSheaf_iso_shift hE hE₀ Z n
  exact ⟨(hoPull ((schemeDeRham k).map g)).mapIso a.symm ≪≫ e ≪≫ b.symm⟩

end Immersion

include hE hloc hpull hE₀ hmn in
/-- **The intermediate extension along maps with values in its stratum.** -/
theorem nonempty_hoPull_intermediate_iso {C : Set Y.obj.left} (hC : IsLocallyClosed C)
    (hirr : IsIrreducible C) (hM : IsIntermediateExtensionOfStructure Y.obj C M.obj)
    (hd : topologicalKrullDim C = d) (hd' : C ⊆ dimensionLocus Y.obj d')
    {S : Over (Spec (CommRingCat.of k))} [IsReduced S.left] (f : S ⟶ Y.obj)
    (hf : Set.range f.left ⊆ C) :
    Nonempty ((hoPull ((schemeDeRham k).map f)).obj ((E Y).obj ((singleFunctor _ m).obj M)) ≅
      (unitObject (schemePrestack S).deRham)⟦-n⟧) := by
  obtain ⟨Z, g, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hC hirr hM
  obtain ⟨t, rfl⟩ := exists_lift_over_of_range_subset g f hf
  have : IsNoetherian Y.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType Y.property
  have : QuasiCompact g.left := by
    rw [← g.left.liftCoborder_ι]
    infer_instance
  have hZ : smoothSeparatedFiniteType k Z := by
    have := Y.property.2.2
    refine ⟨‹_›, ?_, ?_⟩ <;> rw [← Over.w g] <;> infer_instance
  obtain ⟨Z, rfl⟩ : ∃ Z' : (smoothSeparatedFiniteType k).FullSubcategory, Z'.obj = Z :=
    ⟨⟨Z, hZ⟩, rfl⟩
  have : IsReduced Z.obj.left := isReduced_of_smooth Z.obj.hom
  have hdZ : topologicalKrullDim Z.obj.left = d := by
    rw [← hd]
    exact IsHomeomorph.topologicalKrullDim_eq _ g.left.isEmbedding.toHomeomorph.isHomeomorph
  have := smoothOfRelativeDimension_of_isReduced_of_topologicalKrullDim hdZ
  have hg : dimensionPairLocus g (d, d') = ⊤ := eq_top_iff.2 fun x _ =>
    ⟨(dimensionLocus_eq_top_of_smoothOfRelativeDimension d).ge trivial, hd' ⟨x, rfl⟩⟩
  obtain ⟨e⟩ := nonempty_hoPull_immersion_iso hE hloc hpull hE₀ hmn g hg hM
  obtain ⟨e'⟩ := nonempty_hoPull_unitObject_shift ((schemeDeRham k).map t) (-n)
  have h := (congrArg hoPull ((schemeDeRham k).map_comp t g)).trans (hoPull_comp _ _)
  exact ⟨(eqToIso h).app _ ≪≫ (hoPull ((schemeDeRham k).map t)).mapIso e ≪≫ e'⟩

end SatakeTheory.MainEquivalence

end
