import Canon.Lemmas.MainEquivalence.LocallyClosed.LocalIntermediate
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback

/-!
# Crystals that are near each point an intermediate extension

A complex of D-modules whose crystal is near each point that of the intermediate extension of the
structure sheaf of an irreducible subvariety, in one degree, is this extension in this degree.

## Main results

* `MainEquivalence.nonempty_iso_single_of_forall_pullback`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry SatakeTheory
open ClassicalLanglands (IsIntermediateExtensionOfStructure sheafTensorTransferIso)
open DerivedCategory (homologyFunctor singleFunctor)
open DerivedGeometry.Prestack (QCoh schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- A D-module that vanishes near each point is zero. -/
theorem isZero_of_forall_transferDModule {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {M : DModule X} (h : ∀ x, ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ X)
      (_ : IsOpenImmersion j.left), x ∈ j.left.opensRange ∧
        IsZero ((transferDModule j).obj M)) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).2 (ObjectProperty.hom_ext _
    (LanglandsSatake.eq_of_forall_exists_restrictDModules_map_eq (𝟙 M.obj) 0 fun x => ?_))
  obtain ⟨V, j, hj, hx, hz⟩ := h x
  exact ⟨V, j, hj, hx, (((isQuasicoherentDModule V).ι.map_isZero hz).of_iso
    ((sheafTensorTransferIso j).symm.app M.obj)).eq_of_src _ _⟩

variable
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull

/-- Complexes with isomorphic crystals on an open part have isomorphic cohomology there. -/
theorem nonempty_transfer_homology_iso {Y V : (smoothSeparatedFiniteType k).FullSubcategory}
    (j : V ⟶ Y) [Smooth j.hom.left] {K L : DerivedCategory (DModule Y.obj)}
    (e : (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map j.hom))).toFunctor.obj
        ((E Y).obj K) ≅
      (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map j.hom))).toFunctor.obj
        ((E Y).obj L)) (n : ℤ) :
    Nonempty ((transferDModule j.hom).obj ((homologyFunctor _ n).obj K) ≅
      (transferDModule j.hom).obj ((homologyFunctor _ n).obj L)) := by
  have := preservesFiniteLimits_transferDModule j.hom
  have := preservesFiniteColimits_transferDModule j.hom
  have := (hE V).isEquivalence
  have := hloc Y
  obtain ⟨i⟩ := hpull j
  obtain ⟨a⟩ := nonempty_mapDerivedCategory_transferDModule_iso j.hom i
  let b := (E V).preimageIso (a.app K ≪≫ e ≪≫ (a.app L).symm)
  let c := (transferDModule j.hom).mapDerivedHomologyIso n
  exact ⟨(c.app K).symm ≪≫ (homologyFunctor _ n).mapIso b ≪≫ c.app L⟩

/-- **A complex whose crystal is near each point that of an intermediate extension** in one degree
is this extension in this degree. -/
theorem nonempty_iso_single_of_forall_pullback [IsAlgClosed k]
    {Y : (smoothSeparatedFiniteType k).FullSubcategory} {C : Set Y.obj.left}
    (hC : IsLocallyClosed C) (hCi : IsIrreducible C) {M : DModule Y.obj}
    (hM : IsIntermediateExtensionOfStructure Y.obj C M.obj) {m : ℤ}
    {K : DerivedCategory (DModule Y.obj)} (h : ∀ x : Y.obj.left,
      ∃ (V : (smoothSeparatedFiniteType k).FullSubcategory) (j : V ⟶ Y),
        IsOpenImmersion j.hom.left ∧ x ∈ Set.range j.hom.left ∧
        Nonempty ((SSet.hoFunctor.map (underlyingPullback
            ((schemeDeRham k).map j.hom))).toFunctor.obj ((E Y).obj K) ≅
          (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map j.hom))).toFunctor.obj
            ((E Y).obj ((singleFunctor _ m).obj M)))) :
    Nonempty (K ≅ (singleFunctor _ m).obj M) := by
  have key (n : ℤ) (x : Y.obj.left) : ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ Y.obj)
      (_ : IsOpenImmersion j.left), x ∈ j.left.opensRange ∧
        Nonempty ((transferDModule j).obj ((homologyFunctor _ n).obj ((singleFunctor _ m).obj M)) ≅
          (transferDModule j).obj ((homologyFunctor _ n).obj K)) := by
    obtain ⟨V, j, hj, hx, ⟨e⟩⟩ := h x
    exact ⟨V.obj, j.hom, hj, hx, nonempty_transfer_homology_iso hE hloc hpull j e.symm n⟩
  have h0 {n : ℤ} (hn : n ≠ m) : IsZero ((homologyFunctor _ n).obj K) := by
    refine isZero_of_forall_transferDModule fun x => ?_
    obtain ⟨V, j, hj, hx, ⟨e⟩⟩ := key n x
    have := preservesFiniteLimits_transferDModule j
    refine ⟨V, j, hj, hx, .of_iso (Functor.map_isZero _ ?_) e.symm⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact DerivedCategory.isZero_of_isGE ((singleFunctor _ m).obj M) m n h
    · exact DerivedCategory.isZero_of_isLE ((singleFunctor _ m).obj M) m n h
  have : K.IsGE m := (DerivedCategory.isGE_iff _ m).2 fun i hi => h0 hi.ne
  have : K.IsLE m := (DerivedCategory.isLE_iff _ m).2 fun i hi => h0 hi.ne'
  obtain ⟨N, ⟨a⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K m
  have hs (A : DModule Y.obj) : A ≅ (homologyFunctor _ m).obj ((singleFunctor _ m).obj A) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (DModule Y.obj) m).app A).symm
  have := Y.property.2.2
  have : CompactSpace Y.obj.left := QuasiCompact.compactSpace_of_compactSpace Y.obj.hom
  obtain ⟨e⟩ := nonempty_iso_of_forall_restrictDModules (M := M.obj) N.property (fun x => by
    obtain ⟨V, j, hj, hx, ⟨e⟩⟩ := key m x
    let t := sheafTensorTransferIso j
    let e' : (transferDModule j).obj M ≅ (transferDModule j).obj N :=
      (transferDModule j).mapIso (hs M) ≪≫ e ≪≫ (transferDModule j).mapIso
        ((homologyFunctor _ m).mapIso a ≪≫ (hs N).symm)
    exact ⟨V, j, hj, hx, ⟨t.symm.app M.obj ≪≫ (isQuasicoherentDModule V).ι.mapIso e' ≪≫
      t.app N.obj⟩⟩) hC hCi hM
  exact ⟨a ≪≫ (singleFunctor _ m).mapIso ((isQuasicoherentDModule Y.obj).isoMk e.symm)⟩

end MainEquivalence

end
