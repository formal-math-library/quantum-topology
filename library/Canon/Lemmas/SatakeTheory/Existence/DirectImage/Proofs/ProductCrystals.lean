import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProductCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OrbitModules

/-!
# Crystals that are external products on charts

Let `p : Z ⟶ L` and let `A` be the intermediate extension of an irreducible subvariety of `L`.  A
crystal on `Z` that over the members of an open cover of `L` is the crystal of the external product
of `A` and an intermediate extension, in one degree, or zero, is the crystal of the D-module with
these products.

## Main results

* `SatakeTheory.nonempty_crystal_iso_of_productCharts`
-/

universe w t u

open CategoryTheory Limits Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat
  LanglandsSatake
open ClassicalLanglands (dSections IsIntermediateExtensionOfStructure IsZeroOn
  isZero_of_sections_eq_zero isZero_restrictDModules_iff restrictDModules sheafTensorTransferIso)
open DerivedCategory (homologyFunctor singleFunctor)
open DerivedGeometry.Prestack (QCoh schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel (Crystals)

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- A D-module is zero if it vanishes over the members of an open cover. -/
theorem isZero_of_transferDModule_cover {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    {ι : Type t} {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ Z)
    [∀ i, IsOpenImmersion (j i).left] {W : Z.left.Opens}
    (hW : W ⊔ ⨆ i, (j i).left.opensRange = ⊤) {K : DModule Z} (hK : IsZeroOn K.obj W)
    (h : ∀ i, IsZero ((transferDModule (j i)).obj K)) : IsZero K := by
  refine IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule Z).ι _
    (isZero_of_sections_eq_zero fun z U hz => ?_)
  obtain hz' | hz' := hW.ge (Set.mem_univ z)
  · have := hK (U ⊓ W) inf_le_right
    exact ⟨U ⊓ W, ⟨hz, hz'⟩, inf_le_left, fun s =>
      Subsingleton.elim (α := dSections K.obj (U ⊓ W)) s 0⟩
  · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz'
    refine ⟨U ⊓ (j i).left.opensRange, ⟨hz, hi⟩, inf_le_left, fun s => ?_⟩
    exact (isZero_restrictDModules_iff (j i) K.obj).1 (((isQuasicoherentDModule _).ι.map_isZero
      (h i)).of_iso ((sheafTensorTransferIso (j i)).app K.obj).symm) _ inf_le_right s

/-- The external products on a chart, of quasi-coherent D-modules. -/
theorem nonempty_externalDModule_iso {U F Y : (smoothSeparatedFiniteType k).FullSubcategory}
    (M : DModule Y.obj) (j : U.obj ⟶ Y.obj) [IsOpenImmersion j.left] (N : DModule F.obj) :
    Nonempty ((externalDModule ((transferDModule j).obj M) N).obj ≅
      chartExternalProduct M.obj j N.obj) :=
  ⟨((externalProduct U.obj F.obj).mapIso ((sheafTensorTransferIso j).app M.obj)).app N.obj⟩

section Chart

variable {V Z : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule V.obj)] [HasDerivedCategory.{w} (DModule Z.obj)]
  (j : V.obj ⟶ Z.obj) [PreservesFiniteLimits (transferDModule j)]
  [PreservesFiniteColimits (transferDModule j)] {K : DerivedCategory (DModule Z.obj)}
  {N : DModule V.obj} {m : ℤ} (b : (transferDModule j).mapDerivedCategory.obj K ≅
    (singleFunctor _ m).obj N)

include b

/-- Complexes with one cohomology module on a chart have no other cohomology there. -/
theorem isZero_transferDModule_homology {n : ℤ} (hn : n ≠ m) :
    IsZero ((transferDModule j).obj ((homologyFunctor _ n).obj K)) := by
  refine IsZero.of_iso ?_ (((transferDModule j).mapDerivedHomologyIso n).symm.app K ≪≫
    (homologyFunctor _ n).mapIso b)
  rcases lt_or_gt_of_ne hn with h | h
  · exact DerivedCategory.isZero_of_isGE _ m n h
  · exact DerivedCategory.isZero_of_isLE _ m n h

/-- The restriction of a module to a chart, from that of the complex. -/
theorem nonempty_restrictDModules_iso [IsOpenImmersion j.left] {T : DModule Z.obj}
    (c : K ≅ (singleFunctor _ m).obj T) :
    Nonempty ((restrictDModules j).obj T.obj ≅ N.obj) := by
  let d : (transferDModule j).obj T ≅ N := (singleFunctor _ m).preimageIso
    (((transferDModule j).mapDerivedCategorySingleFunctor m).symm.app T ≪≫
      (transferDModule j).mapDerivedCategory.mapIso c.symm ≪≫ b)
  exact ⟨(sheafTensorTransferIso j).symm.app T.obj ≪≫ (isQuasicoherentDModule _).ι.mapIso d⟩

end Chart

variable [IsAlgClosed k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  {L Z : (smoothSeparatedFiniteType k).FullSubcategory} (p : Z.obj ⟶ L.obj) {O : Set L.obj.left}
  (hO : IsLocallyClosed O) (hirr : IsIrreducible O)
  {A : SheafOfModules.{u} (differentialOperatorSheaf L.obj)}
  (hA : IsIntermediateExtensionOfStructure L.obj O A) {ι : Type t}
  {U F : ι → (smoothSeparatedFiniteType k).FullSubcategory} (u : ∀ i, (U i).obj ⟶ L.obj)
  [∀ i, IsOpenImmersion (u i).left] (j : ∀ i, (smoothProd (U i) (F i)).obj ⟶ Z.obj)
  [∀ i, IsOpenImmersion (j i).left]
  (hj : ∀ i, (j i).left.opensRange = p.left ⁻¹ᵁ (u i).left.opensRange)
  (hju : ∀ i, j i ≫ p = prod.fst ≫ u i) {S : ∀ i, Set (F i).obj.left}
  (hS : ∀ i, IsLocallyClosed (S i)) (hirrS : ∀ i, IsIrreducible (S i))
  {B : ∀ i, SheafOfModules.{u} (differentialOperatorSheaf (F i).obj)}
  (hB : ∀ i, IsIntermediateExtensionOfStructure (F i).obj (S i) (B i)) {W : L.obj.left.Opens}
  (hW : W ⊔ ⨆ i, (u i).left.opensRange = ⊤) (hWO : Disjoint O W)

include hE hloc hp hO hirr hA hj hju hS hirrS hB hW hWO

/-- **A crystal that is an external product on charts** is the crystal of the D-module with these
products. -/
theorem nonempty_crystal_iso_of_productCharts {T : DModule Z.obj}
    (hT₀ : IsZeroOn T.obj (p.left ⁻¹ᵁ W))
    (e : ∀ i, Nonempty ((restrictDModules (j i)).obj T.obj ≅ chartExternalProduct A (u i) (B i)))
    {M : Crystals (schemePrestack Z.obj)} {m : ℤ} (hM₀ : VanishesOn (p.left ⁻¹ᵁ W) M.as.as)
    (hM : ∀ i, ∃ N : DModule (smoothProd (U i) (F i)).obj,
      Nonempty (N.obj ≅ chartExternalProduct A (u i) (B i)) ∧ IsCrystalOfModule E N m
        ((DerivedGeometry.Prestack.sheafPullback ((schemeDeRham k).map (j i))).obj M).as.as) :
    Nonempty (M ≅ (E Z).obj ((singleFunctor _ m).obj T)) := by
  have h₁ (i) := preservesFiniteLimits_transferDModule (j i)
  have h₂ (i) := preservesFiniteColimits_transferDModule (j i)
  have := hloc Z
  have := (hE Z).isEquivalence
  let K := (E Z).objPreimage M
  let a : (E Z).obj K ≅ hoObj M.as.as := (E Z).objObjPreimageIso M
  have hK₀ := ((hE Z).vanishesOn_iff a _).1 hM₀
  -- the restrictions to the charts
  have hK (i) : ∃ N : DModule (smoothProd (U i) (F i)).obj,
      Nonempty (N.obj ≅ chartExternalProduct A (u i) (B i)) ∧ Nonempty
        ((transferDModule (j i)).mapDerivedCategory.obj K ≅ (singleFunctor _ m).obj N) := by
    obtain ⟨N, hN, ⟨⟨b⟩⟩⟩ := hM i
    let f : smoothProd (U i) (F i) ⟶ Z := ⟨j i⟩
    obtain ⟨θ⟩ := nonempty_mapDerivedCategory_transferDModule_iso (j i) (hp f).some
    have := (hE (smoothProd (U i) (F i))).isEquivalence
    exact ⟨N, hN, ⟨(E (smoothProd (U i) (F i))).preimageIso (θ.app K ≪≫
      (DerivedGeometry.Prestack.sheafPullback ((schemeDeRham k).map (j i))).mapIso a ≪≫ b)⟩⟩
  have hz (n : ℤ) (hn : n ≠ m) : IsZero ((homologyFunctor _ n).obj K) := by
    refine isZero_of_transferDModule_cover j (W := p.left ⁻¹ᵁ W) ?_
      (dModulesOff_iff_isZeroOn.1 (hK₀ n)) fun i => ?_
    · simp only [hj, ← Scheme.Hom.preimage_iSup, ← Scheme.Hom.preimage_sup, hW,
        Scheme.Hom.preimage_top]
    · obtain ⟨N, -, ⟨b⟩⟩ := hK i
      exact isZero_transferDModule_homology (j i) b hn
  have : K.IsGE m := (DerivedCategory.isGE_iff _ _).2 fun n hn => hz n hn.ne
  have : K.IsLE m := (DerivedCategory.isLE_iff _ _).2 fun n hn => hz n hn.ne'
  obtain ⟨T', ⟨c⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K m
  have hT' : IsZeroOn T'.obj (p.left ⁻¹ᵁ W) := dModulesOff_iff_isZeroOn.1 fun V hV hVW =>
    (hK₀ m V hV hVW).of_iso ((SmoothCrystals.openSections hV).mapIso
      (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ m).symm.app T') ≪≫
        (homologyFunctor _ m).mapIso (eqToIso (Functor.congr_obj (by rfl) T') ≪≫ c.symm)))
  have e' (i) : Nonempty ((restrictDModules (j i)).obj T'.obj ≅
      chartExternalProduct A (u i) (B i)) := by
    obtain ⟨N, ⟨hN⟩, ⟨b⟩⟩ := hK i
    exact ⟨(nonempty_restrictDModules_iso (j i) b c).some ≪≫ hN⟩
  have := L.property.2.2
  have : CompactSpace L.obj.left := QuasiCompact.compactSpace_of_compactSpace L.obj.hom
  obtain ⟨-, ⟨t⟩⟩ := nonempty_iso_of_productCharts p hO hirr hA u j hj hju hS hirrS hB hW hWO
    T'.property T.property hT' hT₀ e' e
  exact ⟨a.symm ≪≫ (E Z).mapIso (c ≪≫ (singleFunctor _ m).mapIso
    ((isQuasicoherentDModule Z.obj).ι.preimageIso t))⟩

end SatakeTheory

end
