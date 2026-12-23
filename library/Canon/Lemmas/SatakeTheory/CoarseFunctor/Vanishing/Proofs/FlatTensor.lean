import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorAffineSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.FlatPullback
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.CrystalTensor
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ReductionPoints
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.SingleProducts

/-!
# Crystals of tensor products of flat D-modules

The crystal of the tensor product of two flat D-modules over the functions is the tensor product of
their crystals, naturally in both.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.quasicoherentTensor`: tensor products of quasi-coherent D-modules.
* `SatakeTheory.CoarseFunctor.nonempty_flatTensor_iso`: their crystals.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  SSet
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat fromKFlatIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral.RankOne (ColoursQCoh)
open MonoidalCategory (tensor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {F A A' K C C' D B 𝒞 : Type*} [Category* F] [Category* A] [Category* A'] [Category* K]
  [Category* C] [Category* C'] [Category* D] [Category* B] [Category* 𝒞]
  {S : F ⥤ K} {κ : K ⥤ C} {ι : F ⥤ A} {s : A ⥤ C} {m : K × K ⥤ K} {t : A × A ⥤ A}

/-- Two descriptions of the products of objects in degree zero. -/
theorem nonempty_single_tensor_iso (e : S ⋙ κ ≅ ι ⋙ s)
    (j : S.prod S ⋙ m ⋙ κ ≅ ι.prod ι ⋙ t ⋙ s) {Q : C ⥤ D} {σ : A ⥤ D} (q : σ ≅ s ⋙ Q) {E : D ⥤ B}
    {N : K ⥤ B} (n : κ ⋙ Q ⋙ E ≅ N) {W : B ⥤ 𝒞} {T : 𝒞 × 𝒞 ⥤ 𝒞}
    (i : m ⋙ N ⋙ W ≅ (N ⋙ W).prod (N ⋙ W) ⋙ T) :
    Nonempty (ι.prod ι ⋙ t ⋙ σ ⋙ E ⋙ W ≅ (ι ⋙ σ ⋙ E ⋙ W).prod (ι ⋙ σ ⋙ E ⋙ W) ⋙ T) :=
  let u : S ⋙ N ⋙ W ≅ ι ⋙ σ ⋙ E ⋙ W :=
    Functor.isoWhiskerLeft S (Functor.isoWhiskerRight n.symm W) ≪≫
      Functor.isoWhiskerRight e (Q ⋙ E ⋙ W) ≪≫
        Functor.isoWhiskerLeft ι (Functor.isoWhiskerRight q.symm (E ⋙ W))
  ⟨Functor.isoWhiskerLeft (ι.prod ι ⋙ t) (Functor.isoWhiskerRight q (E ⋙ W)) ≪≫
    Functor.isoWhiskerRight j.symm (Q ⋙ E ⋙ W) ≪≫
    Functor.isoWhiskerLeft (S.prod S ⋙ m) (Functor.isoWhiskerRight n W) ≪≫
    Functor.isoWhiskerLeft (S.prod S) i ≪≫ Functor.isoWhiskerRight (NatIso.prod u u) T⟩

/-- Products of objects in degree zero, seen in a larger category. -/
theorem nonempty_single_product_iso {H : C ⥤ C'} [H.Full] [H.Faithful] {κ' : K ⥤ C'}
    (c : κ ⋙ H ≅ κ') {a : A ⥤ A'} {s' : A' ⥤ C'} (b : s ⋙ H ≅ a ⋙ s') (e : S ⋙ κ' ≅ ι ⋙ a ⋙ s')
    {t' : A' × A' ⥤ A'} (d : t ⋙ a ≅ a.prod a ⋙ t') {T : C' × C' ⥤ C'}
    (p : t' ⋙ s' ≅ s'.prod s' ⋙ T) (i : m ⋙ κ' ≅ κ'.prod κ' ⋙ T) :
    Nonempty (S.prod S ⋙ m ⋙ κ ≅ ι.prod ι ⋙ t ⋙ s) :=
  ⟨((Functor.FullyFaithful.ofFullyFaithful H).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (S.prod S ⋙ m) c ≪≫ Functor.isoWhiskerLeft (S.prod S) i ≪≫
      Functor.isoWhiskerRight (NatIso.prod e e) T ≪≫
      Functor.isoWhiskerLeft ((ι ⋙ a).prod (ι ⋙ a)) p.symm ≪≫
      Functor.isoWhiskerLeft (ι.prod ι) (Functor.isoWhiskerRight d.symm s') ≪≫
      Functor.isoWhiskerLeft (ι.prod ι ⋙ t) b.symm)⟩

end

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- The tensor product of quasi-coherent D-modules over the functions. -/
def quasicoherentTensor (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    DModule X × DModule X ⥤ DModule X :=
  (isQuasicoherentDModule X).lift ((isQuasicoherentDModule X).ι.prod (isQuasicoherentDModule X).ι ⋙
    Functor.uncurry.obj (dModuleTensor X)) fun M =>
      LanglandsSatake.isQuasicoherentDModule_tensor M.1.property M.2.property

/-- The tensor product of flat D-modules in degree zero is a tensor product of K-flat complexes. -/
theorem nonempty_flatSingle_tensor_iso (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    {m : (isKFlatDModuleComplex X).FullSubcategory × (isKFlatDModuleComplex X).FullSubcategory ⥤
      (isKFlatDModuleComplex X).FullSubcategory} (hm : IsTotalTensor m) :
    Nonempty ((flatSingle X).prod (flatSingle X) ⋙ m ⋙ fromKFlat X ≅
      (flatDModules X).ι.prod (flatDModules X).ι ⋙ quasicoherentTensor X ⋙
        HomologicalComplex.single _ (ComplexShape.up ℤ) 0) :=
  nonempty_single_product_iso
    (H := (isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)) (fromKFlatIso X)
    (HomologicalComplex.singleMapHomologicalComplex (isQuasicoherentDModule X).ι _ 0)
    (Iso.refl _) ((isQuasicoherentDModule X).liftCompιIso _ _)
    (singlePairsIso (dModuleTensor X) (add_zero 0)) hm.nonempty_iso.some

variable
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}

/-- **Crystals of tensor products of flat D-modules** are the tensor products of the crystals. -/
theorem nonempty_flatTensor_iso (hE : ExtendsReductionPoints E) [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    Nonempty ((flatDModules X.obj).ι.prod (flatDModules X.obj).ι ⋙ quasicoherentTensor X.obj ⋙
        singleFunctor _ 0 ⋙ E X ⋙ toColours hm _ ≅
      ((flatDModules X.obj).ι ⋙ singleFunctor _ 0 ⋙ E X ⋙ toColours hm _).prod
        ((flatDModules X.obj).ι ⋙ singleFunctor _ 0 ⋙ E X ⋙ toColours hm _) ⋙
          tensor (ColoursQCoh hm (schemePrestack X.obj).deRham)) := by
  obtain ⟨Φ, Λ, h, -, hX⟩ := hE
  obtain ⟨s, l, hs, hl, ⟨n⟩⟩ := hX X
  obtain ⟨m, hm', ⟨i⟩⟩ := exists_kFlatTensor_iso (fun _ h => h.1) h hs hl
  exact nonempty_single_tensor_iso (flatSingleIso X.obj)
    (nonempty_flatSingle_tensor_iso X.obj hm').some
    (DerivedCategory.singleFunctorIsoCompQ (DModule X.obj) 0) n i

end SatakeTheory.CoarseFunctor

end
