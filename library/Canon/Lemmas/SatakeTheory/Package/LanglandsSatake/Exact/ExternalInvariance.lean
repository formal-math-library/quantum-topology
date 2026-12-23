import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphFactorSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorPullback

/-!
# Inverse images of external products

The inverse image of `M ⊠ N` by a map `g` into the product is the tensor product of those of `M`
and `N` by the components of `g`. So maps whose components pull the factors back alike pull
`M ⊠ N` back alike, and an external product of invariant modules is invariant along products.

## Main results

* `LanglandsSatake.nonempty_transferPullback_externalProduct_iso`
* `LanglandsSatake.nonempty_transferPullback_externalProduct_iso_of_components`
* `LanglandsSatake.isInvariantAlong_externalProduct`
* `LanglandsSatake.isInvariantAlong_externalProduct_translate`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison LanglandsStatement HomologicalComplex

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {W X Y : Over (Spec (CommRingCat.of k))}
  [Smooth W.hom] [Smooth X.hom] [Smooth Y.hom]

omit [CharZero k] [Smooth W.hom] in
/-- The tensor product over the functions of isomorphic modules. -/
theorem nonempty_tensorOverFunctions_iso
    {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf W)}
    (α : M ≅ M') (β : N ≅ N') : Nonempty (tensorOverFunctions M N ≅ tensorOverFunctions M' N') :=
  ⟨(bidifferentialBimodule W).sheafTensorOnSheaves.mapIso
    ((HomologicalComplex.eval _ (ComplexShape.up ℤ) 0).mapIso ((externalTensor W).mapIso
      (Iso.prod ((single _ (ComplexShape.up ℤ) 0).mapIso α)
        ((single _ (ComplexShape.up ℤ) 0).mapIso β))))⟩

/-- **The inverse image of an external product** is the tensor product of the inverse images of
its factors along the components. -/
theorem nonempty_transferPullback_externalProduct_iso (g : W ⟶ X ⨯ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty (transferPullback g (((externalProduct X Y).obj M).obj N) ≅
      tensorOverFunctions (transferPullback (g ≫ prod.fst) M)
        (transferPullback (g ≫ prod.snd) N)) := by
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  obtain ⟨e, -⟩ := exists_tensorPullbackIso g (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
    (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N)
  have eM : transferPullback g (transferPullback (prod.fst : X ⨯ Y ⟶ X) M) ≅
      transferPullback (g ≫ prod.fst) M := (transferPullbackCompIso g prod.fst).app M
  have eN : transferPullback g (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N) ≅
      transferPullback (g ≫ prod.snd) N := (transferPullbackCompIso g prod.snd).app N
  obtain ⟨t⟩ := nonempty_tensorOverFunctions_iso eM eN
  rw [externalProduct_obj_obj]
  exact ⟨e ≪≫ t⟩

/-- Maps whose components pull the factors back alike pull the external product back alike. -/
theorem nonempty_transferPullback_externalProduct_iso_of_components (g g' : W ⟶ X ⨯ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : Nonempty (transferPullback (g ≫ prod.fst) M ≅ transferPullback (g' ≫ prod.fst) M))
    (hN : Nonempty (transferPullback (g ≫ prod.snd) N ≅ transferPullback (g' ≫ prod.snd) N)) :
    Nonempty (transferPullback g (((externalProduct X Y).obj M).obj N) ≅
      transferPullback g' (((externalProduct X Y).obj M).obj N)) := by
  obtain ⟨eM⟩ := hM
  obtain ⟨eN⟩ := hN
  obtain ⟨e⟩ := nonempty_transferPullback_externalProduct_iso g M N
  obtain ⟨e'⟩ := nonempty_transferPullback_externalProduct_iso g' M N
  obtain ⟨t⟩ := nonempty_tensorOverFunctions_iso eM eN
  exact ⟨e ≪≫ t ≪≫ e'.symm⟩

/-- Isomorphic inverse images of a quasi-coherent module make it invariant. -/
theorem isInvariantAlong_of_nonempty_iso (a p : W ⟶ X)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (i : Nonempty (transferPullback a M ≅ transferPullback p M)) :
    IsInvariantAlong a p M := by
  obtain ⟨i⟩ := i
  exact ⟨_, transferUnit a M, DModuleMap.postHom (transferUnit p M) i.inv,
    isUniversal_transferUnit a hM, (isUniversal_transferUnit p hM).postHom_iso i.symm⟩

variable {X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X'.hom] [Smooth Y'.hom]

omit [Smooth W.hom] in
/-- **An external product of invariant modules is invariant along products of maps.** -/
theorem isInvariantAlong_externalProduct (a p : X' ⟶ X) (a' p' : Y' ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule X M)
    (hN : isQuasicoherentDModule Y N)
    (hMN : isQuasicoherentDModule (X ⨯ Y) (((externalProduct X Y).obj M).obj N))
    (ha : IsInvariantAlong a p M) (ha' : IsInvariantAlong a' p' N) :
    IsInvariantAlong (prod.map a a') (prod.map p p') (((externalProduct X Y).obj M).obj N) := by
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  have := smooth_prod_hom ‹Smooth X'.hom› ‹Smooth Y'.hom›
  obtain ⟨e⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong
    (prod.fst : X' ⨯ Y' ⟶ X') a p hM ha
  obtain ⟨e'⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong
    (prod.snd : X' ⨯ Y' ⟶ Y') a' p' hN ha'
  exact isInvariantAlong_of_nonempty_iso _ _ hMN
    (nonempty_transferPullback_externalProduct_iso_of_components _ _
      ⟨(transferPullbackCongr (prod.map_fst a a')).app M ≪≫ e ≪≫
        (transferPullbackCongr (prod.map_fst p p')).symm.app M⟩
      ⟨(transferPullbackCongr (prod.map_snd a a')).app N ≪≫ e' ≪≫
        (transferPullbackCongr (prod.map_snd p p')).symm.app N⟩)

omit [Smooth W.hom] [Smooth X'.hom] [Smooth Y'.hom] in
/-- **An external product is invariant along a translation of one factor** along which that factor
is. -/
theorem isInvariantAlong_externalProduct_translate {T : Over (Spec (CommRingCat.of k))}
    [Smooth T.hom] (l : X ⨯ T ⟶ X) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hMN : isQuasicoherentDModule (X ⨯ Y) (((externalProduct X Y).obj M).obj N))
    (e : Nonempty (transferPullback (prod.fst : X ⨯ T ⟶ X) M ≅ transferPullback l M)) :
    IsInvariantAlong (prod.lift (prod.map prod.fst (𝟙 T) ≫ l) (prod.fst ≫ prod.snd) :
      (X ⨯ Y) ⨯ T ⟶ X ⨯ Y) prod.fst (((externalProduct X Y).obj M).obj N) := by
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  have := smooth_prod_hom (smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›) ‹Smooth T.hom›
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth T.hom›
  obtain ⟨e⟩ := e
  let ψ : (X ⨯ Y) ⨯ T ⟶ X ⨯ T := prod.map prod.fst (𝟙 T)
  have eψ : transferPullback (ψ ≫ l) M ≅ transferPullback (ψ ≫ prod.fst) M :=
    ((transferPullbackCompIso ψ l).app M).symm ≪≫
      (transferBimodule ψ).sheafTensorOnSheaves.mapIso e.symm ≪≫
        (transferPullbackCompIso ψ prod.fst).app M
  exact isInvariantAlong_of_nonempty_iso _ _ hMN
    (nonempty_transferPullback_externalProduct_iso_of_components _ _
      ⟨(transferPullbackCongr (prod.lift_fst _ _)).app M ≪≫ eψ ≪≫
        (transferPullbackCongr (prod.map_fst prod.fst (𝟙 T))).app M⟩
      ⟨(transferPullbackCongr (prod.lift_snd _ _)).app N⟩)

end SatakePackage.LanglandsSatake

end
