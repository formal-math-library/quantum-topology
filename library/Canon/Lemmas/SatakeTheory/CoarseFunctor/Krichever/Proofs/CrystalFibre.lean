import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals
import Canon.Lemmas.SatakeTheory.Existence.SmoothParts

/-!
# Fibres of crystals of D-modules

A map of D-modules that is invertible over an affine open neighbourhood of a point is invertible on
the fibres of the crystals at the point.

## Main definitions

* `SatakeTheory.CoarseFunctor.smoothPoint`: the point as a smooth scheme.
* `SatakeTheory.CoarseFunctor.crystalOf`: the crystal of a D-module in degree zero.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_transferDModule_map`: restriction of maps to an open part.
* `SatakeTheory.CoarseFunctor.isIso_fibre_crystalOf`: the fibres of the crystals.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Opposite SSet
open ClassicalLanglands (isZero_restrictDModules_iff sheafTensorTransferIso)
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat openSections operatorSections operatorsModulesEquiv
  sections_eq_zero_of_le)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section

variable {k : Type u} [Field k] [CharZero k] {V X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (j : V ⟶ X) [IsOpenImmersion j.left] {W : X.left.Opens} (hW : IsAffineOpen W)
  (hj : j.left.opensRange ≤ W)

include hW hj

/-- A D-module without sections over an affine open restricts to zero on the parts of it. -/
theorem isZero_transferDModule_obj {M : DModule X} (hM : IsZero ((openSections hW).obj M)) :
    IsZero ((transferDModule j).obj M) :=
  IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule V).ι _
    (((isZero_restrictDModules_iff j M.obj).2 fun _ hU s =>
      sections_eq_zero_of_le hW hM (hU.trans hj) s).of_iso ((sheafTensorTransferIso j).app M.obj))

/-- **Maps of D-modules that are invertible over an affine open** restrict to invertible ones on the
parts of it. -/
theorem isIso_transferDModule_map {M N : DModule X} (f : M ⟶ N)
    (hf : IsIso ((operatorSections W).map f)) : IsIso ((transferDModule j).map f) := by
  have : Smooth j.left := inferInstance
  have := preservesFiniteLimits_transferDModule j
  have := preservesFiniteColimits_transferDModule j
  have hf' : IsIso ((openSections hW).map f) :=
    inferInstanceAs (IsIso ((operatorsModulesEquiv hW).functor.map ((operatorSections W).map f)))
  have h₁ : IsZero ((transferDModule j).obj (kernel f)) := isZero_transferDModule_obj j hW hj
    ((isZero_kernel_of_mono ((openSections hW).map f)).of_iso (PreservesKernel.iso _ f))
  have h₂ : IsZero ((transferDModule j).obj (cokernel f)) := isZero_transferDModule_obj j hW hj
    ((isZero_cokernel_of_epi ((openSections hW).map f)).of_iso (PreservesCokernel.iso _ f))
  have := Preadditive.mono_of_isZero_kernel _ (h₁.of_iso (PreservesKernel.iso _ f).symm)
  have := Preadditive.epi_of_isZero_cokernel _ (h₂.of_iso (PreservesCokernel.iso _ f).symm)
  exact isIso_of_mono_of_epi _

end

variable (k : Type u) [Field k]

/-- The point as a smooth scheme. -/
def smoothPoint : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨Over.mk (𝟙 (Spec (CommRingCat.of k))), inferInstanceAs (Smooth (𝟙 _)),
    inferInstanceAs (IsSeparated (𝟙 _)), inferInstanceAs (QuasiCompact (𝟙 _))⟩

variable {k} [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}

/-- The crystal of a D-module in degree zero. -/
abbrev crystalOf (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory
    (DModule X.obj) ⥤ StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    DModule X.obj ⥤ StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham) :=
  singleFunctor _ 0 ⋙ E X

/-- Maps of D-modules that are invertible over an affine open restrict to invertible maps of
crystals on the parts of it. -/
theorem isIso_pullback_crystalOf {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (j : Y ⟶ X)
    [IsOpenImmersion j.hom.left]
    (hT : Nonempty (transferKFlat j.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ hoPull ((schemeDeRham k).map j.hom)))
    {W : X.obj.left.Opens} (hW : IsAffineOpen W) (hj : j.hom.left.opensRange ≤ W)
    {M N : DModule X.obj} (f : M ⟶ N) (hf : IsIso ((operatorSections W).map f)) :
    IsIso ((hoPull ((schemeDeRham k).map j.hom)).map ((crystalOf E X).map f)) := by
  obtain ⟨i⟩ := hT
  obtain ⟨-, -, hloc, -⟩ := exists_isCrystalComparison_pullback.{w} k
  have : Smooth j.hom.left := inferInstance
  obtain ⟨α⟩ := nonempty_singleCrystal_pullback_iso j (hloc X) i 0
  have := isIso_transferDModule_map j.hom hW hj f hf
  have h : IsIso ((transferDModule j.hom ⋙ singleFunctor _ 0 ⋙ E Y).map f) :=
    inferInstanceAs (IsIso ((singleFunctor _ 0 ⋙ E Y).map ((transferDModule j.hom).map f)))
  exact (NatIso.isIso_map_iff α f).2 h

omit hD in
/-- Maps of crystals that are invertible on a point of the scheme are so in the fibre at the point
of the de Rham prestack. -/
theorem isIso_fibre_of_isIso {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {x : smoothPoint k ⟶ X} {z : point k ⟶ (schemePrestack X.obj).deRham}
    (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom)
    {K L : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)} (g : K ⟶ L)
    (hg : IsIso ((hoPull ((schemeDeRham k).map x.hom)).map g)) : IsIso ((hoPull z).map g) := by
  have : IsIso ((schemeDeRham k).obj (smoothPoint k).obj).proj :=
    isIso_proj_schemeDeRham_final (k := k)
  have : (hoPull (toPoint ((schemeDeRham k).obj (smoothPoint k).obj))).IsEquivalence :=
    StableHomotopy.isEquivalence_map
      (LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  have h : IsIso ((hoPull z ⋙ hoPull (toPoint ((schemeDeRham k).obj (smoothPoint k).obj))).map g) :=
    (NatIso.isIso_map_iff (hoPullComp hz) g).2 hg
  have : IsIso ((hoPull (toPoint ((schemeDeRham k).obj (smoothPoint k).obj))).map
    ((hoPull z).map g)) := h
  exact isIso_of_reflects_iso _ (hoPull (toPoint ((schemeDeRham k).obj (smoothPoint k).obj)))

/-- Maps of D-modules that are invertible near a point are so in the fibres of the crystals. -/
theorem isIso_fibre_crystalOf
    (hT : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ hoPull ((schemeDeRham k).map f.hom)))
    {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
    {z : point k ⟶ (schemePrestack X.obj).deRham}
    (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom)
    {W : X.obj.left.Opens} (hW : IsAffineOpen W) (hx : ratPointImage x.hom ∈ W)
    {M N : DModule X.obj} (f : M ⟶ N) (hf : IsIso ((operatorSections W).map f)) :
    IsIso ((hoPull z).map ((crystalOf E X).map f)) := by
  have : IsOpenImmersion (openι W).left := inferInstanceAs (IsOpenImmersion W.ι)
  let Y : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨openOver W, smoothSeparatedFiniteType_of_isOpenImmersion X.property (openι W)⟩
  let j : Y ⟶ X := ObjectProperty.homMk (openι W)
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  have : Subsingleton (smoothPoint k).obj.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨x', hx', -⟩ := openOver_lift W x.hom fun _ ⟨y, hy⟩ =>
    hy ▸ Subsingleton.elim (IsLocalRing.closedPoint k) y ▸ hx
  have := isIso_pullback_crystalOf j (hT j) hW W.opensRange_ι.le f hf
  have hw : (schemeDeRham k).map x' ≫ (schemeDeRham k).map j.hom = (schemeDeRham k).map x.hom :=
    ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ hx')
  exact isIso_fibre_of_isIso hz _ ((NatIso.isIso_map_iff (hoPullComp hw) _).1
    (inferInstanceAs (IsIso ((hoPull ((schemeDeRham k).map x')).map
      ((hoPull ((schemeDeRham k).map j.hom)).map ((crystalOf E X).map f))))))

end SatakeTheory.CoarseFunctor

end
