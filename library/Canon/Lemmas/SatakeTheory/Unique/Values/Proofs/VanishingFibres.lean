import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.QuasicoherentInverse
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# D-modules without fibres at the rational points

On a smooth scheme over an algebraically closed field a D-module whose crystal vanishes at all
rational points has no maps to the functions: the inverse image of the module to a point is the
highest cohomology of the derived one, and a function is determined by its values.

## Main results

* `SatakeTheory.eq_zero_of_forall_transferPullback_map_eq_zero`: maps to the functions are seen at
  the rational points.
* `SatakeTheory.isZero_transferPullback_of_isZero_crystal`: inverse images of modules and of crystals.
* `SatakeTheory.eq_zero_of_isZero_pullback_points`: the result.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat SSet LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)

noncomputable section

namespace SatakeTheory

section Functions

open ClassicalLanglands LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType X.hom] [IsReduced X.left]

/-- A function on a reduced scheme that vanishes at all rational points is zero. -/
theorem eq_zero_of_forall_app_eq_zero {U : X.left.Opens} {a : Γ(X.left, U)}
    (h : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, x.left.app U a = 0) : a = 0 := by
  refine (basicOpen_eq_bot_iff a).1 (by_contra fun ha => ?_)
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty (X.left.basicOpen a)).1 ha)
    (X.left.basicOpen a).isOpen.isLocallyClosed
  let x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom z hzc) (pointOfClosedPoint_comp X.hom z hzc)
  have hx : x.left (IsLocalRing.closedPoint k) ∈ X.left.basicOpen a :=
    Eq.mpr (congrArg (· ∈ X.left.basicOpen a) (pointOfClosedPoint_apply X.hom z hzc _)) hz
  have hx' : IsLocalRing.closedPoint k ∈ (Spec (CommRingCat.of k)).basicOpen (x.left.app U a) :=
    (congrArg (IsLocalRing.closedPoint k ∈ ·) (Scheme.preimage_basicOpen x.left a)).mp hx
  rw [h x, Scheme.basicOpen_zero] at hx'
  exact hx'

/-- A map from a D-module to the functions is zero if its inverse images to the rational points
are. -/
theorem eq_zero_of_forall_transferPullback_map_eq_zero
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ structureModule X)
    (h : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      (transferBimodule x).sheafTensorOnSheaves.map f = 0) : f = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun m => ?_))
  refine eq_zero_of_forall_app_eq_zero (U := unop U) fun x => ?_
  have := transferPullback_map_transferUnitOn x f (W := x.left ⁻¹ᵁ unop U) le_rfl m
  rw [h x] at this
  have h' := (transferPullbackEval_transferUnitOn x (W := x.left ⁻¹ᵁ unop U) le_rfl
    (f.val.app U m)).symm.trans (congrArg _ this.symm)
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (f := x.left) (U := unop U)).symm
    _).trans (h'.trans (map_zero _))

end Functions

section Crystals

open ClassicalLanglands DerivedCategory

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)

/-- The inverse image of a D-module in degree zero vanishes if the derived one does. -/
theorem isZero_transferPullback_of_isZero_derivedInverseImage
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {n : ℤ}
    (h : IsZero ((derivedInverseImage f).obj ((singleFunctor _ n).obj M))) :
    IsZero (transferPullback f M) :=
  ((DerivedCategory.homologyFunctor _ 0).map_isZero (((shiftFunctor _ n).map_isZero h).of_iso
    ((derivedInverseImage f).mapIso (((singleFunctors _).shiftIso n 0 n (add_zero n)).app M).symm ≪≫
      ((derivedInverseImage f).commShiftIso n).app _))).of_iso
    ((RelativeBimodule.derivedTensorSingleHomologyIso (constantsHom X) (transferBimodule f)).app
      M).symm

/-- A value vanishes if that of an isomorphic composite does. -/
theorem isZero_of_natIso {𝒜 𝒜' ℬ ℬ' 𝒞 𝒞' 𝒟 𝒟' : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* ℬ]
    [Category* ℬ'] [Category* 𝒞] [Category* 𝒞'] [Category* 𝒟] [Category* 𝒟'] [HasZeroMorphisms 𝒟]
    [HasZeroMorphisms 𝒟'] {ι : 𝒜 ⥤ 𝒜'} {K : 𝒜 ⥤ ℬ} {K' : 𝒜' ⥤ ℬ'} {m : ℬ ⥤ ℬ'} {G : ℬ' ⥤ 𝒟'}
    {E' : ℬ ⥤ 𝒞} {H : 𝒞 ⥤ 𝒞'} {E : 𝒟 ⥤ 𝒞'} [E.IsEquivalence] {m' : 𝒟 ⥤ 𝒟'}
    [m'.PreservesZeroMorphisms] (β : K ⋙ m ⋙ G ≅ K ⋙ (E' ⋙ H ⋙ E.inv) ⋙ m')
    (γ : K ⋙ m ≅ ι ⋙ K') {K₀ : 𝒜 ⥤ ℬ} {M : 𝒜} (h : IsZero (H.obj (E'.obj (K₀.obj M))))
    (e : K₀ = K) : IsZero (G.obj (K'.obj (ι.obj M))) := by
  subst e
  have hA : IsZero (E.inv.obj (H.obj (E'.obj (K₀.obj M)))) := (IsZero.iff_id_eq_zero _).2
    (E.map_injective ((h.of_iso (E.asEquivalence.counitIso.app _)).eq_of_src _ _))
  exact ((m'.map_isZero hA).of_iso (β.app M)).of_iso (G.mapIso (γ.app M).symm)

/-- The inverse image of a D-module in degree zero vanishes if the inverse image of its crystal
does. -/
theorem isZero_transferPullback_of_isZero_crystal [CharZero k] [Smooth X.hom]
    [HasDerivedCategory.{w} (DModule X)] [HasDerivedCategory.{w} (DModule Y)]
    (W : MorphismProperty (isKFlatDModuleComplex X).FullSubcategory)
    [(fromKFlat X ⋙ Q).IsLocalization W] {CX CY : Type*} [Category* CX] [Category* CY]
    {E : DerivedCategory (DModule Y) ⥤ CY} [E.IsEquivalence]
    {E' : DerivedCategory (DModule X) ⥤ CX} {H : CX ⥤ CY}
    (i : transferKFlat f ⋙ (fromKFlat Y ⋙ Q) ⋙ E ≅ ((fromKFlat X ⋙ Q) ⋙ E') ⋙ H)
    {M : DModule X} {n : ℤ} (h : IsZero (H.obj (E'.obj ((singleFunctor _ n).obj M)))) :
    IsZero (transferPullback f M.obj) := by
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨β⟩ := nonempty_derivedInverseImage_iso f W (L := E' ⋙ H ⋙ E.inv)
    (Functor.isoWhiskerRight i.symm E.inv ≪≫
      Functor.isoWhiskerLeft (transferKFlat f ⋙ fromKFlat Y ⋙ Q) E.asEquivalence.unitIso.symm)
    (singleFunctor _ n) n
  exact isZero_transferPullback_of_isZero_derivedInverseImage f
    (M := (isQuasicoherentDModule X).ι.obj M) (n := n) (isZero_of_natIso β
      ((isQuasicoherentDModule X).ι.mapDerivedCategorySingleFunctor n) h rfl)

end Crystals

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

/-- **A D-module whose crystal has no fibres at the rational points has no maps to the
functions.** -/
theorem eq_zero_of_isZero_pullback_points (hE : ∀ X, IsCrystalComparison X (E X))
    (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
    (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
          (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    {X : (smoothSeparatedFiniteType k).FullSubcategory} {M : DModule X.obj} {n : ℤ}
    (h : ∀ (Y : (smoothSeparatedFiniteType k).FullSubcategory) (x : Y ⟶ X), IsIso Y.obj.hom →
      IsZero ((hoFunctor.map (underlyingPullback ((schemeDeRham k).map x.hom))).toFunctor.obj
        ((E X).obj ((DerivedCategory.singleFunctor _ n).obj M))))
    (f : M ⟶ DModule.structureSheaf X.obj) : f = 0 := by
  have : IsReduced X.obj.left := isReduced_of_smooth X.obj.hom
  refine ObjectProperty.hom_ext _ (eq_zero_of_forall_transferPullback_map_eq_zero f.hom fun x => ?_)
  let Y : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨Over.mk (𝟙 (Spec (CommRingCat.of k))), inferInstanceAs (Smooth (𝟙 _)),
      inferInstanceAs (IsSeparated (𝟙 _)), inferInstanceAs (QuasiCompact (𝟙 _))⟩
  let y : Y ⟶ X := ObjectProperty.homMk x
  have := (hE Y).isEquivalence
  have := hloc X
  obtain ⟨i⟩ := hpull y
  exact (isZero_transferPullback_of_isZero_crystal (Y := Y.obj) y.hom
    ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) i
    (h Y y (inferInstanceAs (IsIso (𝟙 _))))).eq_of_src _ _

end SatakeTheory

end
