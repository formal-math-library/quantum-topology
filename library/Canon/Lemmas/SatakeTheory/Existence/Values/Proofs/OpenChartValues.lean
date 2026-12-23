import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.DerivedShifts
import Canon.Lemmas.SatakeTheory.Values.Proofs.OpenCharts

/-!
# Crystals of D-modules at one open chart

At a smooth open chart of a smooth separated scheme of finite type the crystal of a complex of
D-modules has homology exactly where the sections of the complex over the image have cohomology.
So supports of crystals are supports of the cohomology of the complexes.

## Main definitions and results

* `SatakeTheory.homologyVanishes_chart_iff`: one chart.
* `SatakeTheory.IsCrystalComparison`: the equivalence of the derived category of D-modules with
  crystals, seen through homology at open charts.
* `SatakeTheory.exists_isCrystalComparison`: it exists.
-/

universe u w

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat openSections exists_toLandsIn_eq_of_chart)
open SatakeTheory.SmoothCrystalsLight (toLandsIn landsInPairs)
open SatakeTheory.SmoothCrystalsLight.ReductionPoint (crystalFamily)

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra SmoothCrystals.functionsModule
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  (X : (smoothSeparatedFiniteType k).FullSubcategory)

variable {L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hL : ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
    (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
        (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
        (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n)

include hL

/-- The crystal of a complex at the functions on an affine open. -/
theorem homologyVanishes_toLandsIn_iff {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (z : (SmoothCrystals.finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory)
    (hz : Function.Bijective z.obj.pt) (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (n : ℤ) :
    (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
        (dgPoint ((ofReductionPoint X.obj).obj ((toLandsIn hW).obj z).obj))).obj
          a).toDGModule.HomologyVanishes n) ↔
      (((openSections hW).mapHomologicalComplex _).obj ((fromKFlat X.obj).obj K)).ExactAt (-n) := by
  have := SmoothCrystals.smooth_functions (k := k) hW
  refine (hL K _ n).trans ?_
  have he : (landsInPairs hW).obj (z, K) = (((toLandsIn hW).obj z).obj, K) := rfl
  rw [← he]
  exact ⟨exactAt_openSections_of_homologyVanishes hW (z, K) hz,
    SmoothCrystals.homologyVanishes_crystalFamily_landsInPairs hW (z, K)
      (RingHom.Flat.of_bijective hz)⟩

/-- **At a smooth open chart the crystal of a complex has homology where the sections over the image
have cohomology.** -/
theorem homologyVanishes_chart_iff {c : ReductionPoint X.obj} (hs : Algebra.Smooth k c.1.obj)
    (hc : IsOpenImmersion c.2.left) {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (hr : Set.range c.2.left = W) (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (n : ℤ) :
    (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
        (dgPoint ((ofReductionPoint X.obj).obj c))).obj a).toDGModule.HomologyVanishes n) ↔
      (((openSections hW).mapHomologicalComplex _).obj ((fromKFlat X.obj).obj K)).ExactAt (-n) := by
  have hred : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  obtain ⟨W', hW', z, hz, rfl⟩ := exists_toLandsIn_eq_of_chart c hc
  have : IsReduced z.obj.alg := hred
  obtain rfl : W' = W := SetLike.coe_injective ((range_toLandsIn hW' z hz).symm.trans hr)
  exact homologyVanishes_toLandsIn_iff X hL hW z hz K n

omit hL

omit [CharZero k] in
/-- The image of an open chart is affine. -/
theorem isAffineOpen_range_chart {X : Over (Spec (CommRingCat.of k))} (c : ReductionPoint X)
    [IsOpenImmersion c.2.left] : IsAffineOpen c.2.left.opensRange := by
  have : IsAffine (unop ((algSpec (CommRingCat.of k)).rightOp.obj
      (((DeRhamLine.finiteTypeAlgebras k).ι ⋙ CommAlgCat.nilradicalReduction k).obj c.1))).left :=
    inferInstanceAs (IsAffine (Spec _))
  exact isAffineOpen_opensRange c.2.left

omit [CharZero k] in
/-- An affine open is the image of a smooth chart. -/
theorem exists_chart_of_isAffineOpen {W : X.obj.left.Opens} (hW : IsAffineOpen W) :
    ∃ c : ReductionPoint X.obj, Algebra.Smooth k c.1.obj ∧ IsOpenImmersion c.2.left ∧
      Set.range c.2.left = W := by
  have := SmoothCrystals.smooth_functions (k := k) hW
  let z : (SmoothCrystals.finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory :=
    ⟨⟨CommAlgCat.of k Γ(X.obj.left, W), AlgHom.id k _⟩,
      inferInstanceAs (Algebra.FiniteType k Γ(X.obj.left, W))⟩
  have hz : Function.Bijective z.obj.pt := Function.bijective_id
  have : IsReduced z.obj.alg := Algebra.Smooth.isReduced_of_field (S := Γ(X.obj.left, W)) k
  obtain ⟨hs, hc⟩ := isOpenImmersion_toLandsIn hW z hz
  exact ⟨_, hs, hc, range_toLandsIn hW z hz⟩

/-- The values of a crystal at the smooth charts of an open part have no homology. -/
def VanishesOn {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens)
    (F : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
    Set.range c.2.left ⊆ U → ∀ n a, ((valueTuple (schemePrestack X).deRham F
      (dgPoint ((ofReductionPoint X).obj c))).obj a).toDGModule.HomologyVanishes n

/-- The D-modules without sections over an open part. -/
def dModulesOff (U : X.obj.left.Opens) : ObjectProperty (DModule X.obj) := fun M =>
  ∀ (W : X.obj.left.Opens) (hW : IsAffineOpen W), W ≤ U → IsZero ((openSections hW).obj M)

/-- A functor from the derived category of D-modules to crystals is *the comparison* if it is an
equivalence, the homology of crystals at smooth charts is the cohomology of the complexes, and
shifts of complexes go to suspensions. -/
structure IsCrystalComparison [HasDerivedCategory.{w} (DModule X.obj)]
    (E : DerivedCategory (DModule X.obj) ⥤
      SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})) : Prop where
  /-- It is an equivalence. -/
  isEquivalence : E.IsEquivalence
  /-- The homology at a smooth chart is the cohomology over its image. -/
  homologyVanishes_iff {K : DerivedCategory (DModule X.obj)}
    {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} (e : E.obj K ≅ hoObj F)
    {c : ReductionPoint X.obj} (hs : Algebra.Smooth k c.1.obj) (hc : IsOpenImmersion c.2.left)
    {W : X.obj.left.Opens} (hW : IsAffineOpen W) (hr : Set.range c.2.left = W) (n : ℤ) :
    (∀ a, ((valueTuple (schemePrestack X.obj).deRham F
        (dgPoint ((ofReductionPoint X.obj).obj c))).obj a).toDGModule.HomologyVanishes n) ↔
      IsZero ((openSections hW).obj
        ((DerivedCategory.homologyFunctor (DModule X.obj) (-n)).obj K))
  /-- Shifts go to shifts. -/
  isShift {K K' : DerivedCategory (DModule X.obj)} {n : ℤ} (i : K' ≅ K⟦n⟧)
    {F F' : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} (e : E.obj K ≅ hoObj F)
    (e' : E.obj K' ≅ hoObj F') : IsShift _ n F F'

namespace IsCrystalComparison

variable {X} [HasDerivedCategory.{w} (DModule X.obj)] {E : DerivedCategory (DModule X.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : IsCrystalComparison X E) {K : DerivedCategory (DModule X.obj)}
  {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} (e : E.obj K ≅ hoObj F)

include hE e

/-- **Complexes are exact where the values at the charts with smooth domains vanish.** -/
theorem isZero_homology {n : ℤ} (h : ∀ c : ReductionPoint X.obj, Algebra.Smooth k c.1.obj →
      IsDomain c.1.obj → IsOpenImmersion c.2.left →
      ∀ a, ((valueTuple (schemePrestack X.obj).deRham F
        (dgPoint ((ofReductionPoint X.obj).obj c))).obj a).toDGModule.HomologyVanishes n) :
    IsZero ((DerivedCategory.homologyFunctor (DModule X.obj) (-n)).obj K) := by
  choose c hs hd hc hx using exists_domain_chart (X := X.obj)
  obtain ⟨W, hW, hr⟩ : ∃ W : X.obj.left → X.obj.left.Opens, (∀ x, IsAffineOpen (W x)) ∧
      ∀ x, Set.range (c x).2.left = W x :=
    ⟨fun x => (c x).2.left.opensRange, fun x => isAffineOpen_range_chart (c x), fun _ => rfl⟩
  exact SmoothCrystals.isZero_of_openSections hW (fun x => ⟨x, (hr x).subset (hx x)⟩) fun x =>
    (hE.homologyVanishes_iff e (hs x) (hc x) (hW x) (hr x) n).1 (h _ (hs x) (hd x) (hc x))

/-- The homology at all smooth charts is the cohomology of the complex. -/
theorem chartsVanish_iff (n : ℤ) :
    ChartsVanish F n ↔ IsZero ((DerivedCategory.homologyFunctor (DModule X.obj) (-n)).obj K) :=
  ⟨fun h => hE.isZero_homology e fun c hs _ hc => h c hs hc, fun h c hs hc =>
    (hE.homologyVanishes_iff e hs hc (isAffineOpen_range_chart c) rfl n).2
      ((openSections _).map_isZero h)⟩

/-- Supports of crystals are those of the cohomology. -/
theorem vanishesOn_iff (U : X.obj.left.Opens) :
    VanishesOn U F ↔
      ∀ n, dModulesOff X U ((DerivedCategory.homologyFunctor (DModule X.obj) n).obj K) := by
  constructor
  · intro h n W hW hWU
    obtain ⟨c, hs, hc, hr⟩ := exists_chart_of_isAffineOpen X hW
    have h₁ := (hE.homologyVanishes_iff e hs hc hW hr (-n)).1 (h c hs hc (hr ▸ hWU) _)
    rwa [neg_neg] at h₁
  · exact fun h c hs hc hcU n =>
      (hE.homologyVanishes_iff e hs hc (isAffineOpen_range_chart c) rfl n).2
        (h _ _ _ fun x hx => hcU hx)

end IsCrystalComparison

variable {X} in
omit [CharZero k] in
/-- Sections over an affine open are exact where the cohomology has no sections. -/
theorem exactAt_openSections_iff {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (K : CochainComplex (DModule X.obj) ℤ) (n : ℤ) :
    (((openSections hW).mapHomologicalComplex _).obj K).ExactAt n ↔
      IsZero ((openSections hW).obj (K.homology n)) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((K.sc n).mapHomologyIso (openSections hW)).isZero_iff

include hL in
/-- **Crystals are the derived category of D-modules**, with supports. -/
theorem exists_isCrystalComparison [HasDerivedCategory.{w} (DModule X.obj)]
    (hloc : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) L) :
    ∃ E : DerivedCategory (DModule X.obj) ⥤
        SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      IsCrystalComparison X E ∧ Nonempty (fromKFlat X.obj ⋙ DerivedCategory.Q ⋙ E ≅
        nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)) := by
  have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
  obtain ⟨c, hc, hcL, hv⟩ := exists_dModuleComplex_localisation X hloc hL
  obtain ⟨E, hE, ⟨e⟩, hEv⟩ := exists_crystalEquivalence X hc hv
  obtain ⟨e'⟩ := hcL.nonempty_iso_hoFunctor
  have hc' : (SSet.hoFunctor.map (nerveMap (fromKFlat X.obj) ≫ c)).toFunctor =
      mapHomotopyCategory ((truncation 2).map (nerveMap (fromKFlat X.obj))) ⋙
        mapHomotopyCategory ((truncation 2).map c) :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  let j : fromKFlat X.obj ⋙ DerivedCategory.Q ⋙ E ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) :=
    Functor.isoWhiskerLeft (fromKFlat X.obj) e ≪≫
      eqToIso (congrArg (· ⋙ mapHomotopyCategory ((truncation 2).map c))
        (nerveToHo_comp_nerveMap (fromKFlat X.obj)).symm) ≪≫
      eqToIso (congrArg (nerveToHo ⋙ ·) hc'.symm) ≪≫ Functor.isoWhiskerLeft nerveToHo e'
  have : IsNoetherian X.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  refine ⟨E, ⟨hE, fun {K F} i {c} hs hc {W} hW hr n => ?_, isShift_of_localisation
    (isStableCategory_qcoh _) hc e⟩, ⟨j⟩⟩
  have : X.obj.left.IsSeparated :=
    SmoothCrystals.isSeparated_of_smoothSeparatedFiniteType X.property
  have := X.property.2.2
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨R, S, -, r, t, -, -, -, hr', ht, -, -⟩ :=
    SmoothCrystals.exists_kFlatResolution_inverse X.obj
  rw [qcQuasiIso_eq_quasiIso] at hr' ht
  let K₀ := DerivedCategory.Q.objPreimage K
  let K' := R.obj K₀
  have := Localization.inverts DerivedCategory.Q _ _ (hr' K₀)
  have := Localization.inverts DerivedCategory.Q _ _ (ht K₀)
  let a : DerivedCategory.Q.obj ((fromKFlat X.obj).obj K') ≅ K :=
    asIso (DerivedCategory.Q.map (r.app K₀)) ≪≫ (asIso (DerivedCategory.Q.map (t.app K₀))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso K
  have i' : hoObj F ≅ hoObj (L.app _ (nerveEquiv.symm K')) :=
    i.symm ≪≫ E.mapIso a.symm ≪≫ j.app K'
  refine (forall_homologyVanishes_iff_of_hoObj_iso i' _ n).trans
    ((homologyVanishes_chart_iff X hL hs hc hW hr K' n).trans
      ((exactAt_openSections_iff hW _ _).trans ?_))
  exact ((openSections hW).mapIso
    (((DerivedCategory.homologyFunctorFactors (DModule X.obj) (-n)).app _).symm ≪≫
      (DerivedCategory.homologyFunctor (DModule X.obj) (-n)).mapIso a)).isZero_iff

end SatakeTheory

end
