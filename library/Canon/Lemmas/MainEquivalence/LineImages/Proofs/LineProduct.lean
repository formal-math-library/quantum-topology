import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCovectors
import Canon.Lemmas.MainEquivalence.LineImages.ComplementedImages
import Canon.Lemmas.MainEquivalence.LineImages.CompletedLine
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ProductCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelChains
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Families of projective lines over affine schemes

The completed lines over an affine scheme have the same crystals as the product of the scheme with
the projective line. So direct images along the completed lines are complements in the sense of
`CategoryTheory.Functor.IsComplement` if those along the projection of the product are.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toLineProduct`: the map to the product, with
  `SatakeTheory.MainEquivalence.isEquivalence_toLineProduct`.
* `SatakeTheory.MainEquivalence.isComplement_timesFunctorProj`: complements.
* `SatakeTheory.MainEquivalence.stableColours`: sheaves in the triangulated category and in the
  monoidal one.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack Prestack LineCover.exists_opens_chartImage
  LineCover.chartImage quasicategory_dgAlgebra isCoCartesianFamily_moduleFamilyProj)
open DerivedGeometry.Prestack (isStableCategory_qcoh quasicategory_qcoh)
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)
open SatakeTheory.CoarseFunctor (hoPull)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap dmodPullback deRhamMap)
open SatakeTheory.CoarseFunctor.Joint (spec lineProduct lineProjection isPullback_product inverse
  pointsMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (S : CommAlgCat.{u} k)

/-- The points of the spectrum of an algebra are its maps. -/
def specPoints : coyoneda.obj (op S) ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj (spec k S) where
  app _ := TypeCat.ofHom fun f => (algSpec (CommRingCat.of k)).map f.op
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (algSpec (CommRingCat.of k)).map_comp _ _

/-- The completed lines over an affine scheme. -/
abbrev affineLines : ClassicalPrestack k :=
  timesFunctor (ofFunctor (coyoneda.obj (op S))) (unionLine k).points

variable {S}

/-- A point of the completed lines over an affine scheme, as a point of the product of schemes. -/
def productPoint (z : (affineLines S).obj) :
    (algSpec (CommRingCat.of k)).obj (op z.1.1) ⟶ lineProduct k S :=
  (isPullback_product (spec k S) (projectiveLine k)).lift z.2.1
    ((algSpec (CommRingCat.of k)).map (Quiver.Hom.op z.1.2)) (Over.mkIdTerminal.hom_ext _ _)

/-- Points of the product of schemes are determined by their two components. -/
theorem map_productPoint_eq_iff {z w : (affineLines S).obj} (f : z.1.1 ⟶ w.1.1) :
    (algSpec (CommRingCat.of k)).map f.op ≫ productPoint z = productPoint w ↔
      (coyoneda.obj (op S)).map f z.1.2 = w.1.2 ∧ (unionLine k).points.map f z.2 = w.2 := by
  have hS := isPullback_product (spec k S) (projectiveLine k)
  have h₁ (z : (affineLines S).obj) := hS.lift_fst z.2.1
    ((algSpec (CommRingCat.of k)).map (Quiver.Hom.op z.1.2)) (Over.mkIdTerminal.hom_ext _ _)
  have h₂ (z : (affineLines S).obj) := hS.lift_snd z.2.1
    ((algSpec (CommRingCat.of k)).map (Quiver.Hom.op z.1.2)) (Over.mkIdTerminal.hom_ext _ _)
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  refine ⟨fun h => ⟨?_, Subtype.ext ?_⟩, fun ⟨h, h'⟩ => hS.hom_ext ?_ ?_⟩
  · refine Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective ?_)
    refine ((algSpec (CommRingCat.of k)).map_comp f.op (Quiver.Hom.op z.1.2)).trans ?_
    exact (congrArg (_ ≫ ·) (h₂ z).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (h₂ w)))
  · exact (congrArg (_ ≫ ·) (h₁ z).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (h₁ w)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ z)).trans
      ((congrArg Subtype.val h').trans (h₁ w).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂ z)).trans (Eq.trans ?_ (h₂ w).symm))
    exact ((algSpec (CommRingCat.of k)).map_comp f.op (Quiver.Hom.op z.1.2)).symm.trans
      (congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g)) h)

variable (S) in
/-- **The completed lines map to the product of schemes.** -/
def toLineProduct : (affineLines S).toBasedCategory ⥤ᵇ (ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj (lineProduct k S))).toBasedCategory where
  obj z := ⟨z.1.1, productPoint z⟩
  map {z w} f := ⟨f.1.1, (map_productPoint_eq_iff f.1.1).2 ⟨f.1.2, f.2⟩⟩
  w := rfl

/-- Locally every point of the product of schemes comes from the completed lines. -/
theorem exists_hom_toLineProduct
    (a : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (lineProduct k S))).obj)
    (ha : _root_.IsReduced a.1) (p : PrimeSpectrum a.1) :
    ∃ (b : (affineLines S).obj) (m : a ⟶ (toLineProduct S).obj b),
      m.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap m.1.hom.toRingHom) := by
  obtain ⟨R, q⟩ := a
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  obtain ⟨f, hf⟩ := (algSpec (CommRingCat.of k)).map_surjective
    ((q : _ ⟶ lineProduct k S) ≫ productProjection (spec k S) (projectiveLine k).hom)
  let x : ((Scheme.schemePoints (CommRingCat.of k)).obj (projectiveLine k)).obj R :=
    (q : _ ⟶ lineProduct k S) ≫ lineProjection k S
  obtain ⟨W, hW, h⟩ := LineCover.exists_opens_chartImage k R x
  obtain ⟨l, hl⟩ := hW p
  obtain ⟨_, ⟨s, rfl⟩, hs, hsW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hl (W l).isOpen
  let R' : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away s)
  let g : R ⟶ R' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away s))
  have hg : Set.range (PrimeSpectrum.comap g.hom.toRingHom) = PrimeSpectrum.basicOpen s :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
  have hR' : _root_.IsReduced R' :=
    isReduced_localizationPreserves (Submonoid.powers s) (Localization.Away s) ha
  let b : (affineLines S).obj := ⟨⟨R', f.unop ≫ g⟩, ⟨_, le_iSup (LineCover.chartImage k) l _
    ((h l g hR').2 (hg.trans_subset hsW))⟩⟩
  refine ⟨b, ⟨g, ?_⟩, ?_, hg.ge hs⟩
  · refine (isPullback_product (spec k S) (projectiveLine k)).hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans (IsPullback.lift_fst _ _ _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf.symm).trans
        (((algSpec (CommRingCat.of k)).map_comp g.op f).symm.trans
          (IsPullback.lift_snd _ _ _ _).symm))
  · exact RingHom.smooth_algebraMap (R := R) (S := Localization.Away s).2
      (.of_isLocalization_Away s)

variable [CharZero k]

variable (S) in
/-- **Crystals on the completed lines are those on the product of schemes.** -/
theorem isEquivalence_toLineProduct : InfinityCat.IsEquivalence (dmodPullback (toLineProduct S)) :=
  isEquivalence_dmodPullback_of_smooth (fun _ _ _ => ⟨fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun φ => φ.1) h :)), fun f =>
      have h := (map_productPoint_eq_iff f.1).1 f.2
      ⟨⟨⟨f.1, h.1⟩, h.2⟩, rfl⟩⟩) exists_hom_toLineProduct

variable (S) in
/-- Crystals on an affine scheme, given by its functor of points. -/
theorem isEquivalence_specPoints :
    InfinityCat.IsEquivalence (dmodPullback (ofFunctorMap (specPoints S))) := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  refine isEquivalence_dmodPullback_of_smooth
    (fun a b _ => LanglandsTheory.bijective_map_ofFunctorMap _ (fun _ _ _ h =>
      Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective h)) a b) fun ⟨R, q⟩ ha p => ?_
  obtain ⟨f, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective q
  exact ⟨⟨R, f.unop⟩, 𝟙 _, RingHom.Smooth.id _, p, rfl⟩

/-- Sheaves in the triangulated category and in the monoidal one. -/
abbrev stableColours (Y : Prestack k) :
    StableHomotopy (isStableCategory_qcoh Y) ⥤ sheafColours Y :=
  toSheafColours Y

/-- These are the same. -/
theorem isEquivalence_stableColours (Y : Prestack k) : (stableColours Y).IsEquivalence :=
  isEquivalence_underlyingToColours (sheafTensor Y)

/-- Pullbacks of sheaves in the two categories. -/
def stableColoursIso {X Y : Prestack k} (f : X ⟶ Y) :
    hoPull f ⋙ stableColours X ≅ stableColours Y ⋙ colourPullback f :=
  (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)).symm

attribute [local instance] isEquivalence_stableColours

/-- Pullbacks of sheaves along morphisms with the same crystals are equivalences. -/
theorem isEquivalence_colourPullback_deRhamMap {X Y : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (h : InfinityCat.IsEquivalence (dmodPullback F)) :
    (colourPullback (deRhamMap F)).IsEquivalence := by
  have := quasicategory_qcoh X.deRham
  have : (hoPull (deRhamMap F)).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map h
  have : (stableColours Y.deRham ⋙ colourPullback (deRhamMap F)).IsEquivalence :=
    Functor.isEquivalence_of_iso (stableColoursIso (deRhamMap F))
  exact Functor.isEquivalence_of_comp_left (stableColours Y.deRham) _

variable (S) in
omit [CharZero k] in
/-- The projections to an affine scheme. -/
theorem toLineProduct_comp : (toLineProduct S).comp (ofFunctorMap
    (pointsMap (productProjection (spec k S) (projectiveLine k).hom))) =
      (timesFunctorProj _ (unionLine k).points).comp (ofFunctorMap (specPoints S)) :=
  based_ext (elements_functor_ext (((toLineProduct S).comp _).w.trans
    ((timesFunctorProj _ (unionLine k).points).comp _).w.symm) fun z => congrArg (Sigma.mk z.1.1)
      ((isPullback_product (spec k S) (projectiveLine k)).lift_snd _ _ _))

attribute [local instance] additiveColours additive_colourPullback

/-- **Direct images along completed lines are complements** if those along the product of schemes
are. -/
theorem isComplement_timesFunctorProj
    (h : ∀ {F N} (c : F ⟶ (inverse
      (pointsMap (productProjection (spec k S) (projectiveLine k).hom))).obj N),
        (inverse _).IsUniversalArrowTo c → (inverse _).IsComplement c) {M N}
    {c : M ⟶ (colourPullback (deRhamMap (timesFunctorProj (ofFunctor (coyoneda.obj (op S)))
      (unionLine k).points))).obj N} (hc : (colourPullback _).IsUniversalArrowTo c) :
    (colourPullback (deRhamMap (timesFunctorProj _ (unionLine k).points))).IsComplement c := by
  have := isEquivalence_colourPullback_deRhamMap (isEquivalence_toLineProduct S)
  have := isEquivalence_colourPullback_deRhamMap (isEquivalence_specPoints S)
  have := quasicategory_dgAlgebra k
  have (Y : Prestack k) : (stableColours Y).Additive :=
    LanglandsTheory.Hecke.additive_sheafToColours (isCoCartesianFamily_moduleFamilyProj k) Y
  obtain ⟨e⟩ := nonempty_colourPullback_square (toLineProduct_comp S)
  let p := pointsMap (productProjection (spec k S) (projectiveLine k).hom)
  let K := stableColours _ ⋙ colourPullback (deRhamMap (toLineProduct S))
  let U := stableColours _ ⋙ colourPullback (deRhamMap (ofFunctorMap (specPoints S)))
  let i : inverse p ⋙ K ≅ U ⋙ colourPullback (deRhamMap (timesFunctorProj _ _)) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (stableColoursIso (deRhamMap
      (ofFunctorMap p))) (colourPullback (deRhamMap (toLineProduct S))) ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (stableColours _) e ≪≫
          (Functor.associator _ _ _).symm
  exact Functor.isComplement_of_equivalence i h hc

end SatakeTheory.MainEquivalence
