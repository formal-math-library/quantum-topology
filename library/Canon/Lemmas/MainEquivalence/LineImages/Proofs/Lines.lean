import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.LineImage
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.ProductCrystals
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.ProjectiveLine

/-!
# Direct images along families of affine lines

Sheaves of crystals on a family of affine lines have direct images, since pullback to the completed
lines has a left adjoint.  They commute with base change and with direct images along the base.

## Main definitions and results

* `SatakeTheory.MainEquivalence.lineImage`: the direct image, with
  `SatakeTheory.MainEquivalence.isLineImage_lineImage`.
* `SatakeTheory.MainEquivalence.nonempty_lineImage_comp`: base change.
* `SatakeTheory.MainEquivalence.nonempty_lineImage_pushforward`: direct images along the base.
* `SatakeTheory.MainEquivalence.nonempty_lineImage_pullback`: the projection formula.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory LanglandsSpectral SatakeTheory.OneLabel DerivedGeometry
open DerivedGeometry.Prestack hiding deRham deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap isPullback_points_deRhamMap_toPoint
  ofFunctor leftFibrations_pointsMap_elementsProj)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Families of projective lines are universally left adjointable. -/
theorem isUniversallyLeftAdjointable_timesFunctorProj (X : ClassicalPrestack k) :
    IsUniversallyLeftAdjointable (deRhamMap (timesFunctorProj X (unionLine k).points)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (ProjectiveLine.isUniversallyLeftAdjointable_toPoint_union (k := k)).of_isPullback
    (ofFunctor (unionLine k).points).deRham.property
    (isPullback_points_deRhamMap_toPoint
      (X := X) (P := ofFunctor (unionLine k).points) (t := timesFunctorProj X _)
      (a := elementsPoint X _) (InfinityCat.isPullback_nerve_elementsBaseMap X.p _)).flip

namespace CompletedLine

variable {X Y : ClassicalPrestack k} {L : CompletedLine k}

/-- Sheaves vanish at infinity when they do over the points at infinity. -/
theorem vanishesAtInfinity_iff {M : sheafColours (timesFunctor X L.points).deRham} :
    L.vanishesAtInfinity X M ↔ zeroColours (L.atSection 1 (zeroSection X)) M := by
  have h : Set.range (L.lineSection 1 (zeroSection X)).obj = L.atSection 1 (zeroSection X) :=
    Set.ext fun z => ⟨fun ⟨x, hx⟩ => hx ▸ rfl, fun hz =>
      ⟨z.1, congrArg (Sigma.mk z.1) (Eq.symm hz)⟩⟩
  exact h ▸ isZero_colourPullback_iff _

/-- **Restriction to the affine lines** is an equivalence on sheaves that vanish at infinity. -/
theorem isEquivalenceOnto_chart (X : ClassicalPrestack k) :
    IsEquivalenceOnto (colourPullback (deRhamMap (timesFunctorIncl X (L.chart 0))))
      (L.vanishesAtInfinity X) ⊤ := by
  let W := timesFunctor X L.points
  let T : Set W.obj := L.atSection 1 (zeroSection X)
  have h : CutOut W Set.univ (avoiding W Set.univ) := cutOut_avoiding fun a => ⟨∅, by simp⟩
  have h' : CutOut W T (avoiding W T) := L.cutOut_atSection 1 (zeroSection X)
  have hV {a b : W.obj} (f : a ⟶ b) (ha : a ∈ avoiding W T) : b ∈ avoiding W T :=
    mem_avoiding_of_hom f ha
  have hV' (a : W.obj) (_ : _root_.IsReduced (W.p.obj a)) :
      a ∈ avoiding W T ↔ a ∈ Set.univ ∩ avoiding W T := by rw [Set.univ_inter]
  have e : zeroColours (avoiding W (avoiding W T)) = L.vanishesAtInfinity X := by
    refine funext fun M => propext ?_
    have : (toSheafColours W.deRham).IsEquivalence :=
      InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor W.deRham)
    have i := (toSheafColours W.deRham).objObjPreimageIso M
    rw [vanishesAtInfinity_iff, zeroColours_iff i, zeroColours_iff i]
    exact (zeroOver_avoiding_iff h h' hV hV').trans (and_iff_right fun y hy =>
      zeroOver_subsingleton y (not_nontrivial_iff_subsingleton.1 fun hn => hy _ (𝟙 _) hn trivial))
  exact e ▸ isEquivalenceOnto_colourPullback h h' hV hV'
    ((Set.univ_inter (avoiding W T)).symm ▸ L.coversLocus_chart zero_ne_one)
      fun a b _ => L.bijective_chart_map 0 a b

omit [CharZero k] in
/-- The points at infinity over a base change. -/
theorem lineSection_zeroSection_comp (h : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (i : Fin 2) :
    (L.lineSection i (zeroSection Y)).comp (timesFunctorMap L.points h) =
      h.comp (L.lineSection i (zeroSection X)) := by
  refine based_ext (elements_functor_ext rfl fun y => ?_)
  have e := NatTrans.naturality_apply (L.chart i) ((eqToIso h.w).inv.app y) (0 : Y.p.obj y)
  refine congrArg (Sigma.mk (h.obj y)) (e.symm.trans (congrArg ((L.chart i).app _) ?_))
  exact map_zero ((eqToIso h.w).inv.app y).hom

omit [CharZero k] in
/-- The points at infinity over a base change form a pullback. -/
theorem isPullback_lineSection (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (i : Fin 2) :
    IsPullback (pointsMap (L.lineSection i (zeroSection X))) (pointsMap f)
      (pointsMap (timesFunctorMap L.points f)) (pointsMap (L.lineSection i (zeroSection Y))) :=
  IsPullback.of_right (IsPullback.id_horiz (ClassicalPrestack.pointsMap f))
    (congrArg ClassicalPrestack.pointsMap (lineSection_zeroSection_comp f i))
      (isPullback_timesFunctorMap f L.points).flip

section Zero

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

/-- Pullbacks of sheaves that vanish at infinity do so. -/
theorem vanishesAtInfinity_pullback (h : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {M}
    (hM : L.vanishesAtInfinity X M) :
    L.vanishesAtInfinity Y ((colourPullback (deRhamMap (timesFunctorMap L.points h))).obj M) := by
  obtain ⟨e⟩ := nonempty_colourPullback_square (lineSection_zeroSection_comp (L := L) h 1)
  exact ((colourPullback (deRhamMap h)).map_isZero hM).of_iso (e.app M)

/-- Products with sheaves that vanish at infinity do so. -/
theorem vanishesAtInfinity_tensor (N) {J} (hJ : L.vanishesAtInfinity X J) :
    L.vanishesAtInfinity X (N ⊗ J) :=
  ((tensorLeft _).map_isZero hJ).of_iso (Functor.Monoidal.μIso (colourPullback _) N J).symm

/-- Direct images of sheaves that vanish at infinity do so. -/
theorem vanishesAtInfinity_of_isUniversalArrowTo {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hf : IsUniversallyLeftAdjointable (deRhamMap (timesFunctorMap L.points f)))
    (hf' : SSet.leftFibrations (pointsMap (timesFunctorMap L.points f))) {M N}
    {u : M ⟶ (colourPullback (deRhamMap (timesFunctorMap L.points f))).obj N}
    (hu : (colourPullback (deRhamMap (timesFunctorMap L.points f))).IsUniversalArrowTo u)
    (hM : L.vanishesAtInfinity X M) : L.vanishesAtInfinity Y N := by
  obtain ⟨e, he⟩ := exists_iso_isUniversalArrowTo (lineSection_zeroSection_comp f 1) hf hf'
    (isPullback_lineSection f 1)
  exact (IsZero.iff_id_eq_zero _).2 ((he u hu _).1 (IsZero.eq_of_src hM _ _))

end Zero

end CompletedLine

variable {X Y : ClassicalPrestack k}

/-- **Sheaves on a family of affine lines have direct images.** -/
theorem exists_isLineImage (X : ClassicalPrestack k) :
    ∃ R, (unionLine k).IsLineImage (X := X) R := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (isUniversallyLeftAdjointable_timesFunctorProj X)
  exact ObjectProperty.exists_hasDirectImage (CompletedLine.isEquivalenceOnto_chart X)

section

variable {L : CompletedLine k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

omit [CharZero k] in
/-- The projections of families of elements over a base change. -/
theorem timesFunctorMap_comp_proj (Φ : CommAlgCat.{u} k ⥤ Type u) :
    (timesFunctorMap Φ f).comp (timesFunctorProj Y Φ) = (timesFunctorProj X Φ).comp f :=
  rfl

/-- Restriction to an affine line over a base change. -/
theorem nonempty_timesFunctorIncl_square {Φ Ψ : CommAlgCat.{u} k ⥤ Type u} (j : Φ ⟶ Ψ) :
    Nonempty (colourPullback (deRhamMap (timesFunctorMap Ψ f)) ⋙
        colourPullback (deRhamMap (timesFunctorIncl X j)) ≅
      colourPullback (deRhamMap (timesFunctorIncl Y j)) ⋙
        colourPullback (deRhamMap (timesFunctorMap Φ f))) :=
  nonempty_colourPullback_square (based_ext (timesFunctorIncl_comp_map f j))

/-- Direct images along projective lines commute with base change. -/
theorem exists_iso_isUniversalArrowTo_line :
    ∃ e : colourPullback (deRhamMap (timesFunctorProj Y (unionLine k).points)) ⋙
          colourPullback (deRhamMap (timesFunctorMap (unionLine k).points f)) ≅
        colourPullback (deRhamMap f) ⋙
          colourPullback (deRhamMap (timesFunctorProj X (unionLine k).points)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap
        (timesFunctorProj Y (unionLine k).points))).obj N),
        (colourPullback (deRhamMap
          (timesFunctorProj Y (unionLine k).points))).IsUniversalArrowTo u →
          (colourPullback (deRhamMap
            (timesFunctorProj X (unionLine k).points))).IsUniversalArrowTo
            ((colourPullback (deRhamMap
              (timesFunctorMap (unionLine k).points f))).map u ≫ e.hom.app N) :=
  exists_iso_isUniversalArrowTo (timesFunctorMap_comp_proj f _)
    (isUniversallyLeftAdjointable_timesFunctorProj Y) (leftFibrations_pointsMap_elementsProj _ _)
      (isPullback_timesFunctorMap f _)

end

/-- The direct image along a family of affine lines. -/
def lineImage (X : ClassicalPrestack k) :
    sheafColours (timesFunctor X (forget (CommAlgCat.{u} k))).deRham ⥤ sheafColours X.deRham :=
  (exists_isLineImage X).choose

/-- This functor is the direct image. -/
theorem isLineImage_lineImage (X : ClassicalPrestack k) : (unionLine k).IsLineImage (lineImage X) :=
  (exists_isLineImage X).choose_spec

/-- **The projection formula** for direct images along lines. -/
theorem nonempty_lineImage_pullback {R} (hR : (unionLine k).IsLineImage (X := X) R) :
    Nonempty (colourPullback (deRhamMap (timesFunctorProj X _)) ⋙ R ≅
      tensorRight (R.obj (𝟙_ _))) := by
  obtain ⟨i⟩ := ObjectProperty.HasDirectImage.nonempty_iso_tensorRight hR
    (CompletedLine.isEquivalenceOnto_chart X)
    (fun N J hJ => CompletedLine.vanishesAtInfinity_tensor _ hJ)
    (fun hκ N => isUniversalArrowTo_whiskerLeft
      (isUniversallyLeftAdjointable_timesFunctorProj X) hκ N)
  let l := eqToIso (colourPullback_deRhamMap_comp (timesFunctorIncl X ((unionLine k).chart 0))
    (timesFunctorProj X (unionLine k).points))
  exact ⟨Functor.isoWhiskerRight l R ≪≫ i⟩

/-- **Direct images along lines commute with base change.** -/
theorem nonempty_lineImage_comp (h : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {R R'}
    (hR : (unionLine k).IsLineImage (X := X) R) (hR' : (unionLine k).IsLineImage (X := Y) R') :
    Nonempty (R ⋙ colourPullback (deRhamMap h) ≅
      colourPullback (deRhamMap (timesFunctorMap _ h)) ⋙ R') := by
  obtain ⟨i⟩ := nonempty_timesFunctorIncl_square h ((unionLine k).chart 0)
  obtain ⟨j, hj⟩ := exists_iso_isUniversalArrowTo_line h
  exact ObjectProperty.HasDirectImage.nonempty_iso_baseChange hR hR'
    (CompletedLine.isEquivalenceOnto_chart X) i j
      (fun M => CompletedLine.vanishesAtInfinity_pullback h) hj

/-- **Direct images along lines and along the base** in both orders. -/
theorem nonempty_lineImage_pushforward {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hf : IsUniversallyLeftAdjointable (deRhamMap f)) (hf' : SSet.leftFibrations (pointsMap f))
    {R R'} (hR : (unionLine k).IsLineImage (X := X) R) (hR' : (unionLine k).IsLineImage (X := Y) R')
    {F F'} (hF : IsPushforward f F) (hF' : IsPushforward (timesFunctorMap _ f) F') :
    Nonempty (R ⋙ F ≅ F' ⋙ R') := by
  have := quasicategory_dgAlgebra k
  have hc := isCoCartesianFamily_moduleFamilyProj k
  let L := (unionLine k).points
  let jX := colourPullback (deRhamMap (timesFunctorIncl X ((unionLine k).chart 0)))
  let jY := colourPullback (deRhamMap (timesFunctorIncl Y ((unionLine k).chart 0)))
  let πX := colourPullback (deRhamMap (timesFunctorProj X L))
  have := isRightAdjoint_colourPullback hc (isUniversallyLeftAdjointable_timesFunctorProj X)
  have h₁ : ((unionLine k).vanishesAtInfinity X).HasDirectImage jX
      (colourPullback (deRhamMap f) ⋙ πX) (R ⋙ F) :=
    ObjectProperty.HasDirectImage.comp (w := 𝟭 _) (z := 𝟭 _) (p' := πX) (z' := jX) (Iso.refl _)
      hR hF (fun _ h => h) fun u _ hu => ⟨trivial, by simpa using hu⟩
  obtain ⟨hL, hL'⟩ := isUniversallyLeftAdjointable_baseChange (timesFunctorMap_comp_proj f L).symm
    hf hf' (isPullback_timesFunctorMap f L).flip
  obtain ⟨e, he⟩ := exists_iso_isUniversalArrowTo
    (based_ext (timesFunctorIncl_comp_map f ((unionLine k).chart 0))) hL hL'
      (isPullback_timesFunctorIncl f _).flip
  have := isRightAdjoint_colourPullback hc hL
  have h₂ : ((unionLine k).vanishesAtInfinity X).HasDirectImage jX
      (colourPullback (deRhamMap (timesFunctorProj Y L)) ⋙
        colourPullback (deRhamMap (timesFunctorMap L f))) (F' ⋙ R') :=
    ObjectProperty.HasDirectImage.comp (w := jX) (z := jY)
      (p' := colourPullback (deRhamMap (timesFunctorMap _ f))) (z' := 𝟭 _) e hF' hR'
      (fun _ h => trivial) fun u hM hu =>
        ⟨CompletedLine.vanishesAtInfinity_of_isUniversalArrowTo hL hL' hu hM, he u hu⟩
  obtain ⟨i⟩ := nonempty_colourPullback_square (timesFunctorMap_comp_proj f L)
  exact (h₁.of_iso_pullback i.symm).unique h₂ (CompletedLine.isEquivalenceOnto_chart X)

end SatakeTheory.MainEquivalence

end
