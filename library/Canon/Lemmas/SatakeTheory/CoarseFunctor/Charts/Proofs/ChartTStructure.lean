import Canon.Lemmas.DerivedGeometry.SmoothDescent.InjectiveTuples
import Canon.Lemmas.FoundationalLemmas.SuspensionSquare.ShiftEquivalence
import Canon.Lemmas.RingTheory.FlatCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.ChartShriek
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Proofs.LevelTStructure
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.TransportedTStructure

/-!
# The t-structure of crystals on a prestack with smooth charts

A prestack with smooth charts has a t-structure on its crystals: the crystals in degrees at most `n`
are those whose cohomology modules on the charts vanish in larger degrees.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_tStructure_chartCohomology`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits Simplicial SSet
open Pretriangulated Triangulated
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh isCocomplete_qcoh underlyingPullback
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

section Levels

open InfinityCat InfinityCat.MarkedPair InfinityCat.replacement Opposite
open DerivedGeometry.Prestack (dgPoints sheafSections sectionsIso)

variable {Λ : Type (u + 1)} {a : Λ → X.obj}

section

variable {j : LabelledSimplex Λ} {b : X.obj} {ι : ∀ p, a (j.label p) ⟶ b}
  (hι : ∀ {y : X.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p)

/-- Crystals on a coproduct of charts, as sections over the tuples. -/
abbrev tupleSections : (QCoh (LanglandsStatement.schemeDeRham (pointSpec b)) : SSet.{u + 1}) ⟶
    sectionsOver (moduleOneProj k) ((tupleSlicesBase a (classicalPoints X)).app (op j) ≫
      dgPoints.algebra X.deRham) :=
  sheafSections (isCoCartesianFibration_moduleFamilyProj k) (tuplesScheme hι)
    (tuplesScheme_algebra hι)

/-- They are all the sections. -/
theorem isEquivalence_tupleSections : IsEquivalence (tupleSections hι) :=
  have := quasicategory_dgAlgebra k
  Prestack.isEquivalence_sheafSections _ (trivialFibrations_tuplesScheme hι) _

/-- The restriction of a crystal to a coproduct of charts, as a section over the tuples. -/
theorem areNaturallyEquivalent_tupleSections :
    AreNaturallyEquivalent (pointRestriction X b ≫ tupleSections hι)
      ((sectionsIso (isCoCartesianFibration_moduleFamilyProj k) X.deRham).inv ≫ restriction
        (moduleOneProj k) ((tupleSlicesBase a (classicalPoints X)).app (op j)) rfl) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  let τ : (dgPoints (LanglandsStatement.schemeDeRham (pointSpec b)) : SSet.{u + 1}) ⟶
      (tupleSlices a (classicalPoints X)).obj (op j) :=
    schemeSlice X (𝟙 (pointSpec b)) ≫ pointTuples X a ι
  have hτ : τ ≫ tuplesScheme hι = 𝟙 _ := by
    rw [Category.assoc, pointTuples_tuplesScheme, schemeSlice_sliceScheme]
  have hb : τ ≫ (tupleSlicesBase a (classicalPoints X)).app (op j) =
      Prestack.dgPointsMap (deRhamMap (pointFunctor X (𝟙 (pointSpec b)))) := by
    rw [dgPointsMap_pointFunctor]
    exact (Category.assoc _ _ _).trans (congrArg (schemeSlice X (𝟙 (pointSpec b)) ≫ ·)
      (Over.w (elementsOverMap (classicalPoints X) (coproductTuples X a ι))))
  have hv : τ ≫ (tupleSlicesBase a (classicalPoints X)).app (op j) ≫ dgPoints.algebra X.deRham =
      dgPoints.algebra (LanglandsStatement.schemeDeRham (pointSpec b)) := by
    rw [← Category.assoc, hb]
    exact Prestack.dgPointsMap_algebra _
  let E := restriction (moduleOneProj k) τ hv
  have hE : tupleSections hι ≫ E = (sectionsIso hM _).inv := by
    rw [Prestack.sheafSections_comp_restriction, Prestack.sheafSections]
    exact (congrArg (_ ≫ ·) ((restriction_congr _ (Category.id_comp _) hτ).trans
      (restriction_id _ _))).trans (Category.comp_id _)
  have := (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec b))).quasicategory
  refine FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_of_comp_eq (E := E)
    ((isEquivalence_tupleSections hι).of_comp_left (hE ▸ isEquivalence_of_isIso _)) ?_
  rw [Category.assoc, hE, Category.assoc, restriction_comp]
  refine (congrArg (· ≫ (sectionsIso hM _).inv) (Prestack.underlyingPullback_eq_restriction hM
    (deRhamMap (pointFunctor X (𝟙 (pointSpec b)))))).trans ?_
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg (_ ≫ ·) (restriction_congr _ _ hb.symm)

end

/-- Pullback between coproducts of charts is restriction of tuples. -/
theorem tupleSections_restriction {i j : LabelledSimplex Λ} (g : i ⟶ j) {bi bj : X.obj}
    {ιi : ∀ p, a (i.label p) ⟶ bi} {ιj : ∀ p, a (j.label p) ⟶ bj}
    (hιi : ∀ {y : X.obj} (f : ∀ p, a (i.label p) ⟶ y), ∃! t : bi ⟶ y, ∀ p, ιi p ≫ t = f p)
    (hιj : ∀ {y : X.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : bj ⟶ y, ∀ p, ιj p ≫ t = f p)
    {t : bi ⟶ bj} (ht : ∀ p, ιi p ≫ t =
      eqToHom (congrArg a (g.2 p).symm) ≫ ιj ((AsSmall.down.map g.1).toOrderHom p))
    (hv : (tupleSlices a (classicalPoints X)).map g.op ≫
      (tupleSlicesBase a (classicalPoints X)).app (op i) ≫ dgPoints.algebra X.deRham =
        (tupleSlicesBase a (classicalPoints X)).app (op j) ≫ dgPoints.algebra X.deRham) :
    tupleSections hιi ≫ restriction (moduleOneProj k)
        ((tupleSlices a (classicalPoints X)).map g.op) hv =
      underlyingPullback (pointMap t) ≫ tupleSections hιj :=
  (Prestack.sheafSections_square _ (pointMap t) _ _ _ _ (tuplesScheme_pointMap hιj hιi ht)).symm

end Levels

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The cohomology modules of a crystal on the scheme of a point. -/
abbrev pointCohomology (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (i : ℤ) :
    StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w))) ⥤
      ModuleCat.{u} (differentialOperators k (X.p.obj w)) :=
  toComplex w ⋙ DerivedCategory.homologyFunctor _ i

/-- The t-structure of crystals on the scheme of a point. -/
theorem exists_tStructure_point (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    ∃ t : TStructure (StableHomotopy
        (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w)))), ∀ n M,
      (t.le n M ↔ ∀ i, n < i → IsZero ((pointCohomology w i).obj M)) ∧
      (t.ge n M ↔ ∀ i, i < n → IsZero ((pointCohomology w i).obj M)) := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) ⥤ StableHomotopy
    (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w))) :=
      crystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_crystal k (X.p.obj w)
  have hE (K) (n : ℤ) : Nonempty (E.obj (K⟦n⟧) ≅ (E.obj K)⟦n⟧) :=
    nonempty_crystal_shift_iso k (X.p.obj w) K n
  obtain ⟨t, ht⟩ := exists_tStructure_of_equivalence DerivedCategory.TStructure.t E hE
  refine ⟨t, fun n M => ?_⟩
  let e : E.obj ((toComplex w).obj M) ≅ M := E.asEquivalence.counitIso.app M
  exact ⟨((t.le n).prop_iff_of_iso e).symm.trans ((ht _ n).1.trans
      (⟨fun h => (DerivedCategory.isLE_iff _ n).1 ⟨h⟩, fun h =>
        ((DerivedCategory.isLE_iff _ n).2 h).le⟩)),
    ((t.ge n).prop_iff_of_iso e).symm.trans ((ht _ n).2.trans
      (⟨fun h => (DerivedCategory.isGE_iff _ n).1 ⟨h⟩, fun h =>
        ((DerivedCategory.isGE_iff _ n).2 h).ge⟩))⟩

open SmoothCrystals (inverseImage)

/-- The pullback of crystals along a map of points. -/
abbrev pointPullback {w w' : X.obj} (g : w ⟶ w') :
    StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w))) ⥤
      StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w'))) :=
  StableHomotopy.map _ _ (underlyingPullback (pointMap g))

/-- The complexes of a pulled back crystal on the scheme of a point. -/
theorem nonempty_pointComplex_iso {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') :
    Nonempty (toComplex w ⋙ derivedPullback (X.p.map g).hom ≅ pointPullback g ⋙ toComplex w') := by
  let E (v : X.obj) : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj v))) ⥤
      StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec v))) :=
    crystal k (X.p.obj v)
  have : (E w).IsEquivalence := isEquivalence_crystal k (X.p.obj w)
  have : (E w').IsEquivalence := isEquivalence_crystal k (X.p.obj w')
  let d : derivedPullback (X.p.map g).hom ⋙ E w' ≅ E w ⋙ pointPullback g :=
    derivedPullbackCompCrystal (X.p.map g).hom
  exact nonempty_inv_square (Functor.leftUnitor (pointPullback g)) d

/-- **Cohomology modules are inverse images along smooth maps of points.** -/
theorem nonempty_pointCohomology_iso {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') (hg : (X.p.map g).hom.toRingHom.Smooth) (i : ℤ) :
    letI := (X.p.map g).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
    Nonempty (pointCohomology w i ⋙ inverseImage k (X.p.obj w) (X.p.obj w') ≅
      pointPullback g ⋙ pointCohomology w' i) := by
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj w) (X.p.obj w') := hg
  have : Module.Flat (X.p.obj w) (X.p.obj w') := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := X.p.obj w) (S := X.p.obj w')
  obtain ⟨e⟩ := nonempty_pointComplex_iso g
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (X.p.map g).hom)
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (X.p.obj w'))) i
  exact ⟨Functor.isoWhiskerLeft (toComplex w)
    (((inverseImage k (X.p.obj w) (X.p.obj w')).mapDerivedHomologyIso i).symm ≪≫
      Functor.isoWhiskerRight d.symm H) ≪≫ Functor.isoWhiskerRight e H⟩

/-- Cohomology modules that vanish vanish after smooth pullback. -/
theorem isZero_pointCohomology_pointPullback {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') (hg : (X.p.map g).hom.toRingHom.Smooth) {i : ℤ}
    {M : StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w)))}
    (h : IsZero ((pointCohomology w i).obj M)) :
    IsZero ((pointCohomology w' i).obj ((pointPullback g).obj M)) := by
  obtain ⟨e⟩ := nonempty_pointCohomology_iso g hg i
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  exact ((inverseImage k (X.p.obj w) (X.p.obj w')).map_isZero h).of_iso (e.app M).symm

/-- Cohomology modules that vanish on a chart vanish on charts smooth over it. -/
theorem isZero_chartCohomology_of_smooth {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') (hg : (X.p.map g).hom.toRingHom.Smooth) {i : ℤ}
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (h : IsZero ((chartCohomology w i).obj F)) : IsZero ((chartCohomology w' i).obj F) := by
  obtain ⟨e⟩ := nonempty_chartCohomology_iso i g hg
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  exact ((inverseImage k (X.p.obj w) (X.p.obj w')).map_isZero h).of_iso (e.app F).symm

section Charts

open InfinityCat InfinityCat.MarkedPair InfinityCat.replacement Opposite
open DerivedGeometry.Prestack (dgPoints sectionsIso)

variable {Λ : Type (u + 1)} (a : Λ → X.obj) [∀ i, Algebra.Smooth k (X.p.obj (a i))]
  (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  (hpair : ∀ (i : Λ) (b : X.obj), Algebra.Smooth k (X.p.obj b) →
    ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), Algebra.Smooth k (X.p.obj c) ∧ smoothPointMaps X n ∧
      ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include ha in
/-- **Cohomology modules that vanish on charts that reach all points vanish on all charts.** -/
theorem isZero_chartCohomology_of_charts (hX : X.HasFibreProducts)
    (hl : ∀ i, X.HasInfinitesimalLifting (a i)) {m : ℤ}
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (h : ∀ i, IsZero ((chartCohomology (a i) m).obj F)) (w : X.obj) [Algebra.Smooth k (X.p.obj w)]
    (hw : X.HasInfinitesimalLifting w) : IsZero ((chartCohomology w m).obj F) := by
  let := SmoothCrystals.functionsModule (k := k) (R := X.p.obj w) ((chartCohomology w m).obj F)
  have key : Subsingleton ((chartCohomology w m).obj F) := by
    refine Module.subsingleton_of_forall_flat (R := X.p.obj w) fun p => ?_
    obtain ⟨i, b, n, ⟨f⟩, -, q, hq⟩ := ha w (isReduced_of_smooth k (X.p.obj w)) p
    obtain ⟨c, m₀, m₁, hc, hc'⟩ := hX (a i) w
    obtain ⟨t, ⟨-, ht⟩, -⟩ := hc f n
    have := hc' inferInstance inferInstance
    have h₁ := smooth_of_coproduct (hl i) fun f g => by simpa only [and_comm] using hc g f
    have h₀ := smooth_of_coproduct hw hc
    have : Algebra.Smooth k (X.p.obj c) := smooth_of_smooth_map h₁
    have hz := isZero_chartCohomology_of_smooth m₀ h₀ (h i)
    obtain ⟨e⟩ := nonempty_chartCohomology_iso m m₁ h₁
    let := (X.p.map m₁).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj w) (X.p.obj c) :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map m₁).hom.commutes c).symm
    have : Algebra.Smooth (X.p.obj w) (X.p.obj c) := h₁
    refine ⟨X.p.obj c, inferInstance, inferInstance, inferInstance,
      ⟨PrimeSpectrum.comap (X.p.map t).hom.toRingHom q, ?_⟩,
      ModuleCat.subsingleton_of_isZero (hz.of_iso (e.app F))⟩
    rw [← hq, ← ht, Functor.map_comp]
    rfl
  exact ModuleCat.isZero_of_subsingleton _

include ha hpair in
/-- **The t-structure of crystals on a prestack with smooth charts.** -/
theorem exists_tStructure_tuples :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)), ∀ n F,
      (t.le n F ↔ ∀ i, ∀ m > n, IsZero ((chartCohomology (a i) m).obj F)) ∧
      (t.ge n F ↔ ∀ i, ∀ m < n, IsZero ((chartCohomology (a i) m).obj F)) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints X.deRham
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hd : Descends (moduleOneProj k) (dgPoints.algebra X.deRham)
      (desc (injectiveSlicesBase a (classicalPoints X))) := by
    refine descends_injectiveSlices a (classicalPoints X) hq _ ?_
    have h := descends_moduleOne_of_moduleFamily (f := 𝟙 _)
      (by rw [Category.id_comp]; exact descends_reachedPoints X a ha)
    rwa [Category.id_comp] at h
  obtain ⟨_, _⟩ := isMultiplicative_smoothPointMaps X
  have hb (j : InjectiveSimplex Λ) := exists_coproduct_tuple a
    (fun z => Algebra.Smooth k (X.p.obj z)) (smoothPointMaps X) hpair (fun i => inferInstance)
    j.obj.label
  choose b ι hb hι using hb
  choose t ht using fun j => exists_tStructure_point (b j)
  have := (isStableCategory_qcoh X.deRham).quasicategory
  have hT {i j : InjectiveSimplex Λ} (f : i ⟶ j) : ∃ s : b i ⟶ b j, smoothPointMaps X s ∧
      tupleSections (hι i) ≫ (sectionsDiagram (moduleOneProj k) (dgPoints.algebra X.deRham)
        (injectiveSlicesBase a (classicalPoints X))).map f =
          underlyingPullback (pointMap s) ≫ tupleSections (hι j) := by
    obtain ⟨s, hs, -⟩ := hι i fun p => eqToHom (congrArg a (f.1.2 p).symm) ≫
      ι j ((AsSmall.down.map f.1.1).toOrderHom p)
    refine ⟨s, ?_, tupleSections_restriction f.1 (hι i) (hι j) hs (map_op_levelBase
      (v := dgPoints.algebra X.deRham) (ε := injectiveSlicesBase a (classicalPoints X)) f)⟩
    refine property_of_injective a _ _ hpair (l := j.obj.label) f.2 (hb i)
      (ι' := fun p => eqToHom (congrArg a (f.1.2 p)) ≫ ι i p) ?_ (hι j) fun p => ?_
    · intro z ψ
      obtain ⟨s, hs, hs'⟩ := hι i fun p => eqToHom (congrArg a (f.1.2 p).symm) ≫ ψ p
      exact ⟨s, fun p => by simp [hs p], fun s' h => hs' s' fun p => by simp [← h p]⟩
    · simp [hs p]
  obtain ⟨T, hP, hQ⟩ := exists_tStructure_of_descends.{u} hq hd
    (isEquivalence_of_isIso (sectionsIso hM X.deRham).inv)
    (d := fun j => tupleSections (hι j)) (fun j => isEquivalence_tupleSections (hι j))
    (r := fun j => pointRestriction X (b j)) (fun j => areNaturallyEquivalent_tupleSections (hι j))
    (isStableCategory_qcoh X.deRham) (fun j => isStableCategory_qcoh _) t (fun {i j} f => by
      obtain ⟨s, hW, hs⟩ := hT f
      have := (isStableCategory_qcoh
        (LanglandsStatement.schemeDeRham (pointSpec (b j)))).quasicategory
      refine ⟨underlyingPullback (pointMap s), preservesSmallColimits_underlyingPullback_field _,
        hs ▸ areNaturallyEquivalent_refl _, fun M hM => ?_, fun M hM => ?_⟩
      · exact (ht j 0 _).1.2 fun m hm => isZero_pointCohomology_pointPullback s hW
          ((ht i 0 M).1.1 hM m hm)
      · exact (ht j 0 _).2.2 fun m hm => isZero_pointCohomology_pointPullback s hW
          ((ht i 0 M).2.1 hM m hm))
    fun j => preservesSmallColimits_underlyingPullback_field _
  have h₁ (i : Λ) : ∃ (j : InjectiveSimplex Λ) (s : b j ⟶ a i), smoothPointMaps X s := by
    obtain ⟨s, hs, -⟩ := hι ⟨singleLabel i⟩ fun _ => 𝟙 (a i)
    refine ⟨_, s, ?_⟩
    have : IsIso s := ⟨ι ⟨singleLabel i⟩ 0, (hι ⟨singleLabel i⟩ fun p => ι _ p).unique
      (fun p => ?_) fun p => Category.comp_id _, hs 0⟩
    · exact MorphismProperty.of_isIso _ s
    · obtain rfl := Fin.eq_zero p
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι _ 0) (hs 0)).trans
        (Category.id_comp _))
  have h₂ (j : InjectiveSimplex Λ) : smoothPointMaps X (ι j 0) :=
    property_of_injective a _ _ hpair (l := j.obj.label) (m := 0) (g := fun _ => 0)
      (fun p q _ => (Fin.fin_one_eq_zero p).trans (Fin.fin_one_eq_zero q).symm) inferInstance
      (ι' := fun _ => 𝟙 (a _)) (fun f => ⟨f 0, fun p => by
        obtain rfl := Fin.fin_one_eq_zero p
        exact Category.id_comp _, fun t ht => (Category.id_comp t).symm.trans (ht 0)⟩) (hι j)
      fun _ => Category.id_comp _
  have key (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (m : ℤ) :
      (∀ i, IsZero ((chartCohomology (a i) m).obj F)) ↔
        ∀ j, IsZero ((chartCohomology (b j) m).obj F) :=
    ⟨fun h j => isZero_chartCohomology_of_smooth _ (h₂ j) (h _), fun h i => by
      obtain ⟨j, s, hs⟩ := h₁ i
      exact isZero_chartCohomology_of_smooth s hs (h j)⟩
  refine ⟨T, fun n F => ⟨(hP n F).trans ((forall_congr' fun j => (ht j n _).1).trans ?_),
    (hQ n F).trans ((forall_congr' fun j => (ht j n _).2).trans ?_)⟩⟩
  · exact ⟨fun h i m hm => (key F m).2 (fun j => h j m hm) i,
      fun h j m hm => (key F m).1 (fun i => h i m hm) j⟩
  · exact ⟨fun h i m hm => (key F m).2 (fun j => h j m hm) i,
      fun h j m hm => (key F m).1 (fun i => h i m hm) j⟩

include ha in
/-- **The t-structure of crystals on a prestack with smooth charts**: a crystal is in degrees at
most or at least `n` if its cohomology modules on all charts are. -/
theorem exists_tStructure_chartCohomology (hX : X.HasFibreProducts)
    (hl : ∀ i, X.HasInfinitesimalLifting (a i)) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)), ∀ n F,
      (t.le n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)], X.HasInfinitesimalLifting w →
        ∀ m > n, IsZero ((chartCohomology w m).obj F)) ∧
      (t.ge n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)], X.HasInfinitesimalLifting w →
        ∀ m < n, IsZero ((chartCohomology w m).obj F)) := by
  obtain ⟨t, ht⟩ := exists_tStructure_tuples a ha fun i b hb => by
    obtain ⟨c, m, n, hc, hc'⟩ := hX (a i) b
    have := hc' inferInstance inferInstance
    have hn := smooth_of_coproduct (hl i) fun f g => by simpa only [and_comm] using hc g f
    exact ⟨c, m, n, smooth_of_smooth_map hn, hn, hc⟩
  refine ⟨t, fun n F => ⟨(ht n F).1.trans ⟨fun h w _ hw m hm => ?_, fun h i => h _ (hl i)⟩,
    (ht n F).2.trans ⟨fun h w _ hw m hm => ?_, fun h i => h _ (hl i)⟩⟩⟩
  · exact isZero_chartCohomology_of_charts a ha hX hl (fun i => h i m hm) w hw
  · exact isZero_chartCohomology_of_charts a ha hX hl (fun i => h i m hm) w hw

end Charts

end SatakeTheory.CoarseFunctor.Joint

end
