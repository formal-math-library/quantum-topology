import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.ChartTStructure

/-!
# The t-structure of crystals

Crystals on a prestack in groupoids with smooth charts have a t-structure: the degrees of a crystal
are those of its modules over the operators on the charts.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_chartModule`
-/

noncomputable section

universe u

open CategoryTheory Limits Triangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open DerivedGeometry.SmoothCrystals (inverseImage)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

/-- Crystals on the scheme of a smooth point have a t-structure, that of complexes of modules over
the operators. -/
theorem exists_tStructure_toComplex (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w)))), ∀ n M,
      (t.le n M ↔ DerivedCategory.TStructure.t.le n ((toComplex w).obj M)) ∧
      (t.ge n M ↔ DerivedCategory.TStructure.t.ge n ((toComplex w).obj M)) := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) ⥤
      StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w))) :=
    moduleCrystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w)
  have hs (K) (n : ℤ) : Nonempty (E.obj (K⟦n⟧) ≅ (E.obj K)⟦n⟧) :=
    nonempty_moduleCrystal_shift_iso k (X.p.obj w) K n
  obtain ⟨t, ht⟩ := exists_tStructure_of_equivalence DerivedCategory.TStructure.t E hs
  exact ⟨t, fun n M => ⟨((t.le n).prop_iff_of_iso (E.asEquivalence.counitIso.app M)).symm.trans
    (ht _ n).1, ((t.ge n).prop_iff_of_iso (E.asEquivalence.counitIso.app M)).symm.trans
      (ht _ n).2⟩⟩

/-- The complex of the pullback of a crystal along a map of smooth points is the derived inverse
image of its complex. -/
theorem nonempty_toComplex_pullback_iso {b c : X.obj} [Algebra.Smooth k (X.p.obj b)]
    [Algebra.Smooth k (X.p.obj c)] (g : b ⟶ c) :
    Nonempty (toComplex b ⋙ derivedPullback (X.p.map g).hom ≅
      StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback (pointMap g)) ⋙
        toComplex c) := by
  let E (v : X.obj) [Algebra.Smooth k (X.p.obj v)] :
      DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj v))) ⥤
      StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec v))) :=
    moduleCrystal k (X.p.obj v)
  have : (E b).IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj b)
  have : (E c).IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj c)
  let P := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (underlyingPullback (pointMap g))
  let d : derivedPullback (X.p.map g).hom ⋙ E c ≅ E b ⋙ P :=
    derivedPullbackCompModuleCrystal (X.p.map g).hom
  exact nonempty_inv_square P.leftUnitor d

/-- **Pullback of crystals along a smooth map of points is exact**. -/
theorem isZero_homology_pullback {b c : X.obj} [Algebra.Smooth k (X.p.obj b)]
    [Algebra.Smooth k (X.p.obj c)] {g : b ⟶ c} (hg : smoothPointMaps X g)
    {M : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))} {n : ℤ}
    (h : IsZero ((DerivedCategory.homologyFunctor _ n).obj ((toComplex b).obj M))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj ((toComplex c).obj
      ((StableHomotopy.map _ (isStableCategory_qcoh _)
        (underlyingPullback (pointMap g))).obj M))) := by
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj b) (X.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((X.p.map g).hom.commutes r).symm
  have : Algebra.Smooth (X.p.obj b) (X.p.obj c) := hg
  have : Module.Flat (X.p.obj b) (X.p.obj c) := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := X.p.obj b) (S := X.p.obj c)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (X.p.map g).hom)
  obtain ⟨e⟩ := nonempty_toComplex_pullback_iso g
  let K := (toComplex b).obj M
  exact ((inverseImage k (X.p.obj b) (X.p.obj c)).map_isZero h).of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso ((e.app M).symm ≪≫ d.app K) ≪≫
      ((inverseImage k (X.p.obj b) (X.p.obj c)).mapDerivedHomologyIso n).app K)

/-- **The t-structure of crystals** on a prestack with smooth charts that reach all points and have
smooth coproducts: the degrees of a crystal are those of its modules on the charts. -/
theorem exists_tStructure_chartModule {Λ : Type (u + 1)} (a : Λ → X.obj)
    [∀ i, Algebra.Smooth k (X.p.obj (a i))]
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (hpair : ∀ (i : Λ) (b : X.obj), Algebra.Smooth k (X.p.obj b) →
      ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), Algebra.Smooth k (X.p.obj c) ∧
        smoothPointMaps X n ∧
        ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)), ∀ n F,
      (t.le n F ↔ ∀ i m, n < m → IsZero ((chartModule (a i)).obj (F⟦m⟧))) ∧
      (t.ge n F ↔ ∀ i m, m < n → IsZero ((chartModule (a i)).obj (F⟦m⟧))) := by
  choose t ht using fun (b : X.obj) (_ : Algebra.Smooth k (X.p.obj b)) =>
    exists_tStructure_toComplex b
  have hle {b : X.obj} (hb : Algebra.Smooth k (X.p.obj b)) (n : ℤ) (M) : (t b hb).le n M ↔
      ∀ m, n < m → IsZero ((DerivedCategory.homologyFunctor _ m).obj ((toComplex b).obj M)) :=
    (ht b hb n M).1.trans ⟨fun h => (DerivedCategory.isLE_iff _ _).1 ⟨h⟩,
      fun h => ((DerivedCategory.isLE_iff _ _).2 h).le⟩
  have hge {b : X.obj} (hb : Algebra.Smooth k (X.p.obj b)) (n : ℤ) (M) : (t b hb).ge n M ↔
      ∀ m, m < n → IsZero ((DerivedCategory.homologyFunctor _ m).obj ((toComplex b).obj M)) :=
    (ht b hb n M).2.trans ⟨fun h => (DerivedCategory.isGE_iff _ _).1 ⟨h⟩,
      fun h => ((DerivedCategory.isGE_iff _ _).2 h).ge⟩
  have hz (i : Λ) (m : ℤ) (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
      IsZero ((DerivedCategory.homologyFunctor _ m).obj
        ((toComplex (a i)).obj ((chartRestriction (a i)).obj F))) ↔
          IsZero ((chartModule (a i)).obj (F⟦m⟧)) := by
    obtain ⟨e⟩ := nonempty_chartModule_shift_iso (a i) F m
    exact ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩
  obtain ⟨T, hT⟩ := exists_tStructure_of_charts X a (fun b => Algebra.Smooth k (X.p.obj b)) ha
    (fun i => inferInstance) hpair t fun {b c} hb hc g hg n M =>
      ⟨fun h => (hle hc n _).2 fun m hm => isZero_homology_pullback hg ((hle hb n M).1 h m hm),
        fun h => (hge hc n _).2 fun m hm => isZero_homology_pullback hg ((hge hb n M).1 h m hm)⟩
  refine ⟨T, fun n F => ⟨(hT n F).1.trans (forall_congr' fun i => (hle _ n _).trans ?_),
    (hT n F).2.trans (forall_congr' fun i => (hge _ n _).trans ?_)⟩⟩
  · exact forall₂_congr fun m _ => hz i m F
  · exact forall₂_congr fun m _ => hz i m F

end SatakeTheory.MainEquivalence

end
