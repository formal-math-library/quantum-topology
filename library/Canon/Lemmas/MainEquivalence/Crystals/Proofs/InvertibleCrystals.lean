import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ChartIndependence
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InvertibleNear
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalPoint

/-!
# Invertible crystals near a point

A smooth chart has a universal dg point, and along maps of charts the values of crystals at these
points change by base change. So an invertible crystal is trivial on a chart around each point with
values in a field, up to a shift.

## Main definition and results

* `SatakeTheory.CoarseFunctor.Joint.chartDGPoint`: the universal point of a chart.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_value_chartDGPoint_iso`: maps of charts.
* `SatakeTheory.CoarseFunctor.Joint.exists_shift_hasUnitValue`: invertible crystals.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.SmoothCrystals
open DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.MainEquivalence

/-- Near a point with values in a field a smooth point has coordinates, and a given function that is
not zero there is invertible. -/
theorem DerivedGeometry.ClassicalPrestack.exists_coordinates_isUnit_near {k : Type u} [Field k]
    {X : ClassicalPrestack k} {w x : X.obj} [Algebra.Smooth k (X.p.obj w)]
    (hx : IsField (X.p.obj x)) (g : w ⟶ x) {f : X.p.obj w} (hf : (X.p.map g).hom f ≠ 0) :
    ∃ (v : X.obj) (m : w ⟶ v) (g' : v ⟶ x) (n : ℕ) (_ : CoordinateSystem k (X.p.obj v) (Fin n)),
      m ≫ g' = g ∧ (X.p.map m).hom.toRingHom.Smooth ∧ IsUnit ((X.p.map m).hom f) := by
  let := hx.toField
  obtain ⟨v, m, hv⟩ := X.exists_isLocalization_away w f
  let := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj v) :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map m).hom.commutes c).symm
  have hm : (X.p.map m).hom.toRingHom.Smooth := by
    have := Algebra.FormallyEtale.of_isLocalization (Rₘ := X.p.obj v) (.powers f)
    exact RingHom.smooth_algebraMap.2 ⟨inferInstance, IsLocalization.Away.finitePresentation f⟩
  have : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hm
  let l : X.p.obj v ⟶ X.p.obj x :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := (X.p.map g).hom)
      (fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact (isUnit_iff_ne_zero.2 hf).pow n))
  obtain ⟨g', -, hg⟩ := X.exists_factor m g l (by
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  obtain ⟨v', m', g'', n, c, hg', hm'⟩ := exists_coordinates_near hx g'
  refine ⟨v', m ≫ m', g'', n, c, ?_, ?_, ?_⟩
  · rw [Category.assoc, hg', hg]
  · rw [Functor.map_comp]
    exact hm.comp hm'
  · rw [Functor.map_comp]
    exact (IsLocalization.Away.algebraMap_isUnit f).map (X.p.map m').hom

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- The universal point of a smooth chart, as a dg point of the de Rham prestack. -/
def chartDGPoint (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌ :=
  (dgPointsMap (deRhamMap (pointFunctor X (𝟙 (pointSpec w))))).app _
    (universalDGPoint k (X.p.obj w))

/-- Its algebra is the model. -/
theorem chartDGPoint_algebra (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    (dgPoints.algebra X.deRham).app _ (chartDGPoint w) =
      algebraVertex (PointModels.standard k (X.p.obj w)).universalAlg :=
  (LanglandsTheory.algebra_dgPointsMap _ _).trans (universalDGPoint_algebra k (X.p.obj w))

/-- Values there are values of restrictions at the universal point. -/
theorem chartRestriction_comp_valueFunctor (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    chartRestriction w ⋙ valueFunctor (universalDGPoint_algebra k (X.p.obj w)) =
      valueFunctor (chartDGPoint_algebra w) :=
  sheafPullback_comp_valueFunctor (chartDGPoint_algebra w) _
    (universalDGPoint_algebra k (X.p.obj w)) rfl

variable {w v : X.obj} [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj v)]

/-- **Along a map of charts values change by base change.** -/
theorem nonempty_value_chartDGPoint_iso (m : w ⟶ v) (q : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((valueFunctor (chartDGPoint_algebra v)).obj (hoObj q) ≅
      (hoFunctor.map (moduleCategoryBaseChange (modelMap (X.p.map m).hom))).toFunctor.obj
        ((valueFunctor (chartDGPoint_algebra w)).obj (hoObj q))) := by
  obtain ⟨z, e, rfl, -, he⟩ := exists_edge_universalDGPoint (X.p.map m).hom
  obtain ⟨i⟩ := nonempty_valueFunctor_square (pointMap m) (universalDGPoint_algebra k (X.p.obj w))
    (universalDGPoint_algebra k (X.p.obj v)) e he
  obtain ⟨j⟩ := Frame.nonempty_iso_pointRestriction m q
  rw [← chartRestriction_comp_valueFunctor, ← chartRestriction_comp_valueFunctor]
  exact ⟨(valueFunctor (universalDGPoint_algebra k (X.p.obj v))).mapIso j.symm ≪≫
    i.app ((chartRestriction w).obj (hoObj q))⟩

omit [Algebra.Smooth k (X.p.obj v)] in
/-- **Near each point with values in a field an invertible crystal is trivial**, up to a shift. -/
theorem exists_shift_hasUnitValue {x : X.obj} (hx : IsField (X.p.obj x)) (g : w ⟶ x)
    {c : SheafClasses X.deRham} (hc : IsUnit c) :
    ∃ (i : ℤ) (q : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌), Nonempty (tensorClass c ≅
        shiftFunctor (StableHomotopy (isStableCategory_qcoh X.deRham)) i ⋙
          tensorClass (sheafClass q)) ∧
      ∃ (v : X.obj) (_ : Algebra.Smooth k (X.p.obj v)) (m : w ⟶ v) (g' : v ⟶ x) (n : ℕ)
        (_ : CoordinateSystem k (X.p.obj v) (Fin n)), m ≫ g' = g ∧
          (X.p.map m).hom.toRingHom.Smooth ∧ HasUnitValue (chartDGPoint_algebra v) (hoObj q) := by
  have hR (v : X.obj) [Algebra.Smooth k (X.p.obj v)] : ∀ n ≠ 0, Subsingleton
      ((PointModels.standard k (X.p.obj v)).universalAlg.1.homologyModule n) :=
    fun n hn => subsingleton_homologyModule_resolvedObj (X.p.obj v) hn
  have : IsNoetherianRing (X.p.obj w) := Algebra.FiniteType.isNoetherianRing k _
  let e (v : X.obj) := PointModels.zeroHomologyEquiv (PointModels.isResolved_standard k (X.p.obj v))
  have : IsNoetherianRing (PointModels.standard k (X.p.obj w)).universalAlg.1.zeroHomology :=
    isNoetherianRing_of_ringEquiv _ (e w).symm
  have : IsDomain (X.p.obj x) := hx.isDomain
  have : (RingHom.ker (X.p.map g).hom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨i, q, q', h, ht, a, ha, hq⟩ := exists_shift_forall_connective (chartDGPoint_algebra w)
    (hR w) ((RingHom.ker (X.p.map g).hom).comap (e w)) hc
  refine ⟨i, q, ht, ?_⟩
  obtain ⟨v, m, g', n, c', rfl, hm, hu⟩ := exists_coordinates_isUnit_near hx g (f := e w a) ha
  have hv : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hm
  have : (RingHom.ker (X.p.map g').hom).IsPrime := RingHom.ker_isPrime _
  have hflat : (X.p.map m).hom.toRingHom.Flat :=
    let := (X.p.map m).hom.toRingHom.toAlgebra
    have : Algebra.Smooth (X.p.obj w) (X.p.obj v) := hm
    Algebra.Smooth.flat _ _
  have conn (s) (hs : s ∈ ({q, q'} : Set ((QCoh X.deRham : SSet.{u + 1}) _⦋0⦌))) (i) (hi : i < 0) :
      (moduleOf _ ((Prestack.pointValue (chartDGPoint_algebra v)).app _
        s)).toDGModule.HomologyVanishes i := by
    obtain ⟨j⟩ := nonempty_value_chartDGPoint_iso m s
    obtain ⟨M, hM⟩ :=
      exists_eq_moduleObject ((Prestack.pointValue (chartDGPoint_algebra w)).app _ s)
    refine homologyVanishes_moduleOf_of_iso (j ≪≫ eqToIso (congrArg hoObj ((congrArg _ hM).trans
      (moduleCategoryBaseChange_moduleObject _ M)))).symm ?_
    have h' := hq _ (modelMap (X.p.map m).hom) (isFlatMap_resolutionMap_degreeZero _ hflat)
      ((isUnit_zeroHomologyMap_modelMap_iff _).2 hu) s hs i hi
    rw [hM, moduleOf_moduleObject] at h'
    rwa [moduleOf_moduleObject]
  obtain ⟨b, hb, h₁⟩ := exists_forall_value_iso_unit (chartDGPoint_algebra v) h (conn q (by simp))
    (conn q' (by simp)) ((RingHom.ker (X.p.map g').hom).comap (e v))
  obtain ⟨v', m', g'', n', c'', rfl, hm', hu'⟩ :=
    exists_coordinates_isUnit_near hx g' (f := e v b) hb
  have hv' : Algebra.Smooth k (X.p.obj v') := smooth_of_smooth_map hm'
  obtain ⟨j⟩ := nonempty_value_chartDGPoint_iso m' q
  obtain ⟨l⟩ := h₁ _ (modelMap (X.p.map m').hom) ((isUnit_zeroHomologyMap_modelMap_iff _).2 hu')
  exact ⟨v', hv', m ≫ m', g'', n', c'', Category.assoc _ _ _, X.p.map_comp m m' ▸ hm.comp hm',
    ⟨j ≪≫ l ≪≫ unitShiftZeroIso⟩⟩

end SatakeTheory.CoarseFunctor.Joint

end
