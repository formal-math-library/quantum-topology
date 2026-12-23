import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FibreProductCover
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.AffineDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.CrystalConnective
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PowerTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples

/-!
# Crystals on tuples of points that are bounded above

A crystal on a prestack in groupoids that is bounded above at a smooth chart with coordinates is so
at all derived points that the chart reaches.  On the tuples of points of a smooth curve such charts
reach all points locally.

## Main results

* `MainEquivalence.homologyVanishes_of_isLE_chartComplex`: crystals on tuples of points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial SSet ClassicalLanglands
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open BeilinsonDrinfeld (power property_power_hom)

namespace MainEquivalence

attribute [local instance] DerivedGeometry.sectionsAlgebra

section Tuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u) [Finite ι]

variable {X ι} in
/-- An affine open of the power of a scheme, as tuples of points over its functions. -/
def tupleChart {W : (power X ι).left.Opens} (hW : IsAffineOpen W) : (pointsStack X ι).obj :=
  ⟨.of k Γ((power X ι).left, W), (powerTupleHom X ι).app _ (SmoothCrystalsLight.openPoint hW)⟩

/-- It reaches the tuples of points in the open. -/
theorem nonempty_tupleChart_hom {W : (power X ι).left.Opens} (hW : IsAffineOpen W)
    (v : (pointsStack X ι).obj) (q : (algSpec (CommRingCat.of k)).obj (op v.1) ⟶ openOver W)
    (hq : (powerTupleHom X ι).app v.1 (q ≫ openι W) = v.2) : Nonempty (tupleChart hW ⟶ v) := by
  let i := SmoothCrystalsLight.openPoint hW
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  obtain ⟨g, hg, -⟩ := Scheme.existsUnique_algSpec_lift i (q ≫ openι W) (by
    rintro _ ⟨s, rfl⟩
    exact hW.range_fromSpec.ge (q.left s).2)
  have h := (powerTupleHom X ι).naturality_apply g i
  have h' := (congrArg ((powerTupleHom X ι).app _) hg).trans hq
  exact ⟨CategoryOfElements.homMk _ v g (h.symm.trans h')⟩

end Tuples

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **A crystal that is bounded above at a smooth chart** is so at all points that it reaches. -/
theorem homologyVanishes_of_isLE_of_hom {P : ClassicalPrestack k} {w : P.obj}
    [Algebra.Smooth k (P.p.obj w)] {d : ℕ} (c : CoordinateSystem k (P.p.obj w) (Fin d))
    {M : StableHomotopy (isStableCategory_qcoh P.deRham)} {b : ℤ}
    (h : ((chartComplex w).obj M).IsLE b) {y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌}
    (g : w ⟶ classicalPointAt y) {n : ℤ} (hn : n < -b) :
    ∀ a, ((valueTuple P.deRham M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨F, hF⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh P.deRham) b M.as.as
  have hs := (hF F).2 ⟨Iso.refl _⟩
  obtain ⟨_, -, -⟩ := full_faithful_surjective_sliceToScheme P (𝟙 (pointSpec w))
  let v : (P.mapsFrom w).Elements := ⟨classicalPointAt y, ULift.up g⟩
  let φ : (sliceSection P (𝟙 (pointSpec w))).obj
      ((sliceToScheme P (𝟙 (pointSpec w))).obj v) ⟶ v :=
    (sliceToScheme P (𝟙 (pointSpec w))).preimage
      (eqToHom (Functor.congr_obj (sliceSection_comp P (𝟙 (pointSpec w))) _))
  obtain ⟨z, ⟨e⟩⟩ := exists_edge_dgPointsMap (pointFunctor P (𝟙 (pointSpec w))) y
    ((CategoryOfElements.π (P.mapsFrom w)).map φ)
  let X₀ : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨_, SatakeTheory.MainEquivalence.smoothSeparatedFiniteType_spec (P.p.obj w)⟩
  have hc := isConnectiveSheaf_of_chartsVanish X₀
    (F := (Frame.pointRestriction P w).app _ F) fun m hm c' hs' hc' =>
      (homologyVanishes_valueTuple_iff_of_isShift (isShift_underlyingPullback _ hs) _ m).2
        ((SatakeTheory.MainEquivalence.chartsVanish_iff_isZero_homology c
          ((chartRestriction w).obj M) (m - b)).2
            ((DerivedCategory.isLE_iff _ _).1 h _ (by lia)) c' hs' hc')
  have hz : ∀ a, ∀ m : ℤ, m < 0 → ((valueTuple P.deRham F
      ((dgPointsMap (deRhamMap (pointFunctor P (𝟙 (pointSpec w))))).app _ z)).obj
        a).toDGModule.HomologyVanishes m :=
    (congrArg (fun T : SemifreeTuple k => ∀ a, ∀ m : ℤ, m < 0 →
      (T.obj a).toDGModule.HomologyVanishes m) (valueTuple_pullback _ F z)).mp (hc z)
  have hy := connective_valueTuple_of_edge F (isCoCartesianFibration_moduleFamilyProj k) e hz
  have key := (homologyVanishes_valueTuple_iff_of_isShift hs y (n + b)).1 fun a =>
    hy a _ (by lia)
  rwa [add_sub_cancel_right] at key

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Crystals on tuples of points** that are bounded above at all smooth points are so at all
derived points. -/
theorem homologyVanishes_of_isLE_chartComplex {ι : Type u} [Finite ι]
    {M : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))} {b : ℤ}
    (h : ∀ (w : (pointsStack X ι).obj) [Algebra.Smooth k ((pointsStack X ι).p.obj w)],
      ((chartComplex w).obj ((sheafPullback (stackTuples X ι)).obj M)).IsLE b)
    (y) {n : ℤ} (hn : n < -b) (a) :
    ((valueTuple (tuplesDeRham X ι) M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  have := isIso_stackTuples X ι
  have := isIso_powerTupleHom X ι
  obtain ⟨y, rfl⟩ : ∃ y', (dgPointsMap (stackTuples X ι)).app _ y' = y := by
    refine ⟨(dgPointsMap (inv (stackTuples X ι))).app _ y, ?_⟩
    rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, IsIso.inv_hom_id, dgPointsMap_id]
    rfl
  revert a
  refine (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
    (valueTuple_pullback (stackTuples X ι) M.as.as y)).mp ?_
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have : Smooth (power X ι).hom :=
    property_power_hom @Smooth (SmoothOfRelativeDimension.smooth 1 X.hom) ι
  choose W hx hW d c using exists_isAffineOpen_coordinateSystem (k := k) (X := power X ι)
  let H : (pointsStack X ι).toBasedCategory ⥤ᵇ
      (LanglandsTheory.CrystalPoint.schemePrestack (power X ι)).toBasedCategory :=
    ofFunctorMap (inv (powerTupleHom X ι))
  refine homologyVanishes_of_cover (P := fun x => (deRhamMap H).hom.left.app _ ⁻¹'
    deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map (openι (W x))))
      (fun x => isZariskiOpen_preimage_map _
        (have : IsOpenImmersion (openι (W x)).left := inferInstanceAs (IsOpenImmersion (W x).ι)
        isZariskiOpen_chart _))
      (fun v hv => exists_mem_deRhamImage_openι (fun x => ⟨x, hx x⟩) _
        (isField_pointRing_map _ v hv)) _ n (fun z ⟨x, q, hq⟩ => ?_) y
  have hA : Algebra.Smooth k Γ((power X ι).left, W x) :=
    SmoothCrystals.smooth_functions (k := k) (hW x)
  obtain ⟨g⟩ := nonempty_tupleChart_hom X ι (hW x) (classicalPointAt z) q
    ((congrArg ((powerTupleHom X ι).app _) hq).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.inv_hom_id (powerTupleHom X ι)) _) (classicalPointAt z).2))
  have : Algebra.Smooth k ((pointsStack X ι).p.obj (tupleChart (hW x))) := hA
  exact homologyVanishes_of_isLE_of_hom (w := tupleChart (hW x)) (c x).some (h _) g hn

end MainEquivalence

end
