import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours
import Canon.Lemmas.SatakeTheory.CrystalMaps.PushedUnits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTransform

/-!
# Pullback to a product

Let pushforward from a prestack `Y` to the point preserve colimits.  By base change and the
projection formula pullback from `W` to `W × Y` is bijective on maps between two sheaves as soon as
tensoring the unit of `Y` over the point with the second one is bijective on maps from the first.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.bijective_pullbackColourMap_prodFst`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral.RankOne LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}
  {G : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq (point k))}
  (a : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
    (D := qcohMonoidal hq Y) (isSymMonFunctor_pullback hq (toPoint Y))) G)
  (hG : SSet.PreservesSmallColimits.{u} G.hom)

include a hG

/-- **Pullback to a product** is bijective where the unit of the second factor is. -/
theorem bijective_pullbackColourMap_prodFst {R₀ : ColoursQCoh hq Y ⥤ ColoursQCoh hq (point k)}
    (adj₀ : pullbackColourMap hq (toPoint Y) ⊣ R₀) {W : Prestack k} {M N : ColoursQCoh hq W}
    (h : Function.Bijective fun f : M ⟶ N ⊗ (pullbackColourMap hq (toPoint W)).obj (𝟙_ _) =>
      f ≫ N ◁ (pullbackColourMap hq (toPoint W)).map (adj₀.unit.app (𝟙_ _))) :
    Function.Bijective ((pullbackColourMap hq (prod.fst W Y)).map : (M ⟶ N) → _) := by
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  have hw : prod.snd W Y ≫ toPoint Y = prod.fst W Y ≫ toPoint W := toPoint_ext _ _
  have hC : IsPullback (dgPointsMap (prod.snd W Y)) (dgPointsMap (prod.fst W Y))
      (dgPointsMap (toPoint Y)) (dgPointsMap (toPoint W)) :=
    isPullback_dgPointsMap_of_points (LanglandsTheory.isPullback_points_prodSnd W Y) hw
  -- pushforward along the projection and to the point
  obtain ⟨S, b, hS⟩ := exists_pushforward_of_isSliceProduct hq
    (IsSliceProduct.of_isPullback_toPoint (leftFibrations_points_prodFst W Y) hC) a hG
  have hloc : IsSliceProduct Y (toPoint Y) Y.property := fun z => by
    refine ⟨strictPullback.snd (pointSlice.toBase (point k) z.1.1) (toPoint Y) Y.property, ?_⟩
    rw [toPoint_ext (toPoint (pointSlice (point k) z.1.1)) (pointSlice.toBase (point k) z.1.1)]
    exact (strictPullback.isPullback_dgPointsMap _ _ _).flip
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq W) (D := qcohMonoidal hq (prod W Y))
    (isSymMonFunctor_pullback hq (prod.fst W Y)) b
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (prod.fst W Y))
  -- base change along the square of the product
  have hw' : pullback (toPoint W) ≫ pullback (prod.fst W Y) =
      pullback (toPoint Y) ≫ pullback (prod.snd W Y) := by
    rw [← pullback_comp, ← pullback_comp, hw]
  have hQ : underlyingPullback (toPoint Y) ≫ underlyingPullback (prod.snd W Y) =
      underlyingPullback (toPoint W) ≫ underlyingPullback (prod.fst W Y) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hw]
  obtain ⟨e, _, he⟩ := exists_strictColourSquare (Y := qcohMonoidal hq (point k))
    (X₁ := qcohMonoidal hq Y) (X₂ := qcohMonoidal hq W) (X := qcohMonoidal hq (prod W Y))
    (isSymMonFunctor_pullback hq (toPoint Y)) (isSymMonFunctor_pullback hq (toPoint W))
    (isSymMonFunctor_pullback hq (prod.snd W Y)) (isSymMonFunctor_pullback hq (prod.fst W Y)) hw'
  have := isIso_exchangeMap_of_isExchangeEquivalence (Y := qcohMonoidal hq (point k))
    (X₁ := qcohMonoidal hq Y) (X₂ := qcohMonoidal hq W) (X := qcohMonoidal hq (prod W Y))
    (isSymMonFunctor_pullback hq (toPoint Y)) (isSymMonFunctor_pullback hq (toPoint W))
    (isSymMonFunctor_pullback hq (prod.snd W Y)) (isSymMonFunctor_pullback hq (prod.fst W Y)) hw'
    (Adjunction.isExchangeEquivalence_of_isStronglyFinal a b
      (ObjectProperty.homMk (underlyingPullback (toPoint W)))
      (ObjectProperty.homMk (underlyingPullback (prod.snd W Y))) hQ fun d =>
        isStronglyFinal_mapSquare_of_leftFibration hq.1 hq₁ (toPoint Y) Y.property
          (hasPointwisePushforward_of_isSliceProduct hq hloc a hG) a (toPoint W) hC hQ d)
    adj₀ adj e he ((pullbackColourMap hq (toPoint Y)).obj (𝟙_ _))
  have := isIso_projectionMap (C := qcohMonoidal hq W) (D := qcohMonoidal hq (prod W Y))
    (isSymMonFunctor_pullback hq (prod.fst W Y)) b hS adj N
    ((pullbackColourMap hq (prod.snd W Y)).obj ((pullbackColourMap hq (toPoint Y)).obj (𝟙_ _)))
  exact bijective_map_of_bijective_tensor adj e adj₀ h

end SatakeTheory

end
