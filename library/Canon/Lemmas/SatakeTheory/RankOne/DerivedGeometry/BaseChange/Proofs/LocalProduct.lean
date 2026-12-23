import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.SliceData
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.AffineDescent.ModelCone
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaConverse
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AffineSheaves.DualisablePoint
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection

/-!
# Pushforward from a product with an affine prestack

Let `G` be a prestack over a field of characteristic zero whose pushforward to the point exists
and preserves small colimits; the compact sheaves on `G` need not be dualisable, as on the de
Rham prestack of a variety.  Let `U` have a strongly initial dg point, as the slice under a dg
point, and let `W` be the product of `U` and `G`.  As affine left fibrations satisfy the
projection formula, pushforward along `W ⟶ U` exists, preserves small colimits, is pointwise and
satisfies the projection formula (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.isAffineMorphism_of_isStronglyInitial`: maps between slices.
* `DerivedGeometry.Prestack.satisfiesProjectionFormula_of_affine`: affine left fibrations.
* `DerivedGeometry.Prestack.exists_localProductPushforward`: the pushforward along `W ⟶ U`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- A component edge is invertible when its edge is. -/
private theorem isInvertibleEdge_componentEdge {C D : SSet.QCat.{u + 1}} {f g : C ⟶ D}
    (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) (x : C.obj _⦋0⦌)
    (hi : InfinityCat.IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))) :
    InfinityCat.IsInvertibleEdge (TwoCells.componentEdge h h₀ h₁ x) :=
  isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl hi

/-- A map between prestacks with strongly initial dg points is affine on dg points. -/
theorem isAffineMorphism_of_isStronglyInitial {U V : Prestack k} (j : U ⟶ V)
    {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    {y : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) :
    IsAffineMorphism (dgPointsMap j) :=
  isAffineMorphism_of_hasPushouts (hasPushouts_dgAlgebra k) (leftFibrations_dgPointsAlgebra V)
    (by rw [dgPointsMap_algebra]; exact leftFibrations_dgPointsAlgebra U) hy hx

variable (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- **The projection formula for an affine left fibration**, for every right adjoint. -/
theorem satisfiesProjectionFormula_of_affine {W' W : Prestack k} (a : W' ⟶ W)
    (hal : SSet.leftFibrations (Hom.points a)) (ha : IsAffineMorphism (Hom.points a))
    {G : underlyingQCat (qcohMonoidal hq W') ⟶ underlyingQCat (qcohMonoidal hq W)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq W) (D := qcohMonoidal hq W')
        (isSymMonFunctor_pullback hq a)) G) :
    SatisfiesProjectionFormula (C := qcohMonoidal hq W) (D := qcohMonoidal hq W')
      (isSymMonFunctor_pullback hq a) adj := by
  obtain ⟨Γ, adjC, h⟩ := exists_affineProjection hq a hal ha
  exact Operators.satisfiesProjectionFormula_of_isIso_projectionMap (C := qcohMonoidal hq W)
    (D := qcohMonoidal hq W') (isSymMonFunctor_pullback hq a) adj adjC h

variable {G U W : Prestack k} {Gq : underlyingQCat (qcohMonoidal hq G) ⟶
    underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq G) (isSymMonFunctor_pullback hq (toPoint G))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)
  {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hx₀ : IsStronglyInitial x.1.1)
  {π' : W ⟶ U} {v : W ⟶ G} (hπ : SSet.leftFibrations (Hom.points π'))
  (w : π' ≫ toPoint U = v ≫ toPoint G)
  (hW : IsPullback (dgPointsMap v) (dgPointsMap π') (dgPointsMap (toPoint G))
    (dgPointsMap (toPoint U)))

include hq adjq hGq hx₀ hπ w hW in
/-- **Pushforward from a product with an affine prestack**: it exists, is pointwise, preserves
small colimits and satisfies the projection formula. -/
theorem exists_localProductPushforward :
    HasPointwisePushforward π' ∧
      ∃ G', ∃ adj' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq U)
          (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π')) G',
        SSet.PreservesSmallColimits.{u} G'.hom ∧
          SatisfiesProjectionFormula (C := qcohMonoidal hq U) (D := qcohMonoidal hq W)
            (isSymMonFunctor_pullback hq π') adj' := by
  have hT := isEquivalence_toAnimated k
  have htri := InfinityFoundations.exists_isTriangulated_hoFunctor
  have := quasicategory_dgPoints U
  have := quasicategory_dgPoints W
  have := quasicategory_dgPoints G
  have := quasicategory_dgPoints (Prestack.point k)
  have := pointSlice.quasicategory_base U
  have := pointSlice.quasicategory_base W
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_point (k := k)
  have hx : IsStronglyInitial x := isStronglyInitial_dgPoint_of_point hT U hx₀
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial U hx
  have hUl := leftFibrations_dgPointsMap (toPoint U) U.property
  have hUa := isAffineMorphism_of_isStronglyInitial (toPoint U) hx hy
  obtain ⟨Gu, adju, huc, hucons⟩ := exists_adjunction_affine hq (toPoint U) hUl hUa
  obtain ⟨Gv, adjv, hvc, -⟩ := exists_adjunction_affine hq v
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hW.flip hUl)
    (hUa.of_isPullback hW.flip (leftFibrations_dgPointsMap (toPoint G) G.property))
  have hsW : ∀ z : (underlyingQCat (qcohMonoidal hq W)).obj _⦋0⦌,
      (qcohMonoidal hq W).IsUnitObject z → ∀ d, Small.{u} (hoObj z ⟶ hoObj d) :=
    fun z hz d => small_hom_unit_of_adjunction hq v adjv (fun z hz d =>
      small_hom_unit_of_adjunction hq (toPoint G) adjq (fun z _ d => by
        have hP := isCompactlyGenerated_of_isStronglyInitial hy
        have : Quasicategory (QCoh (Prestack.point k) : SSet.{u + 1}) := hP.1
        exact (hasSmallFillers_of_locallySmall hP.2.2.1).small_hom z d) hz d) hz d
  obtain ⟨G', ⟨adj'⟩⟩ := exists_adjunction_of_small_hom_unit hq htri hE π' hsW
  have hG' := preservesSmallColimits_localPushforward hq adjv adjq hGq adju huc hucons hvc w adj'
  refine ⟨exists_isPointwiseFinal_of_isStronglyFinal_mapSquare hq.1 hq₁ π' rfl adj' fun p => ?_,
    G', adj', hG', satisfiesProjectionFormula_underlyingPullback_of_affine hq hE π' adj' hG'⟩
  let r := pointSlice.toBase U p.1.1
  let x' := pointSlice.identityDGPoint U p
  have hx' : IsStronglyInitial x' := pointSlice.isStronglyInitial_identityDGPoint U p hT
  have hrp := pointSlice.leftFibrations_points U p.1.1
  have hr : SSet.leftFibrations (dgPointsMap r) := leftFibrations_dgPointsMap r hrp
  have hra : IsAffineMorphism (dgPointsMap r) := isAffineMorphism_of_isStronglyInitial r hx' hx
  let a := strictPullback.snd r π' hπ
  let π'' := strictPullback.fst r π' hπ
  have hsq := (strictPullback.isPullback_dgPointsMap r π' hπ).flip
  have hsqp := strictPullback.isPullback_points r π' hπ
  have hal : SSet.leftFibrations (Hom.points a) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsqp hrp
  have hap : IsAffineMorphism (Hom.points r) :=
    AffineDescent.isAffineMorphism_forget hT U.property hx₀ p.1.1
  have haa : IsAffineMorphism (Hom.points a) := hap.of_isPullback hsqp hπ
  have hQ : underlyingPullback π' ≫ underlyingPullback a =
      underlyingPullback r ≫ underlyingPullback π'' := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, strictPullback.condition]
  refine ⟨_, _, r, a, π'', hQ, x', hsq, hr, pointSlice.dgPointsMap_identityDGPoint U p, hx', ?_⟩
  have := quasicategory_dgPoints (pointSlice U p.1.1)
  have hE' := pointSlice.isEquivalence_underlyingEvaluation U p hT hq.1
  obtain ⟨hPr, hGr⟩ := hasPointwisePushforward_and_forall_adjoint r hr hra
    (underlyingQCat (qcohMonoidal hq U)).property
    (underlyingQCat (qcohMonoidal hq (pointSlice U p.1.1))).property
  obtain ⟨Gr, ⟨adjr⟩⟩ := exists_adjunction_of_extensions hq.1 r rfl hq₁ hPr
    (underlyingQCat (qcohMonoidal hq (pointSlice U p.1.1))).property
    (underlyingQCat (qcohMonoidal hq U)).property
  obtain ⟨Ga, adja, -, -⟩ := exists_adjunction_affine hq a (leftFibrations_dgPointsMap a hal)
    (isAffineMorphism_dgPointsMap a hal hT haa)
  obtain ⟨G'', ⟨adj''⟩⟩ := exists_adjunction_of_small_hom_unit hq htri hE' π'' fun z hz d =>
    small_hom_unit_of_adjunction hq a adja hsW hz d
  obtain ⟨e₀, he₀⟩ := Operators.exists_unitObject (qcohMonoidal hq (pointSlice U p.1.1))
  obtain ⟨d, hd, hdi⟩ := Adjunction.isExchangeEquivalence_of_isStronglyFinal adjr adja
    (ObjectProperty.homMk (underlyingPullback π')) (ObjectProperty.homMk (underlyingPullback π''))
    hQ.symm fun y => isStronglyFinal_mapSquare_counitObject hq.1 r rfl hq₁ hPr adjr
      (leftFibrations_dgPointsMap π' hπ) hsq.flip hQ.symm y
  exact Adjunction.isStronglyFinal_mapSquare_counitObject adj' adj''
    (ObjectProperty.homMk (underlyingPullback r)) (ObjectProperty.homMk (underlyingPullback a)) hQ
    (Operators.isExchangeEquivalence_of_projectionFormula
      (Y := qcohMonoidal hq U) (X₁ := qcohMonoidal hq W) (X₂ :=
        qcohMonoidal hq (pointSlice U p.1.1))
      (X := qcohMonoidal hq (strictPullback r π' hπ)) (isSymMonFunctor_pullback hq π')
      (isSymMonFunctor_pullback hq r) (isSymMonFunctor_pullback hq a)
      (isSymMonFunctor_pullback hq π'') adj' adjr adja adj''
      (pullback_square (strictPullback.condition r π' hπ))
      (satisfiesProjectionFormula_underlyingPullback_of_affine hq hE π' adj' hG')
      (satisfiesProjectionFormula_underlyingPullback_of_affine hq hE r adjr (hGr Gr adjr).1)
      (satisfiesProjectionFormula_of_affine hq a hal haa adja)
      (hGr Gr adjr).2 hd he₀ (isInvertibleEdge_componentEdge _ _ _ _ (hdi _)))

end SatakeTheory.RankOne.DerivedGeometry.Prestack
