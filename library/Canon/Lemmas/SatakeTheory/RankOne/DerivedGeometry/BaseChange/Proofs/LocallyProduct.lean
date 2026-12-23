import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocalProduct

/-!
# Pushforward along a map that is a product over slices

Let `π : P ⟶ B` be a left fibration on points whose pullback to the slice under every dg point is
the product of the slice with a prestack `G`, as a bundle of copies of `G` that is trivial at
every dg point.  If pushforward from `G` to the point preserves small colimits, then pushforward
along `π` exists, is pointwise, so commutes with every base change, and satisfies the projection
formula, although neither `B` nor `G` need have dualisable generators (Ben-Zvi, Francis and
Nadler, proof of Proposition 3.10; Gaitsgory and Rozenblyum, I.3, 2.2).

## Main results

* `DerivedGeometry.Prestack.IsSliceProduct`: the hypothesis.
* `DerivedGeometry.Prestack.hasPointwisePushforward_of_isSliceProduct`: it is pointwise.
* `DerivedGeometry.Prestack.exists_pushforward_of_isSliceProduct`: it exists and satisfies the
  projection formula.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The pullback of `π` to the slice under every dg point is the product with `G`. -/
def IsSliceProduct (G : Prestack k) {P B : Prestack k} (π : P ⟶ B)
    (hπ : SSet.leftFibrations (Hom.points π)) : Prop :=
  ∀ z : (dgPoints B : SSet.{u + 1}) _⦋0⦌,
    ∃ c : strictPullback (pointSlice.toBase B z.1.1) π hπ ⟶ G,
      IsPullback (dgPointsMap c) (dgPointsMap (strictPullback.fst (pointSlice.toBase B z.1.1) π hπ))
        (dgPointsMap (toPoint G)) (dgPointsMap (toPoint (pointSlice B z.1.1)))

omit [CharZero k] in
/-- Two maps to the point are equal. -/
theorem toPoint_ext {X : Prestack k} (f g : X ⟶ Prestack.point k) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
    ((Over.w _).trans ((Over.w _).symm.trans (Category.comp_id _)))))

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {G P B : Prestack k} {π : P ⟶ B} {hπ : SSet.leftFibrations (Hom.points π)}
  (hloc : IsSliceProduct G π hπ)
  {Gq : underlyingQCat (qcohMonoidal hq G) ⟶ underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq G) (isSymMonFunctor_pullback hq (toPoint G))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)

include hq hloc adjq hGq in
/-- The data over the slice under a dg point. -/
theorem exists_slicePushforward (z : (dgPoints B : SSet.{u + 1}) _⦋0⦌) :
    HasPointwisePushforward (strictPullback.fst (pointSlice.toBase B z.1.1) π hπ) ∧
      ∃ G', ∃ adj' : InfinityCat.Adjunction
          (underlyingFunctor (C := qcohMonoidal hq (pointSlice B z.1.1))
            (D := qcohMonoidal hq (strictPullback (pointSlice.toBase B z.1.1) π hπ))
            (isSymMonFunctor_pullback hq
              (strictPullback.fst (pointSlice.toBase B z.1.1) π hπ))) G',
        SSet.PreservesSmallColimits.{u} G'.hom ∧
          SatisfiesProjectionFormula (C := qcohMonoidal hq (pointSlice B z.1.1))
            (D := qcohMonoidal hq (strictPullback (pointSlice.toBase B z.1.1) π hπ))
            (isSymMonFunctor_pullback hq
              (strictPullback.fst (pointSlice.toBase B z.1.1) π hπ)) adj' := by
  have := pointSlice.quasicategory_base B
  obtain ⟨c, hc⟩ := hloc z
  exact exists_localProductPushforward hq adjq hGq
    (x := pointSlice.identityDGPoint B z) (HomInitial.isStronglyInitial_identity z.1.1)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (strictPullback.isPullback_points _ π hπ).flip hπ)
    (toPoint_ext _ _) hc

include hq hloc adjq hGq in
/-- **Pushforward along a map that is a product over slices is pointwise.** -/
theorem hasPointwisePushforward_of_isSliceProduct : HasPointwisePushforward π := by
  intro d
  have := quasicategory_dgPoints B
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  have h : HasSliceFinals (moduleOneProj k) (dgPoints.algebra B) (dgPointsMap π) := fun p =>
    ⟨_, _, dgPointsMap (pointSlice.toBase B p.1.1),
      dgPointsMap (strictPullback.fst (pointSlice.toBase B p.1.1) π hπ),
      dgPointsMap (strictPullback.snd (pointSlice.toBase B p.1.1) π hπ),
      (strictPullback.isPullback_dgPointsMap _ π hπ).flip, pointSlice.identityDGPoint B p,
      pointSlice.leftFibrations_dgPointsMap B _, pointSlice.dgPointsMap_identityDGPoint B p,
      pointSlice.isStronglyInitial_identityDGPoint B p (isEquivalence_toAnimated k), fun d' =>
        HasPointwisePushforward.exists_of_eq (exists_slicePushforward hq hloc adjq hGq p).1
          (dgPointsMap_algebra _).symm d'⟩
  obtain ⟨u, -, hu⟩ := h.exists_isPointwiseFinal_toComma hq₁ d
  exact ⟨u, hu⟩

include hq hloc adjq hGq in
/-- **Pushforward along a map that is a product over slices** exists, and every right adjoint of
pullback satisfies the projection formula. -/
theorem exists_pushforward_of_isSliceProduct :
    ∃ Gπ, ∃ adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq B)
        (D := qcohMonoidal hq P) (isSymMonFunctor_pullback hq π)) Gπ,
      SatisfiesProjectionFormula (C := qcohMonoidal hq B) (D := qcohMonoidal hq P)
        (isSymMonFunctor_pullback hq π) adj := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgPoints B
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  have hP := hasPointwisePushforward_of_isSliceProduct hq hloc adjq hGq
  obtain ⟨Gπ, ⟨adj⟩⟩ := exists_adjunction_of_extensions hq.1 π rfl hq₁ hP
    (underlyingQCat (qcohMonoidal hq P)).property (underlyingQCat (qcohMonoidal hq B)).property
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq B) (D := qcohMonoidal hq P)
    (isSymMonFunctor_pullback hq π) adj
  refine ⟨Gπ, adj, satisfiesProjectionFormula_of_isIso_projectionMap (C := qcohMonoidal hq B)
    (D := qcohMonoidal hq P) (isSymMonFunctor_pullback hq π) adj
    (CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq π)) fun M N => ?_⟩
  let r := fun y : (dgPoints B : SSet.{u + 1}) _⦋0⦌ => pointSlice.toBase B y.1.1
  let a := fun y => strictPullback.fst (r y) π hπ
  let v := fun y => strictPullback.snd (r y) π hπ
  refine isIso_projectionMap_of_pointwise (Y := qcohMonoidal hq B) (X₁ := qcohMonoidal hq P)
    (isSymMonFunctor_pullback hq π)
    (C' := fun y : (dgPoints B : SSet.{u + 1}) _⦋0⦌ => qcohMonoidal hq (pointSlice B y.1.1))
    (D' := fun y => qcohMonoidal hq (strictPullback (r y) π hπ))
    (p := fun y => pullback (r y)) (fun y => isSymMonFunctor_pullback hq (r y))
    (p' := fun y => pullback (v y)) (fun y => isSymMonFunctor_pullback hq (v y))
    (f' := fun y => pullback (a y)) (fun y => isSymMonFunctor_pullback hq (a y))
    adj (fun y => by rw [← pullback_comp, ← pullback_comp, strictPullback.condition])
    (fun d hd => isIso_of_forall_pullback hq r
      (fun y => ⟨y, _, pointSlice.dgPointsMap_identityDGPoint B y⟩) d hd)
    (fun y => ?_) (CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq π)) M N
  have := quasicategory_dgPoints (pointSlice B y.1.1)
  have hsq := strictPullback.isPullback_dgPointsMap (r y) π hπ
  obtain ⟨-, G', adj', -, hpf⟩ := exists_slicePushforward hq hloc adjq hGq y
  have hQ : underlyingPullback π ≫ underlyingPullback (v y) =
      underlyingPullback (r y) ≫ underlyingPullback (a y) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, strictPullback.condition]
  exact ⟨G', adj', Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
      (ObjectProperty.homMk (underlyingPullback (r y)))
      (ObjectProperty.homMk (underlyingPullback (v y))) hQ
      fun d => isStronglyFinal_mapSquare_counitObject hq.1 π rfl hq₁ hP adj
        (pointSlice.leftFibrations_dgPointsMap B _) hsq.flip hQ d, hpf⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack
