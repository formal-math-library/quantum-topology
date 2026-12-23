import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.ConservativeSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PerfectCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ProductDuality
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTransform

/-!
# Duality along the projection of a product with a perfect stack

Let `Y` be a perfect Artin stack whose global sections carry sheaves with duals to complexes with
duals.  Let the sheaf `E` on `Y` represent the maps from global sections to the unit and have a
dual `Q`.  Then the direct image of a sheaf `M` on `W × Y` to any prestack `W` is the value at the
tensor product of `M` with the pullback of `Q` of a left adjoint of pullback from `W`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main definition

* `SatakeTheory.CoarseFunctor.Vanishing.IsInverseDualising`: duality for projections from products.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.isInverseDualising_of_isPerfectArtinStack`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y W : Prestack k}

/-- A sheaf `Q` on `Y` is **inverse dualising** if the direct image of every sheaf `M` on a product
`W × Y` is the value of a left adjoint of pullback from `W` at `M ⊗ Q`. -/
def IsInverseDualising (Q : ColoursQCoh hm Y) : Prop :=
  ∀ (W : Prestack k) {A : ColoursQCoh hm W} {M : ColoursQCoh hm (prod W Y)}
    {θ : (pullbackColourMap hm (prod.fst W Y)).obj A ⟶ M},
    (∀ B, Function.Bijective fun φ : B ⟶ A => (pullbackColourMap hm (prod.fst W Y)).map φ ≫ θ) →
      ∃ ζ : M ⊗ (pullbackColourMap hm (prod.snd W Y)).obj Q ⟶
        (pullbackColourMap hm (prod.fst W Y)).obj A,
        (pullbackColourMap hm (prod.fst W Y)).IsUniversalArrowTo ζ

variable {Γ : ColoursQCoh hm Y ⥤ ColoursQCoh hm (point k)}
  (adjΓ : pullbackColourMap hm (toPoint Y) ⊣ Γ) (hY : IsPerfectArtinStack Y)

include hY

/-- Global sections satisfy the projection formula. -/
theorem isIso_projectionMap_toPoint (x : ColoursQCoh hm (point k)) (c : ColoursQCoh hm Y) :
    IsIso (adjΓ.projectionMap x c) := by
  obtain ⟨G, adj, hpf, -⟩ :=
    exists_pushforward_perfect hm (toPoint Y) hY (isPerfectArtinStack_pointPrestack k)
  exact isIso_projectionMap (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm Y)
    (isSymMonFunctor_pullback hm (toPoint Y)) adj hpf adjΓ x c

/-- **The square of a product** satisfies base change and the projection formula. -/
theorem exists_productSquare {S : ColoursQCoh hm (prod W Y) ⥤ ColoursQCoh hm W}
    (adjS : pullbackColourMap hm (prod.fst W Y) ⊣ S) :
    ∃ e : pullbackColourMap hm (toPoint W) ⋙ pullbackColourMap hm (prod.fst W Y) ≅
        pullbackColourMap hm (toPoint Y) ⋙ pullbackColourMap hm (prod.snd W Y),
      NatTrans.IsMonoidal e.hom ∧ (∀ c, IsIso (adjΓ.exchangeMap adjS e.hom c)) ∧
        ∀ x z, IsIso (adjS.projectionMap x z) := by
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hm.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨G, a, hG⟩ := exists_pushforward_toPoint hm Y hY.2.1 hY.2.2
  have hw : prod.snd W Y ≫ toPoint Y = prod.fst W Y ≫ toPoint W := toPoint_ext _ _
  have hC : IsPullback (dgPointsMap (prod.snd W Y)) (dgPointsMap (prod.fst W Y))
      (dgPointsMap (toPoint Y)) (dgPointsMap (toPoint W)) :=
    isPullback_dgPointsMap_of_points (LanglandsTheory.isPullback_points_prodSnd W Y) hw
  obtain ⟨S', b, hS⟩ := exists_pushforward_of_isSliceProduct hm
    (IsSliceProduct.of_isPullback_toPoint (leftFibrations_points_prodFst W Y) hC) a hG
  have hw' : pullback (toPoint W) ≫ pullback (prod.fst W Y) =
      pullback (toPoint Y) ≫ pullback (prod.snd W Y) := by
    rw [← pullback_comp, ← pullback_comp, hw]
  have hQ : underlyingPullback (toPoint Y) ≫ underlyingPullback (prod.snd W Y) =
      underlyingPullback (toPoint W) ≫ underlyingPullback (prod.fst W Y) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hw]
  obtain ⟨e, hmon, he⟩ := exists_strictColourSquare (Y := qcohMonoidal hm (point k))
    (X₁ := qcohMonoidal hm Y) (X₂ := qcohMonoidal hm W) (X := qcohMonoidal hm (prod W Y))
    (isSymMonFunctor_pullback hm (toPoint Y)) (isSymMonFunctor_pullback hm (toPoint W))
    (isSymMonFunctor_pullback hm (prod.snd W Y)) (isSymMonFunctor_pullback hm (prod.fst W Y)) hw'
  refine ⟨e, hmon, isIso_exchangeMap_of_isExchangeEquivalence (Y := qcohMonoidal hm (point k))
    (X₁ := qcohMonoidal hm Y) (X₂ := qcohMonoidal hm W) (X := qcohMonoidal hm (prod W Y))
    (isSymMonFunctor_pullback hm (toPoint Y)) (isSymMonFunctor_pullback hm (toPoint W))
    (isSymMonFunctor_pullback hm (prod.snd W Y)) (isSymMonFunctor_pullback hm (prod.fst W Y)) hw'
    (Adjunction.isExchangeEquivalence_of_isStronglyFinal a b
      (ObjectProperty.homMk (underlyingPullback (toPoint W)))
      (ObjectProperty.homMk (underlyingPullback (prod.snd W Y))) hQ fun d =>
        isStronglyFinal_mapSquare_of_leftFibration hm.1 hq₁ (toPoint Y) Y.property
          (hasPointwisePushforward_toPoint hm Y hY.2.1 hY.2.2) a (toPoint W) hC hQ d)
    adjΓ adjS e he, fun x z => isIso_projectionMap (C := qcohMonoidal hm W)
      (D := qcohMonoidal hm (prod W Y)) (isSymMonFunctor_pullback hm (prod.fst W Y)) b hS adjS x z⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

include adjΓ in
/-- **Duality along the projection**: the dual of the dualising sheaf is inverse dualising if global
sections keep sheaves with duals. -/
theorem isInverseDualising_of_isPerfectArtinStack
    (hΓ : ∀ n n' : ColoursQCoh hm Y, Nonempty (ExactPairing n n') →
      ∃ d, Nonempty (ExactPairing (Γ.obj n) d))
    {E : ColoursQCoh hm Y} {ε : Γ.obj E ⟶ 𝟙_ _}
    (hε : ∀ c, Function.Bijective fun h : c ⟶ E => Γ.map h ≫ ε) {Q : ColoursQCoh hm Y}
    [ExactPairing Q E] : IsInverseDualising Q := by
  intro W A M θ hθ
  let p := pullbackColourMap hm (prod.fst W Y)
  let q := pullbackColourMap hm (prod.snd W Y)
  obtain ⟨S, ⟨adjS⟩, hS⟩ := exists_pushforward_prodFst (hm := hm) hY W
  obtain ⟨e, _, _, _⟩ := exists_productSquare adjΓ hY adjS
  have := isIso_projectionMap_toPoint adjΓ hY
  let _ := Functor.Monoidal.mapExactPairing q Q E
  let := adjS.rightAdjointCommShift ℤ
  have := adjS.commShift_of_leftAdjoint ℤ
  have := adjS.isTriangulated_rightAdjoint
  obtain ⟨L, y, -, -, hy, hdet⟩ := exists_dualisable_family hY
  have key (x : ColoursQCoh hm W) (M : ColoursQCoh hm (prod W Y)) :
      Function.Bijective fun h : M ⟶ p.obj x ⊗ q.obj E =>
        S.map h ≫ exteriorTrace adjΓ adjS e.hom ε x := by
    choose y' hy' using hy
    let _ (l : L) : ExactPairing (C := ColoursQCoh hm Y) (y l) (y' l) := (hy' l).some
    let _ (l : L) := Functor.Monoidal.mapExactPairing q (y l) (y' l)
    let a (l : L) : p ⋙ tensorRight (q.obj (y l)) ⊣ tensorRight (q.obj (y' l)) ⋙ S :=
      adjS.comp (tensorRightAdjunction _ _)
    let θ := exteriorTrace adjΓ adjS e.hom ε x
    refine (bijectiveFrom S θ).prop_of_iso ((shiftFunctorZero _ ℤ).app M)
      (CompactLocalizing.prop_of_conservative.{u} (fun l => tensorRight (q.obj (y' l)) ⋙ S)
        (shiftBijectiveFrom θ) a (fun X hX => ?_) (fun l X n => ?_) M 0)
    · have ho (l : L) : toSkeleton (q.obj (y l)) =
          pullbackClass (prod.snd W Y) (toSkeleton (y l)) := Tori.toSkeleton_colourPullback _ _
      exact (detectZero_of_isPerfectArtinStack hY (fun l => ⟨_, hy' l⟩) hdet
        (isPointwiseEquivalence_of_isIso (prodSwap W Y).hom) ho).isZero X fun l V =>
          ((a l).homEquiv V X).subsingleton_congr.2 ⟨fun f g => (hX l).eq_of_tgt f g⟩
    · let F := p ⋙ tensorRight (q.obj (y l))
      obtain ⟨d, ⟨_⟩⟩ := hΓ _ _ ⟨(hy' l).some⟩
      exact (bijectiveFrom S θ).prop_of_iso ((F.commShiftIso n).app _)
        (bijective_exteriorTrace adjΓ adjS e.hom ε hε (n := y l) (n' := y' l) (d := d) _ x)
  obtain ⟨η, hη⟩ := exists_isUniversalArrowTo_of_exteriorTrace (Q := q.obj Q) adjΓ adjS e.hom ε
    fun x => key x M
  have : IsIso (adjS.homEquiv A M θ) := (isIso_iff_yoneda_map_bijective _).2 fun B => by
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      ((adjS.homEquiv B M).bijective.comp (hθ B))
    exact adjS.homEquiv_naturality_left φ θ
  exact ⟨_, (Functor.IsUniversalArrowTo.postcomp_iff (inv (adjS.homEquiv A M θ)) η).2 hη⟩

end SatakeTheory.CoarseFunctor.Vanishing
