import Canon.Lemmas.CategoryTheory.UniversalArrowExchange
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.InfinityCat.FinalObjectsBijective

/-!
# Left adjoints at affine points are universal

Pullback of sheaves along any map commutes with pushforward along maps of affine prestacks, as
the latter are pointwise.  So an arrow universal to pullback from an affine prestack stays
universal after every change of the affine point, and a map is universally left adjointable as
soon as pullback from each affine point of its target to the fibre product is a right adjoint.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `DerivedGeometry.Prestack.isKeptUniversal_of_hasPointwisePushforward`: universal arrows are
  kept along maps with pointwise pushforward.
* `DerivedGeometry.Prestack.hasPointwisePushforward_proj_spec`: maps of affine prestacks.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.of_isRightAdjoint`: the criterion.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

/-- The two composites in a commutative square of simplicial sets agree on a vertex. -/
theorem app_app_eq_of_square {S T T' W : SSet.{u}} {a : S ⟶ T} {b : T ⟶ W} {c : S ⟶ T'}
    {e : T' ⟶ W} (h : a ≫ b = c ≫ e) (v : S _⦋0⦌) :
    b.app _ (a.app _ v) = e.app _ (c.app _ v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v

section Pointwise

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X V U : Prestack k}

/-- **Universal arrows are kept along a map with pointwise pushforward.** -/
theorem isKeptUniversal_of_hasPointwisePushforward
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (hq : IsCoCartesianFibration (moduleOneProj k)) [SSet.Quasicategory (DGAlgebra k)]
    (φ : X ⟶ V) (r : U ⟶ V) (hP : HasPointwisePushforward (pathReplacement.proj r))
    {M : qcohHo.obj (op X)} {N : qcohHo.obj (op V)} {η : M ⟶ (sheafPullback φ).obj N}
    (hη : (sheafPullback φ).IsUniversalArrowTo η) :
    IsKeptUniversal (fibreProduct.toPathReplacement_proj φ r).symm η := by
  have := quasicategory_dgPoints V
  have := quasicategory_qcoh V
  have := quasicategory_qcoh X
  have := quasicategory_qcoh (pathReplacement r)
  have := quasicategory_qcoh (Prestack.fibreProduct φ r)
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_extensions hM (pathReplacement.proj r) rfl hq hP
    (quasicategory_qcoh _) (quasicategory_qcoh _)
  have hQ : underlyingPullback (pathReplacement.proj r) ≫
      underlyingPullback (fibreProduct.toPathReplacement φ r) =
        underlyingPullback φ ≫ underlyingPullback (fibreProduct.fst φ r) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp,
      fibreProduct.toPathReplacement_proj φ r]
  refine Functor.IsUniversalArrowTo.map_of_final
    (sheafPullback_square (fibreProduct.toPathReplacement_proj φ r).symm) hη fun W => ?_
  obtain ⟨d₀, rfl⟩ := HomotopyCategory.mk_surjective W
  let d : (QCoh (pathReplacement r) : SSet.{u + 1}) _⦋0⦌ := d₀
  have hd := adj.isStronglyFinal_counitObject d
  replace hd := (congrArg IsStronglyFinal
    (Adjunction.counitObject_eq_pointOfEdge adj d)).mp hd
  refine ⟨HomotopyCategory.mk (G.hom.app _ d),
    HomotopyCategory.homMk (adj.counitArrow d).toTruncated, fun N₀ => ?_, fun M₀ => ?_⟩
  · obtain ⟨x₀, rfl⟩ := HomotopyCategory.mk_surjective N₀
    let x : (QCoh V : SSet.{u + 1}) _⦋0⦌ := x₀
    have key := overObjects.bijective_map_comp_of_isStronglyFinal
      (F := underlyingPullback (pathReplacement.proj r)) hd x
    exact key
  · obtain ⟨x₀, rfl⟩ := HomotopyCategory.mk_surjective M₀
    let x : (QCoh X : SSet.{u + 1}) _⦋0⦌ := x₀
    let v : (QCoh V : SSet.{u + 1}) _⦋0⦌ := G.hom.app _ d
    let ε₀ : SSet.Edge ((underlyingPullback (pathReplacement.proj r)).app _ v) d :=
      adj.counitArrow d
    have hv : (underlyingPullback (fibreProduct.toPathReplacement φ r)).app _
          ((underlyingPullback (pathReplacement.proj r)).app _ v) =
        (underlyingPullback (fibreProduct.fst φ r)).app _ ((underlyingPullback φ).app _ v) :=
      app_app_eq_of_square hQ v
    let ε₁ := SSet.Edge.map ε₀ (underlyingPullback (fibreProduct.toPathReplacement φ r))
    let ε' := ε₁.ofEq hv rfl
    have h := isStronglyFinal_mapSquare_toPathReplacement r φ hM hq hP adj hQ d
    rw [Adjunction.counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
      overObjects.pointOfEdge_mapSquare (adj.counitArrow d) ε' rfl] at h
    refine (congrArg Function.Bijective (funext fun g => congrArg (_ ≫ ·) ?_)).mp
      (overObjects.bijective_map_comp_of_isStronglyFinal h x)
    exact (eqToHom_comp_homMk ε₁ hv _).symm

end Pointwise

variable {k : Type u} [Field k] [CharZero k] (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

omit [CharZero k] in
/-- An affine prestack has a strongly initial dg point. -/
theorem exists_isStronglyInitial_dgPoints_of_point {Y : Prestack k}
    (h : ∃ x : Y.points _⦋0⦌, InfinityCat.IsStronglyInitial x) :
    ∃ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, InfinityCat.IsStronglyInitial y :=
  (exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_dgPoints_fst hT Y)).2 h

/-- **Pushforward along a map of affine prestacks is pointwise.** -/
theorem hasPointwisePushforward_proj_spec {A A' : (animatedAlgebras k) _⦋0⦌}
    (r : Spec A' ⟶ Spec A) : HasPointwisePushforward (pathReplacement.proj r) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hA : InfinityCat.IsStronglyInitial (Spec.identityPoint A') :=
    InfinityCat.HomInitial.isStronglyInitial_identity A'
  have hp := InfinityCat.pathFibreProduct.trivialFibrations_snd_id r.hom (Spec A).property
  have hR : ∃ x : (pathReplacement r).points _⦋0⦌, InfinityCat.IsStronglyInitial x := by
    refine ⟨(Hom.points (pathReplacement.incl r)).app _ (Spec.identityPoint A'),
      (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration hp _).1 ?_⟩
    exact (congrArg (fun m : Spec A' ⟶ Spec A' => InfinityCat.IsStronglyInitial
      ((Hom.points m).app (op ⦋0⦌) (Spec.identityPoint A'))) (pathReplacement.incl_snd r)).mpr hA
  have hj := pathReplacement.leftFibrations_dgPoints r
  have hv : SSet.leftFibrations (dgPoints.algebra (Spec A)) := leftFibrations_dgPointsAlgebra _
  have haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj r)) :=
    isAffineMorphism_of_isStronglyInitial (hasPushouts_dgAlgebra k) _ hv
      (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hj hv)
      (exists_isStronglyInitial_dgPoints_of_point hT hR)
      (exists_isStronglyInitial_dgPoints_of_point hT
        ⟨_, InfinityCat.HomInitial.isStronglyInitial_identity A⟩)
  obtain ⟨-, -, -, h, -⟩ := exists_affinePushforward (pathReplacement.proj r) hj haff
    (quasicategory_qcoh _) (quasicategory_qcoh _)
  exact h

/-- **A map is universally left adjointable as soon as pullback from every affine point to the
fibre product has universal arrows out of all sheaves.** -/
theorem IsUniversallyLeftAdjointable.of_isRightAdjoint [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)] {X V : Prestack k} {f : X ⟶ V}
    (h : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V),
      (sheafPullback (fibreProduct.snd f t)).IsRightAdjoint) :
    IsUniversallyLeftAdjointable f := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  rw [isUniversallyLeftAdjointable_iff_forall]
  intro A t M
  have := h A t
  let adj := Adjunction.ofIsRightAdjoint (sheafPullback (fibreProduct.snd f t))
  have : (sheafPullback (fibreProduct.snd (𝟙 V) t)).IsEquivalence :=
    isEquivalence_qcohHo_map_of_rlp _
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id t.hom V.property)
  obtain ⟨η, hη, hc⟩ := exists_universalArrow_of_equivalence_left (a := fibreProduct.snd f t)
    (a₁ := fibreProduct.toPathReplacement f t) (κ := 𝟙 (Prestack.fibreProduct f t))
    (ι := fibreProduct.snd (𝟙 V) t)
    (by rw [Category.id_comp, fibreProduct.toPathReplacement_snd]) M
    (adj.isUniversalArrowTo_unit ((sheafPullback (𝟙 (Prestack.fibreProduct f t))).objPreimage M))
  refine ⟨_, η, hη, fun A' r t' e => ?_⟩
  subst e
  refine (hc _ _ _ _ _ _ _ _ _ _ (fibreProduct.pasteSnd f t r)
    (fibreProduct.snd (𝟙 V) (r ≫ t) ≫ pathReplacement.incl r)
    (isEquivalence_qcohHo_map_pasteSnd f t r) (isEquivalence_qcohHo_map_snd_incl t r)
    (fibreProduct.toPathReplacement_proj (fibreProduct.snd f t) r).symm
    (toPathReplacement_mapRight f r rfl).symm (fibreProduct.pasteSnd_toPathReplacement f t r)
    ?_ ?_).1 (isKeptUniversal_of_hasPointwisePushforward hM
      (hM.of_isPullback isPullback_moduleOneProj) _ r (hasPointwisePushforward_proj_spec hT r)
      (adj.isUniversalArrowTo_unit _))
  · rw [fibreProduct.pasteSnd, fibreProduct.lift_fst, Category.comp_id]
  · rw [Category.assoc, pathReplacement.incl_proj, fibreProduct.mapRight_snd]

end SatakeTheory.RankOne.DerivedGeometry.Prestack
