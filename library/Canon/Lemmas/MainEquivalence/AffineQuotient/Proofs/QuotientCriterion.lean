import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ChartEquivalence
import Canon.Lemmas.MainEquivalence.AffineQuotient.FibredModel
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitLoops

/-!
# Recognising quotient stacks

Let an affine algebraic group `G` act on `Spec R`, and let the quotient prestack map to a stack `W`
over the classifying stack of `G`.  If the fibre of `W` over the trivial torsor is `Spec R`, then
`W` is the quotient stack: torsors are trivial étale locally.

## Main results

* `MainEquivalence.rlp_monomorphisms_of_torsorFibre`: equivalences over a classifying stack.
* `MainEquivalence.IsAffineQuotient.isStronglyInitial_framedFibreMap`: the universal point.
* `MainEquivalence.isUniversalMapTo_of_framedPoint`: recognising quotient stacks.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral
open InfinityCat.LeftLocalization InfinityCat.mappingFibration SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] {S W Z : Over (animatedAlgebras k)} {η : classifyingPoints k H ⟶ S}

/-- **A left fibration of stacks over a classifying stack is an equivalence if it is one over the
trivial torsor.** -/
theorem rlp_monomorphisms_of_torsorFibre (hη : IsUniversalMapTo IsDerivedStack η)
    (hW : IsDerivedStack W) (hZ : IsDerivedStack Z) {b : W ⟶ Z} (hb : leftFibrations b.left)
    {r : Z ⟶ S} (hr : leftFibrations r.left) {P : SSet.{u + 1}} {q : P ⟶ W.left}
    {m : P ⟶ pullback r.left (sliceEnd (torsorVertex H η))}
    (sq : IsPullback q m b.left (pullback.fst _ _))
    (hm : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp m) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp b.left := by
  have hT := isEquivalence_toAnimated (k := k)
  refine leftFibrations.rlp_monomorphisms_of_locally hW.1 hZ.1 b hb fun z => ?_
  obtain ⟨c, b₀, t, ht, hw, hs⟩ := exists_descentCone_torsor hT H hη (r.left.app _ z)
  have := ht r.left hr
  have sq' : CommSq (SSet.const z : Δ[0] ⟶ Z.left) (SSet.const t) r.left b₀.left :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hw]⟩
  let b₁ : c.cone ⟶ Z := Over.homMk sq'.lift (by rw [← Over.w r, sq'.fac_right_assoc, Over.w b₀])
  refine ⟨c.diagram, c.cone, c.inclusion, inferInstance, b₁, t, restricts_of_isDerivedStack hW c,
    restricts_of_isDerivedStack hZ c, ht, ?_, fun s => ?_⟩
  · have e := congrArg SSet.yonedaEquiv sq'.fac_left
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  · obtain ⟨a, ha⟩ := hs s
    obtain ⟨y, hy, -⟩ := LeftClass.exists_pullback_vertex (f := r.left)
      (g := sliceEnd (torsorVertex H η)) ((c.inclusion.left ≫ b₁.left).app _ s) a
        (Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
          (c.inclusion.left ≫= sq'.fac_right) (op ⦋0⦌)) s) ha.symm)
    have e : (SSet.const ((c.inclusion.left ≫ b₁.left).app _ s) : Δ[0] ⟶ Z.left) =
        SSet.const y ≫ pullback.fst _ _ := by rw [SSet.const_comp, hy]
    rw [e]
    let y' : Δ[0] ⟶ pullback r.left (sliceEnd (torsorVertex H η)) := SSet.const y
    let l := sq.lift (pullback.fst b.left (y' ≫ pullback.fst _ _)) (pullback.snd _ _ ≫ y')
      (by rw [pullback.condition, Category.assoc])
    have hl : IsPullback l (pullback.snd _ _) m y' :=
      .of_right (by rw [sq.lift_fst]; exact .of_hasPullback _ _) (sq.lift_snd _ _ _) sq
    exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      hl hm

variable [Algebra.FiniteType k H] {c : AffineCoaction k H R}

/-- **The universal point is initial over the trivial torsor**, with the identity frame. -/
theorem IsAffineQuotient.isStronglyInitial_framedFibreMap {BG Z : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
    (h : IsAffineQuotient η c ζ f) {R' : CommAlgCat.{u} k} (a : CommAlgCat.of k R ⟶ R') [IsIso a] :
    IsStronglyInitial ((framedFibreMap η ζ f.hom h.comp_points).left.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨R', (a, 1)⟩ : (affineAction c).framed.QuotientPoint))) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations hη.1
  have hF : leftFibrations (pullback.snd f.hom.left (sliceEnd (torsorVertex H η)) ≫
      sliceEnd (torsorVertex H η) ≫ BG.obj.hom) :=
    leftFibrations.comp (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _
      h.leftFibrations_points) (leftFibrations.comp (leftFibrations_sliceEnd _) hη.1)
  have : Quasicategory (pullback f.hom.left (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations hF
  obtain ⟨x, hx, he⟩ := h.exists_isStronglyInitial_framed hη
  obtain ⟨α, hα⟩ := he ⟨R', a⟩ 1
  have e : (affineAction c).act R' 1⁻¹ a = a := by rw [inv_one, map_one]; rfl
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk a
  have hI {X : SSet.{u + 1}} {x y : X _⦋0⦌} {e : SSet.Edge x y} (I : e.InvStruct) :
      X.IsInvertibleEdge e.edge := ⟨I.ofEq rfl⟩
  have hi := (isInvertibleEdge_iff_edge α).2 (hF.isInvertibleEdge_of_map
    (hα.trans (congrArg (fun a => (ofAlgebraEdge k a).edge) e) ▸
      hI (I.map (animatedAlgebras.ofAlgebraFunctor k))))
  exact hx.of_invStruct hi.nonempty_invStruct.some

/-- **Recognising quotient stacks**: a map of the quotient prestack to a stack over the classifying
stack is universal if the universal point, with the identity frame, is initial over the trivial
torsor. -/
theorem isUniversalMapTo_of_framedPoint (hη : IsUniversalMapTo IsDerivedStack η)
    (hW : IsDerivedStack W) {φ : W ⟶ S} (hφ : leftFibrations φ.left)
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ W}
    (hfac : ζ.left ≫ φ.left = nerveMap (affineAction c).torsorFunctor ≫ η.left)
    (h : IsStronglyInitial ((framedFibreMap η ζ φ hfac).left.app (op ⦋0⦌) (ComposableArrows.mk₀
      (⟨CommAlgCat.of k R, (𝟙 (CommAlgCat.of k R), 1)⟩ : (affineAction c).framed.QuotientPoint)))) :
    IsUniversalMapTo IsDerivedStack ζ := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory S.left := quasicategory_of_leftFibrations hη.1
  obtain ⟨U, θ, b, hθ, hb, rfl⟩ := exists_fibredModel ζ hW
  let BG : Prestack k := ⟨S, hη.1⟩
  let Z : Prestack k := ⟨U, hθ.1⟩
  let f : Z ⟶ BG := ObjectProperty.homMk (b ≫ φ)
  have hq : IsAffineQuotient (BG := BG) η c (Z := Z) θ f :=
    ⟨hθ, leftFibrations.comp hb hφ, (Category.assoc _ _ _).symm.trans hfac⟩
  have hU := IsAffineQuotient.isStronglyInitial_framedFibreMap (BG := BG) hη hq
    (𝟙 (CommAlgCat.of k R))
  let s := sliceEnd (torsorVertex H η)
  have hs : leftFibrations (s ≫ S.hom) := leftFibrations.comp (leftFibrations_sliceEnd _) hη.1
  let m : pullback (b ≫ φ).left s ⟶ pullback φ.left s :=
    pullback.lift (pullback.fst _ _ ≫ b.left) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hm : IsPullback (pullback.fst _ _) m b.left (pullback.fst φ.left s) := by
    refine (IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback φ.left s).flip).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback (b ≫ φ).left s).flip
  have hfr : m.app _ ((framedFibreMap η θ f.hom hq.comp_points).left.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨CommAlgCat.of k R, (𝟙 (CommAlgCat.of k R), 1)⟩ :
        (affineAction c).framed.QuotientPoint))) =
      (framedFibreMap η (θ ≫ b) φ hfac).left.app (op ⦋0⦌) (ComposableArrows.mk₀
        (⟨CommAlgCat.of k R, (𝟙 (CommAlgCat.of k R), 1)⟩ :
          (affineAction c).framed.QuotientPoint)) := by
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
      (framedFibreMap η θ f.hom hq.comp_points).left ≫ m =
        (framedFibreMap η (θ ≫ b) φ hfac).left) (op ⦋0⦌)) _
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.left)
        (pullback.lift_fst _ _ _))).trans ?_
      exact (Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have hmq : leftFibrations (pullback.snd φ.left s ≫ s ≫ S.hom) :=
    leftFibrations.comp (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hφ) hs
  have hml : leftFibrations m := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hm hb
  have he : IsEquivalence m := leftFibrations.isEquivalence_of_isStronglyInitial
    (leftFibrations.comp hml hmq) hmq m rfl hU (by rwa [hfr])
  have hbt := rlp_monomorphisms_of_torsorFibre hη hθ.2.1 hW hb hφ hm
    (pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver hml hmq (he.isEquivalenceOver
      (leftFibrations.comp hml hmq).isCoCartesianFibration hmq.isCoCartesianFibration rfl))
  refine ⟨hW.1, hW, fun V hV hPV => (hθ.2.2 V hV hPV).comp (isLocalAlong_of_isEquivalence b ?_ hV)⟩
  have := quasicategory_of_leftFibrations hθ.1
  have := quasicategory_of_leftFibrations hW.1
  exact isEquivalence_of_trivialFibration _ fun _ =>
    hbt _ (MorphismProperty.monomorphisms.infer_property _)

end MainEquivalence
