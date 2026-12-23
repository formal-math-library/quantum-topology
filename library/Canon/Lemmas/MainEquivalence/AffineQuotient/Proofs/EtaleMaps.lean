import Canon.DerivedGeometry.Etale
import Canon.Lemmas.MainEquivalence.AffineMaps.Proofs.Coverings
import Canon.Lemmas.MainEquivalence.AffineQuotient.FibredModel
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FibreValues
import Canon.Lemmas.SatakeTheory.DerivedFoundations.EquivariantMaps

/-!
# Equivariant étale maps give étale maps of quotient stacks

Let an affine algebraic group `G` act on affine schemes `Spec R` and `Spec R'` and let
`Spec R' → Spec R` be equivariant and étale.  The quotient stack of `Spec R'` has a model that is a
left fibration over that of `Spec R`.  Over the trivial torsor this map is `Spec R' → Spec R`, and
torsors are trivial étale locally, so it is affine and étale.

## Main results

* `DerivedGeometry.exists_iso_quotientFibreMap`: the map of quotients over the trivial torsor.
* `MainEquivalence.IsAffineQuotient.exists_etale_map`: the étale map of the quotient stacks.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration SatakeTheory.DerivedFoundations
open DerivedGeometry.Prestack

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A morphism of points of a functor over an étale map of algebras is étale. -/
theorem isEtale_ofFunctor (F : CommAlgCat.{u} k ⥤ Type u) {a b : F.Elements} (g : a ⟶ b)
    (hg : g.1.hom.toRingHom.Etale) :
    animatedAlgebras.IsEtale ((ClassicalPrestack.ofFunctor F).animatedPoints.hom.app (op ⦋1⦌)
      (nerve.edgeMk g).edge) := by
  have e : (ClassicalPrestack.ofFunctor F).animatedPoints.hom.app (op ⦋1⦌)
      (nerve.edgeMk g).edge = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g.1) :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  exact isEtale_ofAlgebra g.1 hg

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {A A' : ActedFunctor (affineGroupFunctor k H)}
  {S W W' : Over (animatedAlgebras k)}

/-- The map of quotients of an equivariant map is that map over the trivial torsor. -/
theorem exists_iso_quotientFibreMap (η : classifyingPoints k H ⟶ S) (ψ : A'.Hom A)
    {ζ : (ClassicalPrestack.quotient A).animatedPoints ⟶ W}
    {ζ' : (ClassicalPrestack.quotient A').animatedPoints ⟶ W'} {φ : W ⟶ S} {θ : W' ⟶ W}
    (h : ζ.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left)
    (h' : ζ'.left ≫ (θ ≫ φ).left = nerveMap A'.torsorFunctor ≫ η.left)
    (hfac : ζ' ≫ θ = ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap ψ) ≫ ζ) :
    ∃ i : pullback (θ ≫ φ).left (sliceEnd (torsorVertex H η)) ≅
        pullback (pullback.fst φ.left (sliceEnd (torsorVertex H η))) θ.left,
      ∀ y : A'.space.Elements, (pullback.fst _ θ.left).app (op ⦋0⦌) (i.hom.app (op ⦋0⦌)
        ((quotientFibreMap η ζ' (θ ≫ φ) h').left.app (op ⦋0⦌) (ComposableArrows.mk₀ y))) =
          (quotientFibreMap η ζ φ h).left.app (op ⦋0⦌)
            (ComposableArrows.mk₀ (⟨y.1, ψ.toNatTrans.app _ y.2⟩ : A.space.Elements)) := by
  let s := sliceEnd (torsorVertex H η)
  let π := pullback.fst φ.left s
  let Q := quotientFibreMap η ζ φ h
  let Q' := quotientFibreMap η ζ' (θ ≫ φ) h'
  let i : pullback (θ ≫ φ).left s ≅ pullback π θ.left :=
    (pullbackRightPullbackFstIso φ.left s θ.left).symm ≪≫ pullbackSymmetry θ.left π
  have hi : i.hom ≫ pullback.fst π θ.left =
      (pullbackRightPullbackFstIso φ.left s θ.left).inv ≫ pullback.snd θ.left π :=
    (Category.assoc _ _ _).trans (_ ≫= pullbackSymmetry_hom_comp_fst _ _)
  have e₁ : Q'.left ≫ (i.hom ≫ pullback.fst π θ.left) ≫ π = nerveMap A'.atlasFunctor ≫
      nerveMap (ClassicalPrestack.quotientMap ψ).toFunctor ≫ ζ.left :=
    (Q'.left ≫= ((hi =≫ π).trans ((Category.assoc _ _ _).trans
      (pullbackRightPullbackFstIso_inv_snd_fst _ _ _)))).trans
        (((Category.assoc _ _ _).symm.trans (pullback.lift_fst _ _ _ =≫ θ.left)).trans
          ((Category.assoc _ _ _).trans (_ ≫= congrArg CommaMorphism.left hfac)))
  have e₂ : Q'.left ≫ (i.hom ≫ pullback.fst π θ.left) ≫ pullback.snd φ.left s =
      nerveMap A'.unitPoint ≫ torsorSlice H η :=
    (Q'.left ≫= ((hi =≫ _).trans ((Category.assoc _ _ _).trans
      (pullbackRightPullbackFstIso_inv_snd_snd _ _ _)))).trans (pullback.lift_snd _ _ _)
  refine ⟨i, fun y => pullback_app_ext ?_ ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌))
      (ComposableArrows.mk₀ y)).trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst _ _ _ : Q.left ≫ π = _) (op ⦋0⦌)) (ComposableArrows.mk₀ _)).symm)
    exact congrArg (ζ.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋0⦌))
      (ComposableArrows.mk₀ y)).trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_snd _ _ _ : Q.left ≫ pullback.snd φ.left s = _) (op ⦋0⦌))
          (ComposableArrows.mk₀ _)).symm)
    exact congrArg ((torsorSlice H η).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end DerivedGeometry

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

/-- **An equivariant étale map gives an étale map of quotient stacks.** -/
theorem IsAffineQuotient.exists_etale_map (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) {R' : Type u} [CommRing R'] [Algebra k R']
    (c' : AffineCoaction k H R') {φ : R →ₐ[k] R'} (hφ : φ.toRingHom.Etale)
    (hφ' : c'.coact.comp φ = (Algebra.TensorProduct.map (.id k H) φ).comp c.coact) :
    ∃ (Z' : Prestack k) (θ : Z' ⟶ Z)
      (ζ' : (ClassicalPrestack.quotient (affineAction c')).animatedPoints ⟶ Z'.obj),
      IsAffineQuotient η c' ζ' (θ ≫ f) ∧ SSet.leftFibrations (Hom.points θ) ∧
        IsAffineMorphismWith Z.proj {e | animatedAlgebras.IsEtale e} (Hom.points θ) := by
  obtain ⟨e, he⟩ := exists_hom_affineAction_equiv c' c
  let ψ := e.symm ⟨φ, hφ'⟩
  have hψ : (ψ.toNatTrans.app (CommAlgCat.of k R') (𝟙 (CommAlgCat.of k R')) :
      CommAlgCat.of k R ⟶ CommAlgCat.of k R') = CommAlgCat.ofHom φ :=
    CommAlgCat.hom_ext ((he ψ _ _).trans (congrArg Subtype.val (e.apply_symm_apply _)))
  -- a model of the map that is a left fibration
  obtain ⟨W, ζ', θ, hζ', hθ, hfac⟩ := exists_fibredModel
    (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap ψ) ≫ ζ)
    h.isUniversalMapTo.2.1
  let Z' : Prestack k := ⟨W, hζ'.1⟩
  let θ' : Z' ⟶ Z := ObjectProperty.homMk θ
  have h' : IsAffineQuotient η c' (Z := Z') ζ' (θ' ≫ f) :=
    ⟨hζ', MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hθ h.leftFibrations_points,
      (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m.left ≫ Hom.points f) hfac).trans
        ((Category.assoc _ _ _).trans (_ ≫= h.comp_points)))⟩
  refine ⟨Z', θ', ζ', h', hθ, ?_⟩
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations hη.1
  let s := sliceEnd (torsorVertex H η)
  have hs : leftFibrations s := leftFibrations_sliceEnd _
  let π := pullback.fst f.hom.left s
  have hπ : leftFibrations π :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) f.hom.left s hs
  refine isAffineMorphismWith_isEtale_of_covering (f := θ) hθ hζ'.2.1 h.isUniversalMapTo.2.1
    fun y => ?_
  -- the torsor of a point is trivial after a covering
  obtain ⟨x', e₁, he₁, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor
    (isEquivalence_toAnimated (k := k)) hη (f.hom.left.app _ y)
  obtain ⟨y', e₂, rfl, he₂⟩ := h.leftFibrations_points.exists_edge_lift (q := f.hom.left) y e₁
  refine ⟨y', e₂, ?_, _, π, hπ, ?_, ?_⟩
  · rw [← Over.w f.hom]
    exact (congrArg (fun m => BG.obj.hom.app _ m ∈ etaleCoverings k) he₂).mpr he₁
  · obtain ⟨z, -, hz, -⟩ := hs.exists_edge_lift (identityArrow (torsorVertex H η))
      (d.ofEq (sliceEnd_identityArrow (torsorVertex H η)).symm rfl)
    obtain ⟨t, ht, -⟩ := exists_pullback_app (r₁ := f.hom.left) (r₂ := s) y' z hz.symm
    exact ⟨t, ht⟩
  -- over the trivial torsor the map is the given one
  let a : (affineAction c).space.Elements := ⟨CommAlgCat.of k R, 𝟙 (CommAlgCat.of k R)⟩
  let a' : (affineAction c').space.Elements := ⟨CommAlgCat.of k R', 𝟙 (CommAlgCat.of k R')⟩
  let b : (affineAction c).space.Elements := ⟨CommAlgCat.of k R', ψ.toNatTrans.app _ a'.2⟩
  let g : a ⟶ b := ⟨CommAlgCat.ofHom φ, (Category.id_comp (CommAlgCat.ofHom φ)).trans hψ.symm⟩
  let Q := quotientFibreMap η ζ f.hom h.comp_points
  obtain ⟨i, hi⟩ := exists_iso_quotientFibreMap η ψ h.comp_points h'.comp_points hfac
  have hw : Q.left ≫ π ≫ Z.obj.hom =
      (ClassicalPrestack.ofFunctor (affineAction c).space).animatedPoints.hom := by
    rw [← Over.w f.hom]
    exact (Q.left ≫= pullback.condition_assoc _).trans (Over.w Q)
  refine isAffineMorphismWith_of_isEtale
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hπ h.isUniversalMapTo.1)
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π θ.left hθ)
    (h.isStronglyInitial_quotientFibreMap hη (a := a)
      (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op (CommAlgCat.of k R)))))
    ((isStronglyInitial_app_iff_of_isIso i.hom _).2 (h'.isStronglyInitial_quotientFibreMap hη
      (a := a') (Functor.Elements.isInitialOfCorepresentableBy
        (.coyoneda (op (CommAlgCat.of k R'))))))
    (((nerve.edgeMk g).map Q.left).ofEq rfl (hi a').symm) ?_
  exact (congrArg (fun m : (ClassicalPrestack.ofFunctor
    (affineAction c).space).animatedPoints.left ⟶ animatedAlgebras k =>
      animatedAlgebras.IsEtale (m.app _ (nerve.edgeMk g).edge)) hw).mpr (isEtale_ofFunctor _ g hφ)

end MainEquivalence

end
