import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.LanglandsTheory.Tori.TwistEquivalence
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.ClassifyingProduct
import Canon.Lemmas.SatakeTheory.Unique.TwistValues

/-!
# Local systems of the centre are invertible

Inversion of the centre gives a map of its classifying stack, and acting by a point and then by
its inverse, in either order, is homotopic to doing nothing: on trivial torsors this is
`(g * z) * z⁻¹ = g`, and maps out of the product of the classifying stacks are determined there.
So the twist of representations by a local system of the centre is an equivalence over the
operators, and preserves values and colimits.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.exists_inverse_centralAction`: the inverse and the two homotopies.
* `SatakeTheory.isEquivalenceOver_centralTwist`: twists by the centre are equivalences.
* `SatakeTheory.preservesValuesAndColimits_centralTwist`: twists by the centre preserve values.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement SSet

noncomputable section

namespace SatakeTheory

variable {k H Hz : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing Hz]
  [HopfAlgebra k Hz] {i : H →ₐc[k] Hz}

/-- The points of the centre commute with one another. -/
theorem centrePoints_commute (hi : IsCentreInclusion i) (R : CommAlgCat.{u} k)
    (z w : HopfAlgebra.Points k Hz R) : z * w = w * z := by
  have hinj : Function.Injective (restrictPoints k i R) := fun a b hab => by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y => ?_))
    obtain ⟨x, rfl⟩ := hi.1 y
    exact congrArg (fun f : HopfAlgebra.Points k H R => f.1.ofConv x) hab
  refine hinj ?_
  rw [map_mul, map_mul]
  exact hi.commute R z _

/-- Inversion of the centre, a map of groups. -/
def centreInverse (hi : IsCentreInclusion i) :
    affineGroupFunctor k Hz ⟶ affineGroupFunctor k Hz where
  app R := GrpCat.ofHom
    { toFun := fun (z : HopfAlgebra.Points k Hz R) => z⁻¹
      map_one' := inv_one
      map_mul' := fun z w => by rw [mul_inv_rev, centrePoints_commute hi] }
  naturality R S f := GrpCat.hom_ext (MonoidHom.ext fun z =>
    (map_inv (HopfAlgebra.pointsMap k Hz f.hom) z).symm)

/-- A pair of maps of groups into `G × Z`. -/
def pairHom {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G ⟶ affineGroupFunctor k H)
    (ψ : G ⟶ affineGroupFunctor k Hz) :
    G ⟶ groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) :=
  LanglandsSpectral.groupProdLift φ ψ

/-- The first component of a pair of maps of groups. -/
theorem pairHom_fst {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G ⟶ affineGroupFunctor k H)
    (ψ : G ⟶ affineGroupFunctor k Hz) : pairHom φ ψ ≫ productFst = φ :=
  rfl

/-- The second component of a pair of maps of groups. -/
theorem pairHom_snd {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G ⟶ affineGroupFunctor k H)
    (ψ : G ⟶ affineGroupFunctor k Hz) : pairHom φ ψ ≫ productSnd = ψ :=
  rfl

/-- Multiplying by a point of the centre and then by its inverse does nothing. -/
theorem pairHom_centreMultiplication_inverse (hi : IsCentreInclusion i) :
    pairHom (centreMultiplication hi) (productSnd ≫ centreInverse hi) ≫ centreMultiplication hi =
      productFst :=
  NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext
    fun (p : HopfAlgebra.Points k H R × HopfAlgebra.Points k Hz R) =>
      show p.1 * restrictPoints k i R p.2 * restrictPoints k i R p.2⁻¹ = p.1 by
        rw [map_inv, mul_inv_cancel_right]))

/-- Multiplying by the inverse of a point of the centre and then by the point does nothing. -/
theorem pairHom_inverse_centreMultiplication (hi : IsCentreInclusion i) :
    pairHom (pairHom productFst (productSnd ≫ centreInverse hi) ≫ centreMultiplication hi)
        productSnd ≫ centreMultiplication hi = productFst :=
  NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext
    fun (p : HopfAlgebra.Points k H R × HopfAlgebra.Points k Hz R) =>
      show p.1 * restrictPoints k i R p.2⁻¹ * restrictPoints k i R p.2 = p.1 by
        rw [map_inv, inv_mul_cancel_right]))

variable [CharZero k] {BG BZ : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηZ : classifyingPoints k Hz ⟶ BZ.obj}

/-- The map of classifying prestacks of a map of groups, on points over the algebras. -/
@[reducible] def groupPoints {G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : G ⟶ G') :
    (classifying G).animatedPoints ⟶ (classifying G').animatedPoints :=
  animatedPointsMap (classifyingMap α)

omit [CharZero k] in
/-- Maps of groups compose on points. -/
theorem groupPoints_comp {G G' G'' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : G ⟶ G') (β : G' ⟶ G'') :
    (groupPoints (α ≫ β)).left = (groupPoints α).left ≫ (groupPoints β).left :=
  rfl

omit [CharZero k] in
/-- The first component of the pairs of trivial torsors. -/
theorem classifyingPair_fst (η : classifyingPoints k H ⟶ BG.obj)
    (ηZ : classifyingPoints k Hz ⟶ BZ.obj) :
    classifyingPair η ηZ ≫ pullback.fst BG.proj BZ.proj =
      (groupPoints productFst).left ≫ η.left :=
  pullback.lift_fst _ _ _

omit [CharZero k] in
/-- The second component of the pairs of trivial torsors. -/
theorem classifyingPair_snd (η : classifyingPoints k H ⟶ BG.obj)
    (ηZ : classifyingPoints k Hz ⟶ BZ.obj) :
    classifyingPair η ηZ ≫ pullback.snd BG.proj BZ.proj =
      (groupPoints productSnd).left ≫ ηZ.left :=
  pullback.lift_snd _ _ _

/-- The points of the classifying stacks over the same algebra, over the algebras. -/
@[reducible] def pairsProj (BG BZ : Prestack k) : pullback BG.proj BZ.proj ⟶ animatedAlgebras k :=
  pullback.snd BG.proj BZ.proj ≫ BZ.proj

omit [CharZero k] in
/-- A map of pairs given on trivial torsors by a pair of maps of groups, followed by an action
that is multiplication there, is given there by the product. -/
theorem areNaturallyEquivalentOver_pair_action (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ)
    {mult : groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) ⟶ affineGroupFunctor k H}
    {act : pullback BG.proj BZ.proj ⟶ BG.points}
    (hact : AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ act)
      ((groupPoints mult).left ≫ η.left))
    (hq : act ≫ BG.proj = pairsProj BG BZ)
    (F : pullback BG.proj BZ.proj ⟶ pullback BG.proj BZ.proj)
    (a : groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) ⟶ affineGroupFunctor k H)
    (b : groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) ⟶ affineGroupFunctor k Hz)
    (ha : AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ F ≫ pullback.fst _ _)
      ((groupPoints a).left ≫ η.left))
    (hb : AreNaturallyEquivalentOver BZ.proj (classifyingPair η ηZ ≫ F ≫ pullback.snd _ _)
      ((groupPoints b).left ≫ ηZ.left)) :
    AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ F ≫ act)
      ((groupPoints (pairHom a b ≫ mult)).left ≫ η.left) := by
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.points := quasicategory_of_innerFibration BG.proj
  have hab : AreNaturallyEquivalentOver (pairsProj BG BZ) (classifyingPair η ηZ ≫ F)
      ((groupPoints (pairHom a b)).left ≫ classifyingPair η ηZ) := by
    refine areNaturallyEquivalentOver_pairs hη.1 hηZ.1 ?_ ?_
    · rw [Category.assoc, Category.assoc, classifyingPair_fst, ← Category.assoc _ _ η.left,
        ← groupPoints_comp, pairHom_fst]
      exact ha
    · rw [Category.assoc, Category.assoc, classifyingPair_snd, ← Category.assoc _ _ ηZ.left,
        ← groupPoints_comp, pairHom_snd]
      exact hb
  refine LanglandsSpectral.areNaturallyEquivalentOver_trans
    (G := (groupPoints (pairHom a b)).left ≫ classifyingPair η ηZ ≫ act) ?_ ?_
  · rw [← Category.assoc, ← Category.assoc ((groupPoints (pairHom a b)).left)]
    exact CatTransfer.areNaturallyEquivalentOver_comp_right act hq hab
  · rw [groupPoints_comp, Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left (groupPoints (pairHom a b)).left hact

/-- **The centre acts invertibly.** -/
theorem exists_inverse_centralAction {hi : IsCentreInclusion i}
    (hη : IsClassifyingStack k H η) (hηZ : IsClassifyingStack k Hz ηZ)
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) :
    ∃ ν : BZ ⟶ BZ,
      AreNaturallyEquivalentOver BG.proj (pullback.fst BG.proj BZ.proj)
        (pullback.lift m.left (pullback.snd _ _ ≫ Prestack.Hom.points ν)
          (by rw [Category.assoc, Prestack.Hom.points_proj]
              exact (Over.w m).trans pullback.condition) ≫ m.left) ∧
      AreNaturallyEquivalentOver BG.proj (pullback.fst BG.proj BZ.proj)
        (pullback.lift (pullback.lift (pullback.fst BG.proj BZ.proj)
            (pullback.snd _ _ ≫ Prestack.Hom.points ν)
            (by rw [Category.assoc, Prestack.Hom.points_proj]; exact pullback.condition) ≫ m.left)
          (pullback.snd BG.proj BZ.proj) (by
            refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m)).trans ?_)
            exact (pullback.lift_fst_assoc _ _ _ _).trans pullback.condition) ≫ m.left) := by
  have := animatedAlgebras.quasicategory k
  have hG := hη.1.innerFibration
  have hZ := hηZ.1.innerFibration
  let G := affineGroupFunctor k H
  let Z := affineGroupFunctor k Hz
  let P := groupProd G Z
  let inv := centreInverse hi
  let mult : P ⟶ G := centreMultiplication hi
  obtain ⟨ν₀, hν⟩ := (hηZ.2.2 BZ.obj hηZ.1 hηZ.2.1).exists_comp_areNaturallyEquivalentOver hηZ.1
    (groupPoints inv ≫ ηZ)
  refine ⟨ObjectProperty.homMk ν₀, ?_⟩
  have hpairs : leftFibrations (pairsProj BG BZ) :=
    SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _ hη.1) hηZ.1
  have := hpairs.innerFibration
  have : Quasicategory BG.points := quasicategory_of_innerFibration BG.proj
  have : Quasicategory BZ.points := quasicategory_of_innerFibration BZ.proj
  have : Quasicategory (pullback BG.proj BZ.proj : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (pairsProj BG BZ)
  let κ : (classifying P).animatedPoints ⟶ Over.mk (pairsProj BG BZ) :=
    Over.homMk (classifyingPair η ηZ) ((pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w ηZ)).trans (Over.w _))))
  have hκ₁ : classifyingPair η ηZ ≫ pullback.fst BG.proj BZ.proj =
      (groupPoints productFst).left ≫ η.left := pullback.lift_fst _ _ _
  have hκ₂ : classifyingPair η ηZ ≫ pullback.snd BG.proj BZ.proj =
      (groupPoints productSnd).left ≫ ηZ.left := pullback.lift_snd _ _ _
  have hκ : IsLocalAlong κ BG.obj :=
    (classifying G).isLocalAlong_pairs_of_isUniversalMapTo (isEquivalence_toAnimated k)
      (fun _ => inferInstance) (LanglandsSpectral.isPullback_classifyingProd G Z) hη hηZ hη.1
      (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k)
        hY hη.2.1)
      κ hκ₁ hκ₂
  -- on trivial torsors the action is multiplication
  have hm' : AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ m.left)
      ((groupPoints mult).left ≫ η.left) := hm.2.2
  have hν' : AreNaturallyEquivalentOver BZ.proj (ηZ.left ≫ ν₀.left)
      ((groupPoints inv).left ≫ ηZ.left) := hν
  have hq₁ : pullback.fst BG.proj BZ.proj ≫ BG.proj = pairsProj BG BZ := pullback.condition
  have hmq : m.left ≫ BG.proj = pairsProj BG BZ := (Over.w m).trans hq₁
  have hpair := areNaturallyEquivalentOver_pair_action hη hηZ hm' hmq
  have hsnd : AreNaturallyEquivalentOver BZ.proj
      (classifyingPair η ηZ ≫ pullback.snd BG.proj BZ.proj ≫ ν₀.left)
      ((groupPoints (productSnd ≫ inv)).left ≫ ηZ.left) := by
    rw [reassoc_of% hκ₂]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left (groupPoints productSnd).left hν'
  have hfst : AreNaturallyEquivalentOver BG.proj
      (classifyingPair η ηZ ≫ pullback.fst BG.proj BZ.proj)
      ((groupPoints productFst).left ≫ η.left) := by
    rw [hκ₁]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  -- maps out of the pairs are determined on trivial torsors
  have hconcl : ∀ (A : pullback BG.proj BZ.proj ⟶ BG.points),
      A ≫ BG.proj = pairsProj BG BZ →
      AreNaturallyEquivalentOver BG.proj (classifyingPair η ηZ ≫ A)
        ((groupPoints productFst).left ≫ η.left) →
      AreNaturallyEquivalentOver BG.proj (pullback.fst BG.proj BZ.proj) A := fun A hA hA' =>
    hκ.areNaturallyEquivalentOver hη.1 (f := Over.homMk (pullback.fst _ _) hq₁)
      (f' := Over.homMk A hA)
      (LanglandsSpectral.areNaturallyEquivalentOver_trans hfst
        (LanglandsSpectral.areNaturallyEquivalentOver_symm hA'))
  refine ⟨hconcl _ ?_ ?_, hconcl _ ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hmq).trans ?_)
    exact (pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj _)))
  · rw [← pairHom_centreMultiplication_inverse hi]
    refine hpair _ _ _ ?_ ?_
    · rw [pullback.lift_fst]
      exact hm'
    · rw [pullback.lift_snd]
      exact hsnd
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hmq).trans (pullback.lift_snd_assoc _ _ _ _))
  · rw [← pairHom_inverse_centreMultiplication hi]
    refine hpair _ _ _ ?_ ?_
    · rw [pullback.lift_fst]
      refine hpair _ _ _ ?_ ?_
      · rw [pullback.lift_fst]
        exact hfst
      · rw [pullback.lift_snd]
        exact hsnd
    · rw [pullback.lift_snd, hκ₂]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _

variable {X : Over (Spec (CommRingCat.of k))}

/-- **The twist by a local system of the centre is an equivalence** over the operators. -/
theorem isEquivalenceOver_centralTwist {hi : IsCentreInclusion i}
    (hη : IsClassifyingStack k H η) (hηZ : IsClassifyingStack k Hz ηZ)
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) (τ : schemeDeRham X ⟶ BZ) :
    IsEquivalenceOver (representationFamily.proj X BG) (representationFamily.proj X BG)
      (representationFamily.twist X m τ) := by
  obtain ⟨ν, h₁, h₂⟩ := exists_inverse_centralAction hη hηZ hm
  let T : pullback BG.proj (schemeDeRham X).proj ⟶ pullback BG.proj BZ.proj :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Prestack.Hom.points τ)
      (by rw [Category.assoc, Prestack.Hom.points_proj, pullback.condition])
  refine LanglandsTheory.isEquivalenceOver_twist m τ (τ ≫ ν) fun p hp => ?_
  obtain rfl | rfl : p = (τ, τ ≫ ν) ∨ p = (τ ≫ ν, τ) := by simpa using hp
  · obtain ⟨K, hK₀, hK₁, hK, -⟩ :=
      (CatTransfer.areNaturallyEquivalentOver_comp_left T h₁).exists_invertibleTransformation
    refine ⟨K, hK.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
      ((Category.assoc _ _ _).trans (pullback.lift_fst_assoc _ _ _ _))),
      hK₀.trans (pullback.lift_fst _ _ _), hK₁.trans ?_⟩
    unfold LanglandsTheory.actPoint LanglandsTheory.actAt
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm
      rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd_assoc _ _ _ _))).symm
      exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)
  · obtain ⟨K, hK₀, hK₁, hK, -⟩ :=
      (CatTransfer.areNaturallyEquivalentOver_comp_left T h₂).exists_invertibleTransformation
    refine ⟨K, hK.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
      ((Category.assoc _ _ _).trans (pullback.lift_fst_assoc _ _ _ _))),
      hK₀.trans (pullback.lift_fst _ _ _), hK₁.trans ?_⟩
    unfold LanglandsTheory.actPoint LanglandsTheory.actAt
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
        exact (pullback.lift_snd_assoc _ _ _ _).trans
          ((Category.assoc _ _ _).trans (pullback.lift_snd _ _ _).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd_assoc _ _ _ _))).symm
      exact pullback.lift_snd _ _ _

/-- **The twist by a local system of the centre preserves values and colimits.** -/
theorem preservesValuesAndColimits_centralTwist {hi : IsCentreInclusion i}
    (hη : IsClassifyingStack k H η) (hηZ : IsClassifyingStack k Hz ηZ)
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) (τ : schemeDeRham X ⟶ BZ) :
    PreservesValuesAndColimits (representationFamily.proj X BG) (representationFamily.proj X BG)
      (representationFamily.twist X m τ) :=
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  preservesValuesAndColimits_of_isEquivalenceOver (isEquivalenceOver_centralTwist hη hηZ hm τ)

end SatakeTheory

end
