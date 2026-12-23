import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.PerfectEquivalences
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.SkyscraperNonSplit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PoincareWeights

/-!
# Non-splitting for the kernel of one component

The kernel functor of a line bundle `K` on `(U × O) × E` does not split the units over the
skyscrapers of `U`, when a map `t : A ⟶ E` from a prestack with connected unit is given along which
`K`, at each point of `U`, is not pulled back from `A`.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.exists_iso_pointProduct`
* `LanglandsSpectral.RankOne.DerivedPoint.exists_not_isSplitMono_kernel`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves
  preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The product with `O` over the point is the product. -/
theorem exists_iso_pointProduct (U O : Prestack k) :
    ∃ ψ : Prestack.prod U O ⟶ pointProduct U O, IsIso ψ ∧
      ψ ≫ strictPullback.fst (toPoint U) (toPoint O) O.2 = Prestack.prod.fst U O ∧
      ψ ≫ strictPullback.snd (toPoint U) (toPoint O) O.2 = Prestack.prod.snd U O := by
  let a : Prestack.prod U O ⟶ pointProduct U O := ObjectProperty.homMk (Over.homMk
    (Limits.pullback.lift (Limits.pullback.fst U.proj O.proj) (Limits.pullback.snd U.proj O.proj)
      pullback.condition)
    (by
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ U.proj = _
      exact (pullback.lift_fst_assoc _ _ _ _).trans pullback.condition))
  let b : pointProduct U O ⟶ Prestack.prod U O := Prestack.prod.lift
    (strictPullback.fst (toPoint U) (toPoint O) O.2)
    (strictPullback.snd (toPoint U) (toPoint O) O.2)
  have h₁ : a ≫ strictPullback.fst (toPoint U) (toPoint O) O.2 = Prestack.prod.fst U O :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  have h₂ : a ≫ strictPullback.snd (toPoint U) (toPoint O) O.2 = Prestack.prod.snd U O :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
  refine ⟨a, ⟨b, Prestack.prod.hom_ext ?_ ?_, ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (Limits.pullback.hom_ext ?_ ?_))⟩, h₁, h₂⟩
  · rw [Category.assoc, Category.id_comp, Prestack.prod.lift_fst, h₁]
  · rw [Category.assoc, Category.id_comp, Prestack.prod.lift_snd, h₂]
  · change Hom.points ((b ≫ a) ≫ strictPullback.fst (toPoint U) (toPoint O) O.2) =
      Hom.points (𝟙 _ ≫ strictPullback.fst (toPoint U) (toPoint O) O.2)
    rw [Category.assoc, h₁, Prestack.prod.lift_fst, Category.id_comp]
  · change Hom.points ((b ≫ a) ≫ strictPullback.snd (toPoint U) (toPoint O) O.2) =
      Hom.points (𝟙 _ ≫ strictPullback.snd (toPoint U) (toPoint O) O.2)
    rw [Category.assoc, h₂, Prestack.prod.lift_snd, Category.id_comp]

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- An object whose pullback is the pullback of a sheaf gives an equality of classes. -/
theorem exists_pullbackClass_eq_of_iso {W Y V : Prestack k} (p : W ⟶ Y) (g : W ⟶ V)
    (K : (QCoh V : SSet.{u + 1}) _⦋0⦌) {M : ColoursQCoh hm Y}
    (i : (pullbackColourMap hm p).obj M ≅
      (pullbackColourMap hm g).obj ((hoToColours hm V).obj (hoObj K))) :
    ∃ c, pullbackClass g (sheafClass K) = pullbackClass p c := by
  let LY : hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ ColoursQCoh hm Y := hoToColours hm Y
  let LV : hoFunctor.obj (QCoh V : SSet.{u + 1}) ⥤ ColoursQCoh hm V := hoToColours hm V
  let LW : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ ColoursQCoh hm W := hoToColours hm W
  have : LY.IsEquivalence := isEquivalence_underlyingToColours _
  have : LW.IsEquivalence := isEquivalence_underlyingToColours _
  let y := LY.objPreimage M
  let α : LY ⋙ pullbackColourMap hm p ≅ hoPullback p ⋙ LW :=
    underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm W)
      (isSymMonFunctor_pullback hm p)
  let β : LV ⋙ pullbackColourMap hm g ≅ hoPullback g ⋙ LW :=
    underlyingToColoursIso (C := qcohMonoidal hm V) (D := qcohMonoidal hm W)
      (isSymMonFunctor_pullback hm g)
  obtain ⟨y₀, hy₀⟩ := Truncated.HomotopyCategory.mk_surjective y
  let a := LW.preimageIso ((α.app y).symm ≪≫
    (pullbackColourMap hm p).mapIso (LY.objObjPreimageIso M) ≪≫ i ≪≫ β.app (hoObj K))
  refine ⟨sheafClass y₀, ?_⟩
  refine (pullbackClass_sheafClass g K).trans (Eq.trans ?_ (pullbackClass_sheafClass p y₀).symm)
  exact sheafClass_eq_iff.2 ⟨eqToIso (hoFunctor_map_obj_hoObj (underlyingPullback g) K).symm ≪≫
    a.symm ≪≫ (hoPullback p).mapIso (eqToIso hy₀.symm) ≪≫
      eqToIso (hoFunctor_map_obj_hoObj (underlyingPullback p) y₀)⟩

variable {O : Prestack k} (D : DerivedPoint hm O)

include D in
/-- **A kernel of one component does not split the units over skyscrapers**, if along a test map
it is at no point of `U` pulled back from the test prestack. -/
theorem DerivedPoint.exists_not_isSplitMono_kernel {U A E : Prestack k}
    (hU : IsPerfectArtinStack U) (hO : IsPerfectArtinStack O)
    (hUO : IsPerfectArtinStack (pointProduct U O))
    {hE₀ : Quasicategory (QCoh E : SSet.{u + 1})}
    (hE : InfinityCat.IsPresentable.{u} (QCoh E : SSet.{u + 1}))
    {S : underlyingQCat (qcohMonoidal hm (Prestack.prod (pointProduct U O) E)) ⟶
      underlyingQCat (qcohMonoidal hm E)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hm E)
      (D := qcohMonoidal hm (Prestack.prod (pointProduct U O) E))
      (isSymMonFunctor_pullback hm (Prestack.prod.snd (pointProduct U O) E))) S)
    (hS : SSet.PreservesSmallColimits.{u} S.hom)
    {T : (QCoh (Prestack.prod (pointProduct U O) E) : SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod (pointProduct U O) E) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (pointProduct U O) E) : SSet.{u + 1})}
    (hT : (qcohMonoidal hm (Prestack.prod (pointProduct U O) E)).IsTensorProduct T)
    {K : (QCoh (Prestack.prod (pointProduct U O) E) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle _ K)
    (t : A ⟶ E) (hneg : ∀ f : (𝟙_ (ColoursQCoh hm A))⟦(1 : ℤ)⟧ ⟶ 𝟙_ _, f = 0)
    (hend : ∀ f : 𝟙_ (ColoursQCoh hm A) ⟶ 𝟙_ _, f ≠ 0 → IsIso f)
    (h₀ : ¬IsZero (𝟙_ (ColoursQCoh hm A)))
    (htwist : ∀ (σ : Prestack.point k ⟶ U) (j : O ⟶ pointProduct U O),
      j ≫ strictPullback.fst (toPoint U) (toPoint O) O.2 = toPoint O ≫ σ →
      j ≫ strictPullback.snd (toPoint U) (toPoint O) O.2 = 𝟙 O → ∀ c,
        pullbackClass (Prestack.prod.map j t) (sheafClass K) ≠ pullbackClass (Prestack.prod.snd O A)
          c)
    {G : underlyingQCat (qcohMonoidal hm (pointProduct U O)) ⟶
      underlyingQCat (qcohMonoidal hm U)}
    {R : underlyingQCat (qcohMonoidal hm U) ⟶ underlyingQCat (qcohMonoidal hm (pointProduct U O))}
    (adjG : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hm U)
      (D := qcohMonoidal hm (pointProduct U O))
      (isSymMonFunctor_pullback hm (strictPullback.fst (toPoint U) (toPoint O) O.2))) G)
    (adj₁ : Bicategory.Adjunction G R) (σ : Prestack.point k ⟶ U)
    (s : (QCoh U : SSet.{u + 1}) _⦋0⦌) (hs : IsSkyscraper σ s) (m : ℤ)
    (z : (QCoh U : SSet.{u + 1}) _⦋0⦌) (hz : IsShift (QCoh U : SSet.{u + 1}) m s z) :
    ∃ d : (QCoh (pointProduct U O) : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj (G.hom.app _ d) ≅ hoObj z) ∧
      ¬IsSplitMono ((hoFunctor.map (underlyingPullback (Prestack.prod.fst (pointProduct U O) E) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)).toFunctor.map
          ((TwoCells.toHo.map adj₁.unit).app (Truncated.HomotopyCategory.mk d))) := by
  have hP := isPerfectArtinStack_prod_of_perfect hU hO
  obtain ⟨_, hUp⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hU
  obtain ⟨_, hOp⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hO
  obtain ⟨_, hPp⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hP
  obtain ⟨_, hWp⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hUO
  obtain ⟨ψ, hψi, hψ₁, hψ₂⟩ := exists_iso_pointProduct U O
  have : InfinityCat.IsEquivalence (underlyingPullback ψ) := by
    have : IsIso (underlyingPullback ψ) := ⟨underlyingPullback (inv ψ),
      by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
    exact isEquivalence_of_isIso _
  let K' := (underlyingPullback (Prestack.prod.map ψ t)).app _ K
  obtain ⟨S', adjS', -⟩ := exists_cocontinuous_pushforward_prodSnd hm hP A
  obtain ⟨T', hT'⟩ := exists_tensorProduct (qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A))
  have hlK := RK1.areNaturallyEquivalent_kernel_restrict hm hP hUO t ψ this adjS adjS' hT hT' hK
    K' (pullbackClass_sheafClass _ _).symm
  obtain ⟨N, ⟨eN⟩, -⟩ := (isUnit_toSkeleton_iff _).1
    (IsLineBundle.isUnit_toSkeleton (isSymmetricMonoidal_qcohProj hm _)
      (hK.pullback (Prestack.prod.map ψ t)))
  obtain ⟨r, ⟨adjl⟩⟩ := exists_kernel_rightAdjoint hm hUO hE hS hT K
  let l : underlyingQCat (qcohMonoidal hm (pointProduct U O)) ⟶
      underlyingQCat (qcohMonoidal hm E) :=
    ObjectProperty.homMk (underlyingPullback (Prestack.prod.fst (pointProduct U O) E) ≫
      (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)
  obtain ⟨adj₀⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjG⟩
  refine D.exists_not_isSplitMono_unit hU.1.2.1 hUp hO hOp hP.1.2.1 hPp hWp ψ hψ₁ adjS' hT' K'
    eN hneg hend h₀ t (l := l) (InfinityCat.preservesSmallColimits_of_adjunction adjl) hlK
    (fun σ M => ⟨fun i => ?_⟩) adj₀ R adj₁ σ s hs m z hz
  let j₀ : O ⟶ Prestack.prod U O := Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O)
  obtain ⟨c, hc⟩ := exists_pullbackClass_eq_of_iso _ _ K' i
  refine htwist σ (j₀ ≫ ψ) (by rw [Category.assoc, hψ₁, Prestack.prod.lift_fst])
    (by rw [Category.assoc, hψ₂, Prestack.prod.lift_snd]) c (Eq.trans ?_ hc)
  rw [show sheafClass K' = pullbackClass (Prestack.prod.map ψ t) (sheafClass K) from
    (pullbackClass_sheafClass _ _).symm, pullbackClass_pullbackClass]
  refine congrArg (fun f => pullbackClass f (sheafClass K)) ?_
  apply Prestack.prod.hom_ext
  · simp only [Prestack.prod.map, Category.assoc, Prestack.prod.lift_fst, prodLift_fst_comp, j₀]
  · simp only [Prestack.prod.map, Category.assoc, Prestack.prod.lift_snd, prodLift_snd_comp]

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
