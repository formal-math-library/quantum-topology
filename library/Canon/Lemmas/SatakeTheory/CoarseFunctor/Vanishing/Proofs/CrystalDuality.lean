import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PointCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps

/-!
# Duality for integrals of half-twisted crystals

Let `N` and `N'` be the crystals on the tuples of points of a proper curve that are induced from a
sheaf `P` with a dual `P'` and from the product of `P'` with an inverse dualising sheaf.  The maps
from tensor products of pullbacks with `N` to a half-twisted crystal `E` are represented by the
integral of the tensor product of `E` with `N'`.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_inducedSheaf`: induced sheaves.
* `SatakeTheory.CoarseFunctor.exists_crystalDuality`: duality.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor.Vanishing

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {B : ClassicalPrestack k} {L : StackLine B}

/-- Sheaves have universal arrows to pullbacks that have left adjoints. -/
theorem exists_universalSheaf {Y T : Prestack k} {q : Y ⟶ T} (hq : IsUniversallyLeftAdjointable q)
    (P : ColoursQCoh hm Y) : ∃ (N : (QCoh T : SSet.{u + 1}) _⦋0⦌)
      (θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm T).obj (hoObj N))),
        (pullbackColourMap hm q).IsUniversalArrowTo θ := by
  have : (pullbackColourMap hm q).IsRightAdjoint := isRightAdjoint_colourPullback hm hq
  have : (hoToColours hm T).IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm T)
  let adj := Adjunction.ofIsRightAdjoint (pullbackColourMap hm q)
  let i := (hoToColours hm T).objObjPreimageIso ((pullbackColourMap hm q).leftAdjoint.obj P)
  exact ⟨((hoToColours hm T).objPreimage _).as.as, adj.unit.app P ≫ (pullbackColourMap hm q).map
    i.inv, (Functor.IsUniversalArrowTo.postcomp_iff i.inv _).2 (adj.isUniversalArrowTo_unit P)⟩

/-- Sheaves on a perfect cover induce sheaves on its target. -/
theorem exists_inducedSheaf {Y T : Prestack k} {q : Y ⟶ T} (hq : IsPerfectCover q)
    (P : ColoursQCoh hm Y) : ∃ (N : (QCoh T : SSet.{u + 1}) _⦋0⦌)
      (θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm T).obj (hoObj N))),
        (pullbackColourMap hm q).IsUniversalArrowTo θ :=
  exists_universalSheaf hq.isUniversallyLeftAdjointable P

/-- Tensor products with a crystal on the tuples, in the monoidal homotopy category. -/
theorem nonempty_tensorCrystal_iso {T} (hT : (qcohMonoidal hm
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    {N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌}
    {e : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T) :
    Nonempty ((hoFunctor.map e).toFunctor ⋙ (hoFunctor.map (halfTwistedProd L _).ι).toFunctor ⋙
        hoToColours hm _ ≅ ((hoFunctor.map (halfTwistedProd L _).ι).toFunctor ⋙ hoToColours hm _) ⋙
          tensorRight ((pullbackColourMap hm (Tori.tuplePart (squareRootGerbe L) ι)).obj
            ((hoToColours hm _).obj (hoObj N)))) := by
  obtain ⟨i⟩ := nonempty_tensorRight_iso (C := qcohMonoidal hm _) hT
    ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)
  have h : (hoFunctor.map e).toFunctor ⋙ (hoFunctor.map (halfTwistedProd L _).ι).toFunctor =
      (hoFunctor.map (halfTwistedProd L _).ι).toFunctor ⋙ (hoFunctor.map (lift (𝟙 _) (SSet.const
        ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T)).toFunctor := by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← hoFunctor.map_comp,
      ← hoFunctor.map_comp, he, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso h) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (i.symm ≪≫ Functor.isoWhiskerLeft _
      ((tensoringRight _).mapIso ((Tori.hoToColoursSquare hm _).app (hoObj N)))) ≪≫
        (Functor.associator _ _ _).symm⟩

variable [IsProper X.hom] [Finite ι]

/-- **Duality for half-twisted crystals**: the maps to `E` from tensor products of pullbacks with
`N` are represented by the integral of the tensor product of `E` with `N'`. -/
theorem exists_crystalDuality {Y : Prestack k} {q : Y ⟶ tuplesDeRham X ι} (hq : IsPerfectCover q)
    {Q : ColoursQCoh hm Y} (hQ : IsInverseDualising Q) {P P' : ColoursQCoh hm Y}
    [ExactPairing P' P] {N N' : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌}
    {η : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N))}
    (hη : (pullbackColourMap hm q).IsUniversalArrowTo η)
    {η' : P' ⊗ Q ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N'))}
    (hη' : (pullbackColourMap hm q).IsUniversalArrowTo η') {T} (hT : (qcohMonoidal hm
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    {e e' : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T)
    (he' : e' ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N')) ≫ T)
    (E : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (K : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
      (ζ : (hoObj (e'.app _ E) : HoHalfTwistedProd L (pointsStack X ι)) ⟶
        (hoHalfTwistedFst L _).obj (hoObj K)), (hoHalfTwistedFst L _).IsUniversalArrowTo ζ ∧
      Nonempty (((hoHalfTwistedFst L _ ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) e).op ⋙ yoneda.obj (hoObj E)).RepresentableBy
          (hoObj K)) := by
  have hZ := Tori.isIso_lift_bundlePart X (squareRootGerbe L) ι
  let W := (squareRootGerbe L).deRham
  let Z := ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  let w := Tori.bundlePart X (squareRootGerbe L) ι
  have hU (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  have := quasicategory_qcoh W
  have := quasicategory_qcoh Z
  -- half-twisted crystals among all crystals
  let J : HoHalfTwisted L ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1}) :=
    (hoFunctor.map (halfTwisted L).ι).toFunctor
  let J' : HoHalfTwistedProd L (pointsStack X ι) ⥤ hoFunctor.obj (QCoh Z : SSet.{u + 1}) :=
    (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor
  obtain ⟨_, _⟩ : J.Full ∧ J.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : J'.Full ∧ J'.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  let s : hoHalfTwistedFst L _ ⋙ J' ≅ J ⋙ hoPullback w := eqToIso (congrArg Cat.Hom.toFunctor
    ((hoFunctor.map_comp _ _).symm.trans ((congrArg hoFunctor.map (halfTwistedFst_ι L _)).trans
      (hoFunctor.map_comp _ _))))
  obtain ⟨A, θ, hθ⟩ := exists_couniversal_of_isPerfectCover (P' := P') hq hη hZ
    ((hoToColours hm _).obj (hoObj E.1))
  obtain ⟨ζ, hζ⟩ := hQ.exists_isUniversalArrowTo hq hη hη' hZ hθ
  obtain ⟨i⟩ := nonempty_tensorCrystal_iso hT he
  obtain ⟨i'⟩ := nonempty_tensorCrystal_iso hT he'
  -- the integral is half-twisted
  obtain ⟨_, _, ⟨l, ⟨adj⟩⟩, h⟩ := leftAdjointRestricts_bundlePart X ι L
  let M := e'.app _ E
  let K : (halfTwisted L : SSet.{u + 1}) _⦋0⦌ := ⟨l.hom.app _ M.1, h l adj _ ⟨M, rfl⟩⟩
  have hu : (hoPullback w).IsUniversalArrowTo (M := hoObj M.1) (N := hoObj K.1)
    (adj.homotopyCategoryAdjunction.unit.app (hoObj M.1)) :=
      adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit (hoObj M.1)
  obtain ⟨a⟩ := nonempty_iso_of_isUniversalArrowTo (i'.app (hoObj E)).symm hζ
    (Tori.isUniversalArrowTo_hoToColours hm hu)
  have hJ : J.FullyFaithful := .ofFullyFaithful J
  have hJ' : J'.FullyFaithful := .ofFullyFaithful J'
  refine ⟨K, J'.preimage (adj.homotopyCategoryAdjunction.unit.app (hoObj M.1) ≫
    s.inv.app (hoObj K)), isUniversalArrowTo_of_fullyFaithful hJ hJ' s ?_, ⟨?_⟩⟩
  · exact (congrArg (hoPullback w).IsUniversalArrowTo ((congrArg (· ≫ s.hom.app (hoObj K))
      (J'.map_preimage _)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (s.inv_hom_id_app (hoObj K))).trans (Category.comp_id _))))).mpr hu
  · let R := pullbackColourMap hm w ⋙ tensorRight ((pullbackColourMap hm (Tori.tuplePart
      (squareRootGerbe L) ι)).obj ((hoToColours hm _).obj (hoObj N)))
    let t : (hoHalfTwistedFst L _ ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) e) ⋙ J' ⋙ hoToColours hm Z ≅
          (J ⋙ hoToColours hm W) ⋙ R :=
      Functor.isoWhiskerLeft (hoHalfTwistedFst L _) i ≪≫ Functor.isoWhiskerRight
        (Functor.isoWhiskerRight s (hoToColours hm Z) ≪≫
          Functor.isoWhiskerLeft J (Tori.hoToColoursSquare hm w)) (tensorRight _)
    exact representableByOfFullyFaithful (hJ.comp (.ofFullyFaithful _))
      (hJ'.comp (.ofFullyFaithful _)) t
        ((representableByOfBijective (Φ := R) hθ).ofIsoObj a.symm)

end SatakeTheory.CoarseFunctor

end
