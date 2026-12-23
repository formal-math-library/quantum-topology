import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.PointImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints

/-!
# Half-twisted crystals at a point of the curve

Let `x` be a tuple of points of a proper curve `X`.  The exterior products of half-twisted crystals
on a stack `B` with the skyscraper crystal at `x` are a full subcategory of the half-twisted
crystals on the product of `B` with a power of `X`.  The tensor product of a crystal with the
skyscraper crystal depends only on the restriction to `x`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* II, Chapter 4.

## Main results

* `SatakeTheory.MainEquivalence.full_faithful_skyscraper`: exterior products with an image of the
  ground field.
* `SatakeTheory.MainEquivalence.exists_skyscraper`: the crystal.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.CoarseFunctor SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {ι : Type u} [Finite ι] {B : ClassicalPrestack k} (L : StackLine B)
  {x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)} {z : point k ⟶ tuplesDeRham X ι}
  (hz : deRhamMap (withConstant x (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) ι =
    toPoint _ ≫ z) {T₀} (hT₀ : (qcohMonoidal hm
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T₀)

include hz hT₀ in
/-- **Exterior products with the image of the ground field** at a tuple of points embed the
half-twisted crystals on `B`, and tensor products with it depend only on restrictions to the
tuple. -/
theorem full_faithful_skyscraper {N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌}
    {θ : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj ((hoToColours hm _).obj (hoObj N))}
    (hθ : (pullbackColourMap hm z).IsUniversalArrowTo θ)
    {e : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T₀) :
    let I := hoHalfTwistedFst L _ ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwistedProd L _) e
    I.Full ∧ I.Faithful ∧ Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L x) ⋙ I ≅ StableHomotopy.map _ _ e) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  let G := squareRootGerbe L
  let j := deRhamMap (withConstant x G)
  let w := Tori.bundlePart X G ι
  have hj : j ≫ w = 𝟙 _ :=
    LanglandsTheory.deRhamMap_comp_eq (withConstant x _) (ClassicalPrestack.fiberProductFst _ _)
  obtain ⟨l, -, _, _, ⟨c⟩⟩ := exists_pointImages (Tori.isIso_lift_bundlePart X G ι) hj hz
    (isUniversallyLeftAdjointable_toTuples X z) (leftFibrations_toTuples X z) hθ
  obtain ⟨i₀, -, -⟩ := exists_colourPullback_id hj
  -- half-twisted crystals among all crystals
  obtain ⟨i⟩ := nonempty_tensorCrystal_iso hT₀ he
  have hU (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  have := quasicategory_qcoh G.deRham
  have := quasicategory_qcoh (G.prod (pointsStack X ι)).deRham
  let J : HoHalfTwisted L ⥤ hoFunctor.obj (QCoh G.deRham : SSet.{u + 1}) :=
    (hoFunctor.map (halfTwisted L).ι).toFunctor
  let J' : HoHalfTwistedProd L (pointsStack X ι) ⥤
      hoFunctor.obj (QCoh (G.prod (pointsStack X ι)).deRham : SSet.{u + 1}) :=
    (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor
  obtain ⟨_, _⟩ : J.Full ∧ J.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : J'.Full ∧ J'.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  let s : hoHalfTwistedFst L _ ⋙ J' ≅ J ⋙ hoPullback w := eqToIso (congrArg Cat.Hom.toFunctor
    ((hoFunctor.map_comp _ _).symm.trans ((congrArg hoFunctor.map (halfTwistedFst_ι L _)).trans
      (hoFunctor.map_comp _ _))))
  let s' : StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L x) ⋙ J ≅ J' ⋙ hoPullback j :=
    eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map (negatedPullback_ι _ _)).trans (hoFunctor.map_comp _ _))))
  exact Functor.full_faithful_comp_of_factor (J := J ⋙ hoToColours hm _)
    (J' := J' ⋙ hoToColours hm _)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s (hoToColours hm _) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft J (Tori.hoToColoursSquare hm w) ≪≫
        (Functor.associator _ _ _).symm)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s' (hoToColours hm _) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft J' (Tori.hoToColoursSquare hm j) ≪≫
        (Functor.associator _ _ _).symm)
    i i₀ (c ≪≫ BraidedCategory.tensorLeftIsoTensorRight _)

include hz hT₀ in
/-- **The skyscraper crystal** `N` at a tuple of points: exterior products with it embed the
half-twisted crystals on `B`, and tensor products with it depend only on restrictions to the
tuple. -/
theorem exists_skyscraper : ∃ N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌,
    ∀ e : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι),
      e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
        ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T₀ →
      let I := hoHalfTwistedFst L _ ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) e
      I.Full ∧ I.Faithful ∧ Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L x) ⋙ I ≅ StableHomotopy.map _ _ e) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨N, θ, hθ⟩ := exists_universalSheaf (hm := hm)
    (isUniversallyLeftAdjointable_toTuples X z) (𝟙_ _)
  exact ⟨N, fun e he => full_faithful_skyscraper L hz hT₀ hθ he⟩

end SatakeTheory.MainEquivalence

end
