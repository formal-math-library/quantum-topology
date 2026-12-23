import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AddedPoints

/-!
# Convolution of sheaves on framed prestacks

Let `x` be a point of a proper curve.  Sheaves on the prestack of pairs of a finite subset that
contains `x` and a map to `W` from its neighbourhood, with a frame at `x`, have a convolution
product: the exterior product of two sheaves is pushed forward along the union of subsets.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.framedPullbacks`: the pullbacks between families of subsets.
* `SatakeTheory.CoarseFunctor.keepsUniversal_framedPullbacks`: addition of points to subsets.
* `SatakeTheory.CoarseFunctor.hasConvolution_framedPullbacks`: the convolution product.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack InfinityCat LanglandsSpectral.RankOne Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

namespace FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections}

attribute [local instance] Hom.monoid

theorem one_all : (1 : 𝟙_ (FramedFamily x) ⟶ all x) = toAll _ :=
  rfl

theorem fst_mul_snd_all : fst (all x) (all x) * snd _ _ = toAll _ :=
  rfl

variable {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- Maps of framed prestacks are left fibrations. -/
theorem leftFibrations_framedSpreads_map {A B : FramedFamily x} (d : A ⟶ B) :
    SSet.leftFibrations (Prestack.Hom.points ((framedSpreads x e he).map d)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_forgetFrame (pointValue x W) e he d).flip (leftFibrations_spreads_map W d.hom)

end FramedFamily

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

section

variable {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P} {b : Q ⟶ B} {r : B ⟶ S}

/-- Universal arrows, pulled back and tensored with sheaves from the new base, are universal. -/
theorem isUniversalArrowTo_eqToHom_tensor (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations (Prestack.Hom.points p))
    (sq : IsPullback (Prestack.Hom.points q) (Prestack.Hom.points b) (Prestack.Hom.points p)
      (Prestack.Hom.points r)) {F : ColoursQCoh hm P} {E : ColoursQCoh hm S}
    {η : F ⟶ (pullbackColourMap hm p).obj E} (hη : (pullbackColourMap hm p).IsUniversalArrowTo η)
    (K : ColoursQCoh hm B) (e : (pullbackColourMap hm q).obj ((pullbackColourMap hm p).obj E) =
      (pullbackColourMap hm b).obj ((pullbackColourMap hm r).obj E)) :
    (pullbackColourMap hm b).IsUniversalArrowTo (((pullbackColourMap hm q).map η ≫ eqToHom e) ▷
      (pullbackColourMap hm b).obj K ≫
        μ (pullbackColourMap hm b) ((pullbackColourMap hm r).obj E) K) := by
  have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨i, -, hi⟩ := LanglandsSpectral.exists_colourPullback_square w
  have h := isUniversalArrowTo_pullback_tensor (p := p) (q := q) (b := b) (r := r) hp hp' sq
    (e := i) (fun A => ⟨_, hi A⟩) hη K
  rw [hi] at h
  exact h

end

variable {X : Over (Spec (CommRingCat.of k))} {x : (algebraPoints X).sections} {W E : Prestack k}
  (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- The pullback functors between sheaves on framed prestacks. -/
abbrev framedPullbacks :
    TensorPullback fun A : FramedFamily x => ColoursQCoh hm ((framedSpreads x e he).obj A) :=
  (colourPullbacks hm).along (framedSpreads x e he)

/-- **Pushforward along addition of points** is compatible with products and tensor products. -/
theorem keepsUniversal_framedPullbacks {A B : FramedFamily x} {d : A ⟶ B}
    (hd : IsAdjointableMap d.hom) {c : ColoursQCoh hm ((framedSpreads x e he).obj A)}
    {c' : ColoursQCoh hm ((framedSpreads x e he).obj B)}
    {a : c ⟶ ((framedPullbacks hm e he).map d).obj c'}
    (ha : ((framedPullbacks hm e he).map d).IsUniversalArrowTo a) :
    (framedPullbacks hm e he).KeepsUniversal a :=
  ((isStrict_colourPullbacks hm).along (framedSpreads x e he)).keepsUniversal fun C K h =>
    isUniversalArrowTo_eqToHom_tensor hm (hd.framedSpreads e he)
      (FramedFamily.leftFibrations_framedSpreads_map e he d)
      (FramedFamily.isPullback_extendMap C.obj e he hd.subset).flip ha K h

theorem exists_keepsUniversal_framedPullbacks {A B : FramedFamily x} {d : A ⟶ B}
    (hd : IsAdjointableMap d.hom) (c : ColoursQCoh hm ((framedSpreads x e he).obj A)) :
    ∃ (c' : ColoursQCoh hm ((framedSpreads x e he).obj B))
      (a : c ⟶ ((framedPullbacks hm e he).map d).obj c'),
      (framedPullbacks hm e he).KeepsUniversal a := by
  have : ((framedPullbacks hm e he).map d).IsRightAdjoint :=
    LanglandsSpectral.isRightAdjoint_colourPullback hm (hd.framedSpreads e he)
  exact ⟨_, _, keepsUniversal_framedPullbacks hm e he hd
    ((Adjunction.ofIsRightAdjoint _).isUniversalArrowTo_unit c)⟩

/-- **Sheaves on the framed prestack have a convolution product.** -/
instance hasConvolution_framedPullbacks [IsProper X.hom] :
    HasConvolution (framedPullbacks hm e he) (FramedFamily.all x) where
  exists_one := by
    rw [FramedFamily.one_all]
    exact exists_keepsUniversal_framedPullbacks hm e he
      (.toKind (FramedFamily.isAdjointable_point x) _) _
  exists_mul c c' := by
    rw [FramedFamily.fst_mul_snd_all]
    exact exists_keepsUniversal_framedPullbacks hm e he
      (.toKind ((FramedFamily.isAdjointable_all x).union (FramedFamily.isAdjointable_all x)) _) _

end SatakeTheory.CoarseFunctor

end
