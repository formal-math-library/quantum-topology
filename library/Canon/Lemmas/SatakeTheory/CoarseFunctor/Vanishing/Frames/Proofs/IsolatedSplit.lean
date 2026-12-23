import Canon.Lemmas.CategoryTheory.Monoidal.StrictBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.IsolatedUnion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.IsolatedMaps

/-!
# Maps of sheaves that split at an isolated point

On the framed prestacks universal arrows of pullbacks are kept by base change along pullbacks of
families.  So a map from the pushforward of a sheaf from the subset `{x}` splits near the subsets in
which `x` is isolated as soon as it splits at `{x}`.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_framedPullbacks`: base change.
* `SatakeTheory.CoarseFunctor.isSplitMono_isolated`: the splitting.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
open DerivedGeometry.Prestack (algebraPoints pullbackColourMap IsUniversallyLeftAdjointable)
open LanglandsSpectral.RankOne (ColoursQCoh)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Base change of universal arrows** for sheaves on prestacks. -/
theorem isUniversalArrowTo_map_eqToHom {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P} {b : Q ⟶ B}
    {r : B ⟶ S} (hp : IsUniversallyLeftAdjointable p)
    (hp' : leftFibrations (Prestack.Hom.points p))
    (sq : IsPullback (Prestack.Hom.points q) (Prestack.Hom.points b) (Prestack.Hom.points p)
      (Prestack.Hom.points r)) {F : ColoursQCoh hm P} {E : ColoursQCoh hm S}
    {η : F ⟶ (pullbackColourMap hm p).obj E} (hη : (pullbackColourMap hm p).IsUniversalArrowTo η)
    (e : (pullbackColourMap hm q).obj ((pullbackColourMap hm p).obj E) =
      (pullbackColourMap hm b).obj ((pullbackColourMap hm r).obj E)) :
    (pullbackColourMap hm b).IsUniversalArrowTo ((pullbackColourMap hm q).map η ≫ eqToHom e) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨i, -, hi⟩ := exists_colourPullback_square w
  have h := isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
    (hp.isLeftAdjointableAt_field (𝟙 S)).isKeptUniversal_of_isPullback hp' sq w hζ) hη hi
  rw [hi] at h
  exact h

variable {X : Over (Spec (CommRingCat.of k))} {x : (algebraPoints X).sections} {W E : Prestack k}
  {e : E ⟶ W} {he : leftFibrations (Prestack.Hom.points e)}

/-- **Base change of universal arrows** along pullbacks of families. -/
theorem isUniversalArrowTo_framedPullbacks {A B C D : FramedFamily x} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {l : C ⟶ D} (sq : IsPullback f.hom.index g.hom.index h.hom.index l.hom.index)
    (hf : f.hom.index ≫ B.obj.subset = A.obj.subset) (hh : IsAdjointableMap h.hom)
    (hl : l.hom.index ≫ D.obj.subset = C.obj.subset)
    {M : ColoursQCoh hm ((framedSpreads x e he).obj B)}
    {R : ColoursQCoh hm ((framedSpreads x e he).obj D)}
    {θ : M ⟶ ((framedPullbacks hm e he).map h).obj R}
    (hθ : ((framedPullbacks hm e he).map h).IsUniversalArrowTo θ)
    (i : ((framedPullbacks hm e he).map f).obj (((framedPullbacks hm e he).map h).obj R) =
      ((framedPullbacks hm e he).map g).obj (((framedPullbacks hm e he).map l).obj R)) :
    ((framedPullbacks hm e he).map g).IsUniversalArrowTo
      (((framedPullbacks hm e he).map f).map θ ≫ eqToHom i) :=
  isUniversalArrowTo_map_eqToHom (hh.framedSpreads e he)
    (FramedFamily.leftFibrations_framedSpreads_map e he h)
    (isPullback_liftedPrestacks_map _ e he (ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext sq.w))
      (isPullback_spreads_map W sq hf hl)) hθ i

variable [IsProper X.hom]

open FramedFamily in
/-- **A map from a pushforward from the point** that splits at the point splits near the subsets in
which the point is isolated. -/
theorem isSplitMono_isolated {M : ColoursQCoh hm ((framedSpreads x e he).obj (point x))}
    {U V : ColoursQCoh hm ((framedSpreads x e he).obj (all x))}
    {ξ : M ⟶ ((framedPullbacks hm e he).map (point x).toAll).obj U}
    (hξ : ((framedPullbacks hm e he).map (point x).toAll).IsUniversalArrowTo ξ) {φ : U ⟶ V}
    (hφ : IsSplitMono (ξ ≫ ((framedPullbacks hm e he).map (point x).toAll).map φ)) :
    IsSplitMono (((framedPullbacks hm e he).map (isolated x).toAll).map φ) := by
  have := full_pointToIsolated x e he
  have : ((framedPullbacks hm e he).map (pointToIsolated x)).Full :=
    full_colourPullback ((framedSpreads x e he).map (pointToIsolated x))
  exact ((isStrict_colourPullbacks hm).along (framedSpreads x e he)).isSplitMono_map
    (f := 𝟙 (point x)) (g := pointToIsolated x) rfl
    (isUniversalArrowTo_framedPullbacks (isPullback_pointToIsolated x) rfl
      (.toKind (isAdjointable_point x) _) rfl hξ) hφ

end SatakeTheory.CoarseFunctor

end
