import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.ReplacementFinal
import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.ReplacementPushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangePaste
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.BaseChange

/-!
# Base change from a pointwise pushforward along the path replacement

The fibre product of `g : Y' ⟶ Y` with `f : X ⟶ Y` is the pullback along `g` of the path
replacement of `f`, whose sheaves are those of `X` by pullback along the ends of the paths.  So
when pushforward along the path replacement is pointwise, pushforward along `f` commutes with
pullback along every `g` (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.isExchangeEquivalence_fibreProduct`: the exchange map.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [Quasicategory (moduleFamily k)] {X Y Y' : Prestack k}
  (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- **Base change along any map**, from a pointwise pushforward along the path replacement: the
exchange map of the fibre product is invertible. -/
theorem isExchangeEquivalence_fibreProduct (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (hP : HasPointwisePushforward (pathReplacement.proj f))
    {hY : Quasicategory (QCoh Y : SSet.{u + 1})} {hX : Quasicategory (QCoh X : SSet.{u + 1})}
    {hX₁ : Quasicategory (QCoh (pathReplacement f) : SSet.{u + 1})}
    {hY' : Quasicategory (QCoh Y' : SSet.{u + 1})}
    {hX' : Quasicategory (QCoh (Prestack.fibreProduct g f) : SSet.{u + 1})}
    {G : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G)
    {G₁ : (⟨_, hX₁⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩}
    (adj₁ : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (pathReplacement.proj f))) G₁)
    {G' : (⟨_, hX'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY'⟩}
    (adj' : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.fst g f))) G') :
    IsExchangeEquivalence adj adj' (ObjectProperty.homMk (underlyingPullback g))
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.snd g f)))
      (fibreProduct.pullbackTransformation g f) := by
  have hQ : underlyingPullback (pathReplacement.proj f) ≫
      underlyingPullback (fibreProduct.toPathReplacement g f) =
        underlyingPullback g ≫ underlyingPullback (fibreProduct.fst g f) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp,
      fibreProduct.toPathReplacement_proj]
  refine Adjunction.isExchangeEquivalence_of_equivalence_comp adj adj₁ adj'
    (b₁ := ObjectProperty.homMk (underlyingPullback (fibreProduct.snd (𝟙 Y) f)))
    (pathReplacement.isEquivalence_underlyingPullback_snd f)
    (α₁ := fibreProduct.pullbackTransformation (𝟙 Y) f) ?_ (ι₁_pullbackTransformation_eq (𝟙 Y) f)
    (isInvertibleTransformation_pullbackHomotopy hM _ _)
    (ObjectProperty.homMk (underlyingPullback g))
    (ObjectProperty.homMk (underlyingPullback (fibreProduct.toPathReplacement g f))) hQ
    (isStronglyFinal_mapSquare_toPathReplacement f g hM.1
      (hM.1.of_isPullback isPullback_moduleOneProj) hP adj₁ hQ) ?_
    (pullbackTransformation_eq_comp g f).symm
  · rw [ι₀_pullbackTransformation_eq, underlyingPullback_id, Category.id_comp]
    rfl
  · refine ObjectProperty.hom_ext _ ?_
    exact (underlyingPullback_comp _ _).symm.trans
      (congrArg underlyingPullback (fibreProduct.toPathReplacement_comp_snd g f))

end SatakeTheory.RankOne.DerivedGeometry.Prestack
