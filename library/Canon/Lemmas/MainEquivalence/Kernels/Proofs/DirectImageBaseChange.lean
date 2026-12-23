import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Affine
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TensorCharts

/-!
# Direct images of sheaves along perfect stacks change base

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImage.pullImage`: they change base.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Direct images along perfect stacks change base.** -/
theorem IsDirectImage.pullImage {L C B : Prestack k} (hL : IsPerfectArtinStack L) (v : B ⟶ C)
    {M : sheafColours C} {R : sheafColours (prod L C)}
    {a : (colourPullback (prod.snd L C)).obj M ⟶ R} (ha : IsDirectImage (prod.snd L C) a) :
    IsDirectImage (prod.snd L B)
      (MainEquivalence.pullImage (u := prod.map (𝟙 L) v) (prod.map_snd _ _) a) := by
  have := quasicategory_dgAlgebra k
  exact ha.pullImage_of_leftFibration (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.{u + 1}.rlp) (LanglandsTheory.isPullback_points_prodSnd L C).flip
      L.property)
    (LanglandsTheory.hasPointwisePushforward_prodSnd (isCoCartesianFamily_moduleFamilyProj k) hL C)
    (CoarseFunctor.isPullback_dgPointsMap_prodMap L v) (prod.map_snd _ _)

end SatakeTheory.MainEquivalence

end
