import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.Proofs.ReachedComonadic
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TimesGmAtlas

/-!
# Pullback of D-modules from `W × B𝔾ₘ` to `W` descends

Line bundles are trivial near every point of the base, so pullback of D-modules along the atlas
`W ⟶ W × B𝔾ₘ` is conservative and preserves the totalisations of the cosimplicial objects that it
splits.

## Main results

* `LanglandsStatement.RankOne.isConservative_dmodPullback_schemeToTimesGm`
* `LanglandsStatement.RankOne.hasPreservedTotalization_dmodPullback_schemeToTimesGm`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : Type u} [Field k] [CharZero k] (W : Over (Spec (CommRingCat.of k)))

/-- **Pullback of D-modules from `W × B𝔾ₘ` to `W` is conservative.** -/
theorem isConservative_dmodPullback_schemeToTimesGm :
    IsConservative (ClassicalPrestack.dmodPullback (schemeToTimesGm W)) :=
  ClassicalPrestack.isConservative_dmodPullback_of_reached _
    fun x _ => exists_smooth_reach_schemeToTimesGm W x

/-- **Pullback of D-modules from `W × B𝔾ₘ` to `W` preserves split totalisations.** -/
theorem hasPreservedTotalization_dmodPullback_schemeToTimesGm
    (V : CosimplicialObjectIn
      (Prestack.QCoh (schemeTimesGm W).deRham : SSet.{u + 1}))
    (hV : IsFSplit (ClassicalPrestack.dmodPullback (schemeToTimesGm W)) V) :
    HasPreservedTotalization (ClassicalPrestack.dmodPullback (schemeToTimesGm W)) V :=
  ClassicalPrestack.hasPreservedTotalization_dmodPullback_of_reached _
    (fun x _ => exists_smooth_reach_schemeToTimesGm W x) V hV

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
