import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.Proofs.FrameData
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TimesGmFrames

/-!
# The frames over `W × B𝔾ₘ`

For the atlas `W ⟶ W × B𝔾ₘ` of de Rham prestacks: the points of `(W × B𝔾ₘ)_dR` with a trivial
bundle carry the sheaves of the whole, their frames those of `W_dR`, and the frames are a left
fibration that over the slice of every dg point is the product with the de Rham prestack of `𝔾ₘ`.

## Main results

* `LanglandsStatement.RankOne.exists_timesGmFrames`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  ClassicalLanglands SSet Simplicial Opposite

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open _root_.LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (W : Over (Spec (CommRingCat.of k)))

/-- **The frames of `W × B𝔾ₘ`**: the data through which the value of the pushforward along the
atlas `W ⟶ W × B𝔾ₘ` is computed. -/
theorem exists_timesGmFrames :
    ∃ (B P Z : Prestack k) (π : P ⟶ B) (hπ : SSet.leftFibrations (Prestack.Hom.points π))
      (pr : Z ⟶ (schemePrestack W).deRham) (i : (schemePrestack W).deRham ⟶ P)
      (vB : B ⟶ (schemePrestack W).deRham) (r : B ⟶ (schemeTimesGm W).deRham) (a : Z ⟶ P)
      (c : Z ⟶ schemeDeRham (gmSpec (CommRingCat.of k))),
      SSet.leftFibrations (Prestack.Hom.points pr) ∧
      i ≫ π ≫ r = ClassicalPrestack.deRhamMap (schemeToTimesGm W) ∧ i ≫ π ≫ vB = 𝟙 _ ∧
      a ≫ π = pr ≫ i ≫ π ∧
      IsPullback (Prestack.dgPointsMap a) (Prestack.dgPointsMap pr) (Prestack.dgPointsMap π)
        (Prestack.dgPointsMap (i ≫ π)) ∧
      IsPullback (Prestack.dgPointsMap c) (Prestack.dgPointsMap pr)
        (Prestack.dgPointsMap (Prestack.toPoint (schemeDeRham (gmSpec (CommRingCat.of k)))))
        (Prestack.dgPointsMap (Prestack.toPoint (schemePrestack W).deRham)) ∧
      Prestack.IsSliceProduct (schemeDeRham (gmSpec (CommRingCat.of k))) π hπ ∧
      InfinityCat.IsEquivalence (Prestack.underlyingPullback i) ∧
      InfinityCat.IsEquivalence (Prestack.underlyingPullback r) := by
  have : (schemePrestack W).p.Faithful := inferInstanceAs (CategoryOfElements.π _).Faithful
  exact ClassicalPrestack.exists_frameData (schemeToTimesGm W) (timesGmProj W)
    (A := (Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))
    (autSchemeToTimesGmEquiv W) (autSchemeToTimesGmEquiv_natural W)
    (ClassicalPrestack.descends_reachedPoints (k := k) _ _
      fun x _ => exists_smooth_reach_schemeToTimesGm W x)
    (schemeToTimesGm_comp_timesGmProj W)

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
