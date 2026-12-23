import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafFunctor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardCoproduct

/-!
# An equivalence from its values on the parts of fixed degree

D-modules on the Picard stack of a curve are the families of D-modules on its parts of fixed
degree.  So a linear functor to them from sheaves on a prestack, split into factors, is an
equivalence as soon as it takes each factor by an equivalence to one part, every part being
reached by exactly one factor: for the Fourier transform the factors are the weights of the
classifying stack, and the weight and the degree differ by a sign.

## Main results

* `LanglandsStatement.RankOne.isEquivalence_underlying_of_degreeParts`: the reduction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace SatakeTheory.RankOne

/-- Maps that form an equivalence to a product do so after an equivalence. -/
theorem InfinityCat.IsEquivalence.piLift_comp {A B : SSet.{u}} {s : A ⟶ B}
    (hs : InfinityCat.IsEquivalence s) {I : Type u} {C : I → SSet.{u}} {w : ∀ i, B ⟶ C i}
    (hw : InfinityCat.IsEquivalence (Pi.lift w)) :
    InfinityCat.IsEquivalence (Pi.lift fun i => s ≫ w i) := by
  rw [show (Pi.lift fun i => s ≫ w i) = s ≫ Pi.lift w from Pi.hom_ext _ _ fun i => by simp]
  exact hs.comp hw

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne
open _root_.ClassicalLanglands

/-- **An equivalence from its degree parts**: a linear functor `F : QCoh(Y) ⟶ D(Pic)` is an
equivalence if the projections `w i` split `QCoh(Y)` and, for a bijection `σ` from degrees, the
part of degree `d` of `F` is `w (σ d)` followed by an equivalence. -/
theorem isEquivalence_underlying_of_degreeParts (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {Y : Prestack k}
    {F : Prestack.tensoredQCoh Y ⟶ Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : IsLinearFunctor (associativeMonoidal (Prestack.pointMonoidal k))
        (Prestack.tensoredQCohAlgebra Y)
      (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F)
    {I : Type (u + 1)} {C : I → SSet.{u + 1}} (w : ∀ i, (Prestack.QCoh Y : SSet.{u + 1}) ⟶ C i)
    (hw : InfinityCat.IsEquivalence (Pi.lift w)) (σ : ULift.{u + 1} ℤ ≃ I)
    (G : ∀ d, C (σ d) ⟶ (Prestack.QCoh (degreePiece X d.down).deRham : SSet.{u + 1}))
    (hG : ∀ d, InfinityCat.IsEquivalence (G d))
    (h : ∀ d : ULift.{u + 1} ℤ, AreNaturallyEquivalent
      (hF.underlying ≫ Prestack.sheafFunctor (picardPrestack X).deRham ≫
        ClassicalPrestack.dmodPullback (degreePieceι X d.down))
      ((Prestack.sheafFunctor Y ≫ w (σ d)) ≫ G d)) :
    InfinityCat.IsEquivalence hF.underlying := by
  exact isEquivalence_of_factors (a := fun i => Prestack.sheafFunctor Y ≫ w i)
    (b := fun d : ULift.{u + 1} ℤ => Prestack.sheafFunctor (picardPrestack X).deRham ≫
      ClassicalPrestack.dmodPullback (degreePieceι X d.down))
    ((Prestack.isEquivalence_sheafFunctor Y).piLift_comp hw)
    ((Prestack.isEquivalence_sheafFunctor (picardPrestack X).deRham).piLift_comp
      (isEquivalence_piLift_dmodPullback_degreePiece k X)) σ G hG h

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
