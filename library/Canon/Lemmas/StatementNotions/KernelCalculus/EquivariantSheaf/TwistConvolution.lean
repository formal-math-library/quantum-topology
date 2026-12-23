/-
Convolution commutes with twists of either kernel.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPushforward
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TwistDerivedTensor

/-!
# Convolution commutes with twists of either kernel

Pullbacks, the derived tensor product and the pushforward all commute with the twist `{m}`, so a
twist of either kernel can be moved out of a convolution.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.convolutionTwistLeftIso`,
  `convolutionTwistRightIso` -/

open CategoryTheory Limits

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R) (m : ℤ)

/-- **Convolution commutes with twists of the kernel on `Y × Z`**, naturally in both kernels. -/
def convolutionTwistLeftIso :
    (Y.prod Z).derivedTwist m ⋙ convolution X Y Z ≅
      convolution X Y Z ⋙ (Functor.whiskeringRight _ _ _).obj ((X.prod Z).derivedTwist m) :=
  Functor.isoWhiskerRight (derivedTwistPullbackIso (Map.proj₂₃ X Y Z) m)
      ((derivedTensor (Y.prod (X.prod Z))).flip ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.proj₁₂ X Y Z)) ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd Y (X.prod Z))) ≪≫
    Functor.isoWhiskerLeft (derivedPullback (Map.proj₂₃ X Y Z))
      (Functor.isoWhiskerRight ((flipFunctor _ _ _).mapIso
          (derivedTensorTwistRightIso (Y.prod (X.prod Z)) m))
        ((Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.proj₁₂ X Y Z)) ⋙
          (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd Y (X.prod Z)))) ≪≫
    Functor.isoWhiskerLeft (derivedPullback (Map.proj₂₃ X Y Z) ⋙
        (derivedTensor (Y.prod (X.prod Z))).flip ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.proj₁₂ X Y Z)))
      ((Functor.whiskeringRight _ _ _).mapIso
        (derivedTwistPushforwardSndIso m Y (X.prod Z)))

/-- **Convolution commutes with twists of the kernel on `X × Y`**, naturally in both kernels. -/
def convolutionTwistRightIso :
    convolution X Y Z ⋙ (Functor.whiskeringLeft _ _ _).obj ((X.prod Y).derivedTwist m) ≅
      convolution X Y Z ⋙ (Functor.whiskeringRight _ _ _).obj ((X.prod Z).derivedTwist m) :=
  Functor.isoWhiskerLeft (derivedPullback (Map.proj₂₃ X Y Z) ⋙
      (derivedTensor (Y.prod (X.prod Z))).flip)
      (Functor.isoWhiskerRight ((Functor.whiskeringLeft _ _ _).mapIso
          (derivedTwistPullbackIso (Map.proj₁₂ X Y Z) m))
        ((Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd Y (X.prod Z)))) ≪≫
    Functor.isoWhiskerLeft (derivedPullback (Map.proj₂₃ X Y Z))
      (Functor.isoWhiskerRight ((flipFunctor _ _ _).mapIso
          (derivedTensorTwistLeftIso (Y.prod (X.prod Z)) m))
        ((Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.proj₁₂ X Y Z)) ⋙
          (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd Y (X.prod Z)))) ≪≫
    Functor.isoWhiskerLeft (derivedPullback (Map.proj₂₃ X Y Z) ⋙
        (derivedTensor (Y.prod (X.prod Z))).flip ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.proj₁₂ X Y Z)))
      ((Functor.whiskeringRight _ _ _).mapIso
        (derivedTwistPushforwardSndIso m Y (X.prod Z)))

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
