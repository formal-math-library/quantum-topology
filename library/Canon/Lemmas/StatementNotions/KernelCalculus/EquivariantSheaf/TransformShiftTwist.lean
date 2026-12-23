/-
The transform of a shifted and twisted kernel.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConvolutionShiftTwist

/-!
# The transform of a shifted and twisted kernel

At every object the transform of `K[s]{m}` is the transform of `K`, shifted by `s` and twisted by
`m`.

## Main definitions

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.fourierMukaiShiftTwistAppIso`
-/

open CategoryTheory

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (K : DerivedCategory (X.prod Y).Modules) (s m : ℤ) (A : DerivedCategory X.Modules)

/-- **The transform of `K[s]{m}` at an object** is that of `K`, shifted and twisted. -/
def fourierMukaiShiftTwistAppIso :
    ((fourierMukai X Y).obj (((X.prod Y).shiftTwist s m).obj K)).obj A ≅
      (Y.shiftTwist s m).obj (((fourierMukai X Y).obj K).obj A) :=
  let P := (derivedTensor (X.prod Y)).obj ((derivedPullback (Map.fst X Y)).obj A) ⋙
    derivedPushforwardSnd X Y
  (derivedPushforwardSnd X Y).mapIso (((derivedTensorTwistRightIso (X.prod Y) m).app
      ((derivedPullback (Map.fst X Y)).obj A)).app (K⟦s⟧)) ≪≫
    (derivedTwistPushforwardSndIso m X Y).app _ ≪≫
    (Y.derivedTwist m).mapIso ((P.commShiftIso s).app K)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
