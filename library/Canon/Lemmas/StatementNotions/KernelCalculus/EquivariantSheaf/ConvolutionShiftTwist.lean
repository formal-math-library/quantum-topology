/-
Convolutions of shifted and twisted kernels.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.Exactness
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TwistAdd
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TwistConvolution

/-!
# Convolutions of shifted and twisted kernels

The functors `K ↦ K[s]{m}` compose by adding the two numbers, and a convolution commutes with
them in either kernel.

## Main definitions

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.shiftTwist`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.shiftTwistAddIso`, `shiftTwistZeroIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.convolutionShiftTwistLeftIso`,
  `convolutionShiftTwistRightIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedTwistSingleShiftIso`
-/

open CategoryTheory Limits

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

section Basic

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The functor `K ↦ K[s]{m}`. -/
@[reducible] def shiftTwist (s m : ℤ) : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  shiftFunctor _ s ⋙ X.derivedTwist m

instance (m : ℤ) : (X.derivedTwist m).CommShift ℤ :=
  inferInstanceAs ((X.twist m).mapDerivedCategory.CommShift ℤ)

instance (m : ℤ) : (X.derivedTwist m).IsTriangulated :=
  inferInstanceAs (X.twist m).mapDerivedCategory.IsTriangulated

/-- The numbers of shifts and twists add. -/
def shiftTwistAddIso {s s' t m m' k : ℤ} (hs : s + s' = t) (hm : m + m' = k) :
    X.shiftTwist s m ⋙ X.shiftTwist s' m' ≅ X.shiftTwist t k :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((X.derivedTwist m).commShiftIso s').symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (derivedTwistAddIso X hm)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (shiftFunctorAdd' _ s s' t hs).symm _

/-- No shift and no twist. -/
def shiftTwistZeroIso : X.shiftTwist 0 0 ≅ 𝟭 (DerivedCategory X.Modules) :=
  Functor.isoWhiskerRight (shiftFunctorZero _ ℤ) _ ≪≫ Functor.leftUnitor _ ≪≫ derivedTwistZeroIso X

/-- The shift alone. -/
def shiftTwistShiftIso (s : ℤ) :
    X.shiftTwist s 0 ≅ shiftFunctor (DerivedCategory X.Modules) s :=
  Functor.isoWhiskerLeft _ (derivedTwistZeroIso X) ≪≫ Functor.rightUnitor _

/-- The twist of a sheaf in degree `n` is that in degree zero, shifted by `-n` and twisted. -/
def derivedTwistSingleShiftIso (M : X.Modules) (n m : ℤ) :
    (X.derivedTwist m).obj ((DerivedCategory.singleFunctor X.Modules n).obj M) ≅
      (X.shiftTwist (-n) m).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M) :=
  (X.derivedTwist m).mapIso
    ((((DerivedCategory.singleFunctors X.Modules).shiftIso (-n) n 0 (by omega)).app M).symm)

end Basic

section Convolution

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R) (s m : ℤ) (K : DerivedCategory (Y.prod Z).Modules)
  (L : DerivedCategory (X.prod Y).Modules)

/-- **A shift and a twist of the kernel on `Y × Z` come out of a convolution.** -/
def convolutionShiftTwistLeftIso :
    ((convolution X Y Z).obj (((Y.prod Z).shiftTwist s m).obj K)).obj L ≅
      ((X.prod Z).shiftTwist s m).obj (((convolution X Y Z).obj K).obj L) :=
  (((convolutionTwistLeftIso X Y Z m).app (K⟦s⟧)).app L) ≪≫
    ((X.prod Z).derivedTwist m).mapIso ((((convolution X Y Z).flip.obj L).commShiftIso s).app K)

/-- **A shift and a twist of the kernel on `X × Y` come out of a convolution.** -/
def convolutionShiftTwistRightIso :
    ((convolution X Y Z).obj K).obj (((X.prod Y).shiftTwist s m).obj L) ≅
      ((X.prod Z).shiftTwist s m).obj (((convolution X Y Z).obj K).obj L) :=
  (((convolutionTwistRightIso X Y Z m).app K).app (L⟦s⟧)) ≪≫
    ((X.prod Z).derivedTwist m).mapIso ((((convolution X Y Z).obj K).commShiftIso s).app L)

end Convolution

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
