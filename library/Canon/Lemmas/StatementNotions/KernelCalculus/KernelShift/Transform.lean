/-
Shifts of the kernel of a transform against shifts and twists of the object.
-/
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelShift.Exchange
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformExchange
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelShift.TwistShift

/-!
# Shifts of kernels against shifts and twists of objects

The transform of `K[y]` is that of `K` shifted by `y`, and under this identification a twist and a
shift by two of the object come out as the shift of how they come out for `K`.  The compatibility
of the twist of a derived pullback with shifts is taken from the statement for derived
totalisations, so that no functors of complexes of sheaves are compared.

## Main definitions and results

* `KernelCalculus.KhovanovStudies.KernelShift.kernelShiftIso`
* `KernelCalculus.KhovanovStudies.KernelShift.kernelShiftIso_exchange`
-/

open CategoryTheory KernelCalculus.CategoryTheory CategoryTheory.Linear ComplexShape Limits
  AlgebraicGeometry GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram

noncomputable section

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

namespace KernelCalculus.KhovanovStudies.KernelShift

open _root_.KhovanovStudies.KernelShift

section Pullback

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y) (m : ℤ)

/-- The twist isomorphism of a derived pullback commutes with shifts. -/
instance commShift_derivedTwistPullbackIso :
    NatTrans.CommShift (derivedTwistPullbackIso φ m).hom ℤ :=
  commShift_derivedTwistedTotalisation (Y.twist m) (X.twist m) (RightModule.bar φ.bimodule)
    (RightModule.isInvertedBy_totalisation_bar φ.bimodule) (twistBarIso φ m)

end Pullback

section Pushforward

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q) (m : ℤ)

/-- The twist isomorphism of a derived pushforward commutes with shifts. -/
instance commShift_derivedTwistPushforwardSndIso :
    NatTrans.CommShift (derivedTwistPushforwardSndIso m X Y).hom ℤ := by
  have : NatTrans.CommShift (twistPushforwardComplexIso m X Y).hom ℤ := by
    unfold twistPushforwardComplexIso
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  exact commShift_descendExchange _ _ _ (twistPushforwardComplexIso m X Y)

end Pushforward

section Tensor

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) (m y : ℤ)

/-- **The derived tensor product with a shifted second object**, natural in both variables. -/
def tensorShiftRightIso :
    derivedTensor X ⋙ (Functor.whiskeringLeft _ _ _).obj (shiftFunctor _ y) ≅
      derivedTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  Functor.isoWhiskerRight (externalShiftRightIso X X y)
      ((Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.diagonal X))) ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct X X) ((Functor.whiskeringRight _ _ _).mapIso
      ((derivedPullback (Map.diagonal X)).commShiftIso y))

/-- A shift by two of the first factor and a shift of the second come out of a tensor product in
either order. -/
theorem tensorShift_exchange (A B : DerivedCategory X.Modules) :
    ((derivedTensorShiftLeftIso X 2).hom.app A).app (B⟦y⟧) ≫
        (((tensorShiftRightIso X y).hom.app A).app B)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorComm _ y 2).hom.app (((derivedTensor X).obj A).obj B) =
      ((tensorShiftRightIso X y).hom.app (A⟦(2 : ℤ)⟧)).app B ≫
        (((derivedTensorShiftLeftIso X 2).hom.app A).app B)⟦y⟧' :=
  exchange_comp (derivedExternalProduct X X) (derivedPullback (Map.diagonal X))
    (derivedExternalProductShiftLeftIso X X 2).hom (externalShiftRightIso X X y).hom
    (shiftFunctorComm _ y 2).hom ((derivedPullback (Map.diagonal X)).commShiftIso (2 : ℤ)).hom
    ((derivedPullback (Map.diagonal X)).commShiftIso y).hom (shiftFunctorComm _ y 2).hom A B
    (externalShift_exchange X X y A B)
    (commShiftIso_exchange _ 2 y)

/-- A twist of the first factor and a shift of the second come out of a tensor product in either
order. -/
theorem tensorTwistShift_exchange (A B : DerivedCategory X.Modules) :
    ((derivedTensorTwistLeftIso X m).hom.app A).app (B⟦y⟧) ≫
        (X.derivedTwist m).map (((tensorShiftRightIso X y).hom.app A).app B) ≫
          ((X.derivedTwist m).commShiftIso y).hom.app (((derivedTensor X).obj A).obj B) =
      ((tensorShiftRightIso X y).hom.app ((X.derivedTwist m).obj A)).app B ≫
        (((derivedTensorTwistLeftIso X m).hom.app A).app B)⟦y⟧' := by
  have h (A B : DerivedCategory X.Modules) : ((derivedTensorTwistLeftIso X m).hom.app A).app B =
      (derivedPullback (Map.diagonal X)).map
          (((externalTwistLeftIso X X m).hom.app A).app B) ≫
        (derivedTwistPullbackIso (Map.diagonal X) m).hom.app
          (((derivedExternalProduct X X).obj A).obj B) := by
    simp [derivedTensorTwistLeftIso, derivedTensorTwistIso, externalTwistLeftIso,
      derivedTensor]
  rw [h, h]
  exact exchange_comp (derivedExternalProduct X X) (derivedPullback (Map.diagonal X))
    (externalTwistLeftIso X X m).hom (externalShiftRightIso X X y).hom
    (((X.prod X).derivedTwist m).commShiftIso y).hom
    (derivedTwistPullbackIso (Map.diagonal X) m).hom
    ((derivedPullback (Map.diagonal X)).commShiftIso y).hom
    ((X.derivedTwist m).commShiftIso y).hom A B
    (externalTwistShift_exchange X X m y A B)
    (exchange_of_commShift _ y)

end Tensor

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q) (m y : ℤ)

/-- **A shift of the kernel comes out of a transform**, naturally in the kernel and the object. -/
def kernelShiftIso :
    shiftFunctor (DerivedCategory (X.prod Y).Modules) y ⋙ fourierMukai X Y ≅
      fourierMukai X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  Functor.transformKernelIso (derivedTensor (X.prod Y))
    (tensorShiftRightIso (X.prod Y) y) ((derivedPushforwardSnd X Y).commShiftIso y)

variable (K : DerivedCategory (X.prod Y).Modules) (A : DerivedCategory X.Modules)

/-- A shift by two of the object and a shift of the kernel come out in either order. -/
theorem kernelShiftIso_exchange_shift :
    ((fourierMukaiObjectShiftIso 2 X Y).hom.app (K⟦y⟧)).app A ≫
        (((kernelShiftIso X Y y).hom.app K).app A)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorComm _ y 2).hom.app (((fourierMukai X Y).obj K).obj A) =
      ((kernelShiftIso X Y y).hom.app K).app (A⟦(2 : ℤ)⟧) ≫
        (((fourierMukaiObjectShiftIso 2 X Y).hom.app K).app A)⟦y⟧' :=
  Functor.transformKernelIso_exchange (derivedTensor (X.prod Y)) _ _ _ _ _
    (shiftFunctorComm _ y 2).hom (shiftFunctorComm _ y 2).hom
    (tensorShift_exchange (X.prod Y) y) (commShiftIso_exchange _ 2 y) K A

/-- A twist of the object and a shift of the kernel come out in either order. -/
theorem kernelShiftIso_exchange_twist :
    ((fourierMukaiObjectTwistIso m X Y).hom.app (K⟦y⟧)).app A ≫
        (Y.derivedTwist m).map (((kernelShiftIso X Y y).hom.app K).app A) ≫
          ((Y.derivedTwist m).commShiftIso y).hom.app (((fourierMukai X Y).obj K).obj A) =
      ((kernelShiftIso X Y y).hom.app K).app ((X.derivedTwist m).obj A) ≫
        (((fourierMukaiObjectTwistIso m X Y).hom.app K).app A)⟦y⟧' :=
  Functor.transformKernelIso_exchange (derivedTensor (X.prod Y)) _ _ _ _ _
    (((X.prod Y).derivedTwist m).commShiftIso y).hom ((Y.derivedTwist m).commShiftIso y).hom
    (tensorTwistShift_exchange (X.prod Y) m y) (exchange_of_commShift _ y) K A

/-- **The twist and shift by two of the object come out of the transform of a shifted kernel as
the shift of how they come out of that of the kernel.** -/
theorem kernelShiftIso_exchange :
    ((fourierMukaiObjectTwistShiftIso 2 m X Y).hom.app (K⟦y⟧)).app A ≫
        (Y.derivedTwist m ⋙ shiftFunctor (DerivedCategory Y.Modules) (2 : ℤ)).map
          (((kernelShiftIso X Y y).hom.app K).app A) ≫
          (((Y.derivedTwist m).commShiftIso y).hom.app
            (((fourierMukai X Y).obj K).obj A))⟦(2 : ℤ)⟧' ≫
            (shiftFunctorComm _ y 2).hom.app
              ((Y.derivedTwist m).obj (((fourierMukai X Y).obj K).obj A)) =
      ((kernelShiftIso X Y y).hom.app K).app
          ((X.derivedTwist m ⋙ shiftFunctor (DerivedCategory X.Modules) (2 : ℤ)).obj A) ≫
        (((fourierMukaiObjectTwistShiftIso 2 m X Y).hom.app K).app A)⟦y⟧' := by
  have hs := kernelShiftIso_exchange_shift X Y y K ((X.derivedTwist m).obj A)
  have ht := congrArg (shiftFunctor (DerivedCategory Y.Modules) (2 : ℤ)).map
    (kernelShiftIso_exchange_twist X Y m y K A)
  have hn := (shiftFunctorComm (DerivedCategory Y.Modules) y 2).hom.naturality
    (((fourierMukaiObjectTwistIso m X Y).hom.app K).app A)
  simp only [Functor.map_comp] at ht
  dsimp at hs ht hn ⊢
  rw [fourierMukaiObjectTwistShiftIso_hom_app_app, fourierMukaiObjectTwistShiftIso_hom_app_app,
    Functor.map_comp, Category.assoc, reassoc_of% ht, ← reassoc_of% hs]
  exact congrArg (fun t => _ ≫ _ ≫ t) hn

end Transform

end KernelCalculus.KhovanovStudies.KernelShift

end
