/-
The projection formula for pushforward along a projection.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.MapIdentities
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackExternal
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardBaseChange
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardExternal

/-!
# The projection formula

For every object `M` on `X × Y` and `N` on `Y` the derived pushforward along `X × Y ⟶ Y` of the
derived tensor product of `M` with the pullback of `N` is the derived tensor product of the
pushforward of `M` with `N`, naturally in both and without boundedness: both are the external
product of `M` and `N` pulled back along the graph of the projection and pushed forward.

## Main definitions

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedProjectionFormulaIso`
-/

open CategoryTheory

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

namespace Map

open _root_.AlgebraicGeometry.GradedRingDiagram.Map

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The graph of the projection, in both descriptions. -/
theorem idProd_diagonal_prodReassoc :
    (idProd X (diagonal Y)).comp (prodReassoc X Y Y) =
      (diagonal (X.prod Y)).comp (prodMap (Map.id (X.prod Y)) (snd X Y)) := by
  simp only [prodReassoc, prodMap, idProd, diagonal, comp_lift, ← comp_assoc, lift_fst, lift_snd,
    comp_id]
  rw [lift_fst_snd]
  rfl

end Map

/-- The common value of the two sides of the projection formula. -/
@[reducible] def graphPushforward :
    DerivedCategory ((X.prod Y).prod Y).Modules ⥤ DerivedCategory Y.Modules :=
  derivedPullback ((Map.diagonal (X.prod Y)).comp
      (Map.prodMap (Map.id (X.prod Y)) (Map.snd X Y))) ⋙
    derivedPushforwardSnd X Y

/-- The pushforward of the derived tensor product, through the external product. -/
def pushTensorGraphIso :
    derivedTensor (X.prod Y) ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.snd X Y)) ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd X Y) ≅
      derivedExternalProduct (X.prod Y) Y ⋙
        (Functor.whiskeringRight _ _ _).obj (graphPushforward X Y) :=
  (Functor.isoWhiskerRight
      (derivedPullbackExternalIso (Map.id (X.prod Y)) (Map.snd X Y) ≪≫
        Functor.isoWhiskerRight (derivedPullbackIdIso (X.prod Y)) _ ≪≫ Functor.leftUnitor _)
      ((Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).obj
        (derivedPullback (Map.diagonal (X.prod Y)) ⋙ derivedPushforwardSnd X Y))).symm ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct (X.prod Y) Y)
      ((Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).mapIso
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (derivedPullbackCompIso _ _) (derivedPushforwardSnd X Y)))

/-- The tensor product with the pushforward, through the external product. -/
def tensorPushGraphIso :
    derivedPushforwardSnd X Y ⋙ derivedTensor Y ≅
      derivedExternalProduct (X.prod Y) Y ⋙
        (Functor.whiskeringRight _ _ _).obj (graphPushforward X Y) :=
  Functor.isoWhiskerRight (derivedPushforwardSndExternalIso X Y Y)
      ((Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).obj
        (derivedPullback (Map.diagonal Y))) ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct (X.prod Y) Y)
      ((Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).mapIso
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (derivedPullback (Map.prodReassoc X Y Y))
            (derivedPushforwardSndBaseChangeIso X (Map.diagonal Y)) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight
            (derivedPullbackCompIso _ _ ≪≫
              eqToIso (congrArg derivedPullback (Map.idProd_diagonal_prodReassoc X Y)))
            (derivedPushforwardSnd X Y)))

/-- **The projection formula**: `π_*(M ⊗ π^* N) ≅ π_* M ⊗ N`, naturally in both. -/
def derivedProjectionFormulaIso :
    derivedTensor (X.prod Y) ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.snd X Y)) ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd X Y) ≅
      derivedPushforwardSnd X Y ⋙ derivedTensor Y :=
  pushTensorGraphIso X Y ≪≫ (tensorPushGraphIso X Y).symm

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
