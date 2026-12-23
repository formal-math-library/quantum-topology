/-
Derived pullback and the derived tensor product.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProductMap
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackComp

/-!
# Derived pullback and the derived tensor product

A morphism commutes with the diagonals, so where derived pullback along its square takes external
products to external products of pullbacks, derived pullback along it takes derived tensor
products to derived tensor products.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPullbackTensorIsoOfExternal`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y)

/-- **Derived pullback takes derived tensor products to derived tensor products**, given that it
takes external products to external products. -/
def derivedPullbackTensorIsoOfExternal
    (e : derivedExternalProduct Y Y ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.prodMap φ φ)) ≅
      derivedPullback φ ⋙ derivedExternalProduct X X ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback φ)) :
    derivedTensor Y ⋙ (Functor.whiskeringRight _ _ _).obj (derivedPullback φ) ≅
      derivedPullback φ ⋙ derivedTensor X ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback φ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct Y Y)
      (((NatIso.ofComponents (fun F => Functor.associator F _ _) :
          (Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).obj
              (derivedPullback (Map.diagonal Y)) ⋙
            (Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).obj (derivedPullback φ) ≅
          (Functor.whiskeringRight _ _ _).obj
            (derivedPullback (Map.diagonal Y) ⋙ derivedPullback φ))) ≪≫
        (Functor.whiskeringRight _ _ _).mapIso
          (derivedPullbackCompIso φ (Map.diagonal Y) ≪≫
            eqToIso (congrArg derivedPullback (Map.comp_diagonal φ)) ≪≫
            (derivedPullbackCompIso (Map.diagonal X) (Map.prodMap φ φ)).symm) ≪≫
        (NatIso.ofComponents (fun F => Functor.associator F _ _) :
          (Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).obj
              (derivedPullback (Map.prodMap φ φ)) ⋙
            (Functor.whiskeringRight (DerivedCategory Y.Modules) _ _).obj
              (derivedPullback (Map.diagonal X)) ≅
          (Functor.whiskeringRight _ _ _).obj
            (derivedPullback (Map.prodMap φ φ) ⋙ derivedPullback (Map.diagonal X))).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e _ ≪≫
    NatIso.ofComponents (fun A => NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun _ => NatTrans.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm))

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
