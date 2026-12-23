/-
Symmetry of the derived tensor product.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DerivedExternalProductAssoc
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackComp

/-!
# Symmetry of the derived tensor product

The derived external product is symmetric up to exchanging the factors of the product, and the
diagonal does not see this exchange.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedTensorSymmetry`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

namespace Map

open _root_.AlgebraicGeometry.GradedRingDiagram.Map

theorem diagonal_comp_swap : (diagonal X).comp (swap X X) = diagonal X := by
  have h : (fun U => ((diagonal X).comp (swap X X)).app U) = fun U => (diagonal X).app U := by
    funext U
    refine AlgHom.ext fun f => ?_
    show (diagonal X).app U ((swap X X).app (U, U) f) = (diagonal X).app U f
    induction f using TensorProduct.induction_on with
    | zero => exact congrArg ((diagonal X).app U) (map_zero _)
    | add f g hf hg =>
      exact (congrArg ((diagonal X).app U) (map_add _ f g)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hf hg).trans (map_add _ f g).symm))
    | tmul a b =>
      refine (congrArg ((diagonal X).app U) (swap_app_tmul X X (U, U) a b)).trans ?_
      exact (Algebra.TensorProduct.lift_tmul (AlgHom.id ℂ (X.ring U)) (AlgHom.id ℂ (X.ring U))
        (fun _ _ => Commute.all _ _) b a).trans ((mul_comm b a).trans
          (Algebra.TensorProduct.lift_tmul (AlgHom.id ℂ (X.ring U)) (AlgHom.id ℂ (X.ring U))
            (fun _ _ => Commute.all _ _) a b).symm)
  show Map.mk _ _ (fun U => ((diagonal X).comp (swap X X)).app U) _ _ =
    Map.mk (diagonal X).base (diagonal X).base_monotone (fun U => (diagonal X).app U)
      (diagonal X).natural (diagonal X).equivariant
  congr 1

end Map

/-- **The derived tensor product is symmetric**, naturally in both variables. -/
def derivedTensorSymmetry : derivedTensor X ≅ (derivedTensor X).flip :=
  Functor.isoWhiskerRight (derivedExternalProductSwap X X) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct X X).flip
      ((NatIso.ofComponents (fun F => Functor.associator F _ _) :
        (Functor.whiskeringRight (DerivedCategory X.Modules) _ _).obj
            (derivedPullback (Map.swap X X)) ⋙
          (Functor.whiskeringRight (DerivedCategory X.Modules) _ _).obj
            (derivedPullback (Map.diagonal X)) ≅
        (Functor.whiskeringRight _ _ _).obj
          (derivedPullback (Map.swap X X) ⋙ derivedPullback (Map.diagonal X))) ≪≫
        (Functor.whiskeringRight _ _ _).mapIso
          (derivedPullbackCompIso (Map.diagonal X) (Map.swap X X) ≪≫
            eqToIso (congrArg derivedPullback (Map.diagonal_comp_swap X)))) ≪≫
    NatIso.ofComponents (fun K => NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun _ => NatTrans.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm))

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
