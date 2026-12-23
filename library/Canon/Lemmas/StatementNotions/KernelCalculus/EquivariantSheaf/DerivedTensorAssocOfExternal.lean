/-
Associativity of the derived tensor product.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProductMap
import Canon.Lemmas.CategoryTheory.AssociatorThroughExternal
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DerivedExternalProductAssoc
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackComp

/-!
# Associativity of the derived tensor product

The two double diagonals agree up to the reindexing of the triple product, so where derived
pullback along the product of the diagonal and an identity takes external products to external
products, the associativity of external products gives that of derived tensor products.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedTensorAssocOfExternal`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

namespace Map

open _root_.AlgebraicGeometry.GradedRingDiagram.Map

theorem diagonal_app_tmul (U : P) (a b : X.ring U) :
    (diagonal X).app U (a ⊗ₜ[ℂ] b) = a * b :=
  Algebra.TensorProduct.lift_tmul (AlgHom.id ℂ (X.ring U)) (AlgHom.id ℂ (X.ring U))
    (fun _ _ => Commute.all _ _) a b

/-- The two double diagonals. -/
theorem diagonal_comp_prodMap_comp_prodAssoc :
    ((diagonal X).comp (prodMap (diagonal X) (Map.id X))).comp (prodAssoc X X X) =
      (diagonal X).comp (prodMap (Map.id X) (diagonal X)) := by
  let l := ((diagonal X).comp (prodMap (diagonal X) (Map.id X))).comp (prodAssoc X X X)
  let r := (diagonal X).comp (prodMap (Map.id X) (diagonal X))
  have h : (fun U => l.app U) = fun U => r.app U := by
    funext U
    refine AlgHom.ext fun f => ?_
    induction f using TensorProduct.induction_on with
    | zero => exact (map_zero (l.app U)).trans (map_zero (r.app U)).symm
    | add f g hf hg =>
      exact (map_add (l.app U) f g).trans
        ((congrArg₂ (· + ·) hf hg).trans (map_add (r.app U) f g).symm)
    | tmul a g =>
      induction g using TensorProduct.induction_on with
      | zero =>
        erw [TensorProduct.tmul_zero]
        exact (map_zero (l.app U)).trans (map_zero (r.app U)).symm
      | add g g' hg hg' =>
        erw [TensorProduct.tmul_add]
        exact (map_add (l.app U) _ _).trans
          ((congrArg₂ (· + ·) hg hg').trans (map_add (r.app U) _ _).symm)
      | tmul b c =>
        change X.ring U at a b c
        show (diagonal X).app U ((prodMap (diagonal X) (Map.id X)).app (U, U)
            ((prodAssoc X X X).app ((U, U), U) (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)))) =
          (diagonal X).app U ((prodMap (Map.id X) (diagonal X)).app (U, U)
            (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)))
        refine ((congrArg ((diagonal X).app U) ((congrArg _
          (prodAssoc_app_tmul X X X ((U, U), U) a b c)).trans
          (prodMap_app_tmul (diagonal X) (Map.id X) (U, U) (a ⊗ₜ[ℂ] b) c))).trans
          (diagonal_app_tmul X U _ _)).trans ?_
        refine Eq.trans ?_ ((congrArg ((diagonal X).app U)
          (prodMap_app_tmul (Map.id X) (diagonal X) (U, U) a (b ⊗ₜ[ℂ] c))).trans
          (diagonal_app_tmul X U _ _)).symm
        show (diagonal X).app U (a ⊗ₜ[ℂ] b) * c = a * (diagonal X).app U (b ⊗ₜ[ℂ] c)
        rw [diagonal_app_tmul, diagonal_app_tmul, mul_assoc]
  show Map.mk _ _ (fun U => l.app U) _ _ =
    Map.mk r.base r.base_monotone (fun U => r.app U) r.natural r.equivariant
  congr 1

end Map

/-- **The derived tensor product is associative**, given that derived pullback along the products
of the diagonal and an identity takes external products to external products. -/
def derivedTensorAssocOfExternal
    (el : derivedExternalProduct (X.prod X) X ⋙ (Functor.whiskeringRight _ _ _).obj
        (derivedPullback (Map.prodMap (Map.diagonal X) (Map.id X))) ≅
      derivedPullback (Map.diagonal X) ⋙ derivedExternalProduct X X ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.id X)))
    (er : derivedExternalProduct X (X.prod X) ⋙ (Functor.whiskeringRight _ _ _).obj
        (derivedPullback (Map.prodMap (Map.id X) (Map.diagonal X))) ≅
      derivedPullback (Map.id X) ⋙ derivedExternalProduct X X ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.diagonal X))) :
    bifunctorComp₁₂ (derivedTensor X) (derivedTensor X) ≅
      bifunctorComp₂₃ (derivedTensor X) (derivedTensor X) :=
  associatorThroughExternal (derivedExternalProduct X X) (derivedExternalProduct (X.prod X) X)
    (derivedExternalProduct X (X.prod X)) (derivedPullback (Map.diagonal X))
    (derivedPullback (Map.prodAssoc X X X))
    (derivedPullback (Map.prodMap (Map.diagonal X) (Map.id X)))
    (derivedPullback (Map.prodMap (Map.id X) (Map.diagonal X)))
    (derivedExternalProductAssoc X X X)
    (el ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        ((Functor.whiskeringLeft _ _ _).mapIso (derivedPullbackIdIso X)) ≪≫
      NatIso.ofComponents (fun A => Functor.leftUnitor _)))
    (er ≪≫ Functor.isoWhiskerRight (derivedPullbackIdIso X) _ ≪≫ Functor.leftUnitor _)
    (Functor.isoWhiskerLeft _ (derivedPullbackCompIso (Map.diagonal X)
        (Map.prodMap (Map.diagonal X) (Map.id X))) ≪≫
      derivedPullbackCompIso _ (Map.prodAssoc X X X) ≪≫
      eqToIso (congrArg derivedPullback (Map.diagonal_comp_prodMap_comp_prodAssoc X)) ≪≫
      (derivedPullbackCompIso (Map.diagonal X)
        (Map.prodMap (Map.id X) (Map.diagonal X))).symm)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
