/-
The de-equivariantization along a braided tensor functor and its central functor.
-/
import Canon.TensorCat.Gauging.DeEquivariantization
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage

/-!
# De-equivariantizations through central functors

The braided crossed structure on the modules over the algebra of a central functor is the one of
the de-equivariantization, for the central functor of a braided tensor functor `ι` from the
representations of a group.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj

universe v w u

namespace TensorCat.Gauging

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  {ι : Rep.FinDim k G ⥤ D} [ι.Braided]

attribute [local instance] braidedViaCenter

/-- A module has degree `g` exactly when it is twisted by the translation by `g⁻¹`. -/
theorem deEquivComponent_iff_isTwisted
    (hι : IsTensorFunctor k ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D)) (g : G)
    (M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X) :
    deEquivComponent _ (hι := hι) g M ↔
      IsTwisted (translationEnd (centralFunctorOfBraided ι) g)
        ((centralFunctorOfBraided ι).regularRightAction M) :=
  (isTwisted_regularRightAction_iff (centralFunctorOfBraided_regularBraiding ι)
    (translationEnd (centralFunctorOfBraided ι) g) M).symm

/-- The braided crossed structure on the modules over the algebra of the central functor of `ι` is
the one of the de-equivariantization. -/
theorem IsModuleCrossed.isDeEquivariantization [IsIdempotentComplete D] [MonoidalPreadditive D]
    [MonoidalLinear k D]
    (hι : IsTensorFunctor k ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D))
    {S : @BraidedGCrossed k _ G _ (Mod D (centralFunctorOfBraided ι).regularAlgebra.X) _ _ _
      (centralFunctorOfBraided ι).tensorCategory}
    (hS : IsModuleCrossed (centralFunctorOfBraided ι) S) :
    IsDeEquivariantization _ (hι := hι) S where
  action_eq := hS.action_eq
  component_iff g M :=
    (hS.component_iff g M).trans (deEquivComponent_iff_isTwisted hι g M).symm
  braiding_eq := hS.braiding_eq

end TensorCat.Gauging

end
