import Canon.LanglandsStatement.SatakeTorus.Fusion
import Canon.Lemmas.RefinedNotions.SatakeTorus.ExchangeUnique

/-!
# The constraint given by fusion is the exchange of the elements of a convolution

On the Satake category of a torus the commutativity constraint that a curve gives takes `a ⋆ b` to
`b ⋆ a`, and no other isomorphism of `A ⋆ B` with `B ⋆ A` does.

## Main results

* `RefinedNotions.TorusDModule.fusionConstraint_mul`: it takes `a ⋆ b` to `b ⋆ a`.
* `RefinedNotions.TorusDModule.eq_fusionConstraint`: it is the only isomorphism that does.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement
open StatementNotions.SatakeTorus

namespace RefinedNotions.TorusDModule

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
  {A B : TorusDModule k M}

/-- The constraint given by fusion takes `a ⋆ b` to `b ⋆ a`. -/
theorem fusionConstraint_mul {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (h' : IsTwistedClass g' y x z p')
    (a : A.crystal.value R x) (b : B.crystal.value R y) :
    Crystal.valueMap (fusionConstraint X A B).hom.1 R z (((convolution k M).product A B).mul h a b) =
      ((convolution k M).product B A).mul h' b a :=
  (SatakeTorus.exists_products k M).choose_spec.2.2 X h h' a b

/-- **The constraint given by fusion is the only isomorphism that takes `a ⋆ b` to `b ⋆ a`.** -/
theorem eq_fusionConstraint
    {c : letI := convolutionMonoidal k M; A ⊗ B ≅ B ⊗ A}
    (hc : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap c.hom.1 R z (((convolution k M).product A B).mul h a b) =
        ((convolution k M).product B A).mul h' b a) :
    c = fusionConstraint X A B :=
  Iso.ext (SatakeTorus.eq_of_exchange ((convolution k M).product A B)
    ((convolution k M).product B A) hc (fusionConstraint_mul X))

end RefinedNotions.TorusDModule

end
