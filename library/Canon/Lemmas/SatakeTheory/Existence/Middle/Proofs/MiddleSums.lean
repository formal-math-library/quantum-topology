import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.TensorEdges
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SheafSums

/-!
# Sums of crystals on the chains and of sheaves on the middle spaces

For a connected reductive group on a smooth projective curve the points of the chains and of the
middle spaces move to the outputs by universally left adjointable maps.  So maps out of tuples of
sheaves on them keep sums in each member.

See more: Lurie, *Higher algebra*, Definition 3.1.1.18.

## Main results

* `SatakeTheory.keepsSums_localHeckeSheaves`, `SatakeTheory.keepsSums_middleSheaves`
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands SSet
  LanglandsStatement LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) {Λ : Type w} [Small.{u} Λ]

include hH

/-- **Sums of crystals on the chains** are kept in the members of tuples. -/
theorem keepsSums_localHeckeSheaves
    {E : Λ → ((truncation 2).obj (sheafFamily (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).HomotopyCategory}
    {K : _} {κ : ∀ l, E l ⟶ K}
    (hκ : ∀ l, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) (κ l))
    (hK : IsFiberSum (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) (steps 1) κ) :
    KeepsSums (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) κ :=
  (hasSheafTuples_localHeckeSheaves hH).keepsSums
    (fun f c => hasAdjointablePush_of_reductive hH (ComposableArrows.mk₁ f) c) hκ hK

/-- **Sums of sheaves on the middle spaces** are kept in the members of tuples. -/
theorem keepsSums_middleSheaves
    {E : Λ → ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory}
    {K : _} {κ : ∀ l, E l ⟶ K}
    (hκ : ∀ l, (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
      (κ l))
    (hK : IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1) κ) :
    KeepsSums (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) κ :=
  (hasSheafTuples_middleSheaves hH W).keepsSums
    (fun f c => (hasAdjointablePush_of_reductive hH (ComposableArrows.mk₁ f) c).of_isConstantOver
      rfl rfl (leftFibrations_middleSpace W (leftFibrations_chains hH).1)
      (leftFibrations_toChains k H X W)
      (isConstantOver_middleSpace W (keepsOutput_pushHom (ComposableArrows.mk₁ f) c))) hκ hK

end SatakeTheory
