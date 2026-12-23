import Canon.Lemmas.RefinedNotions.SatakeTorus.FusionExchange
import Canon.Lemmas.RefinedNotions.SatakeTorus.FusionSections

/-!
# The commutativity constraint on the sections of the fusion product

The commutativity constraint of two equivariant D-modules on the affine Grassmannian of a torus is
the exchange of the factors of their fusion product, restricted to the pairs of equal points of the
curve.

## Main results

* `RefinedNotions.TorusDModule.map_fusionConstraint_fusionValue`: the constraint on sections.
* `RefinedNotions.TorusDModule.eq_fusionConstraint_of_fusionValue`: it is the only isomorphism with
  this effect over equal points.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory LanglandsStatement
open StatementNotions.SatakeTorus TopologicalSpace

namespace RefinedNotions.TorusDModule

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]

/-- **On cohomology the constraint is the exchange of the factors** of `H^*(A) ⊗ H^*(B)`. -/
theorem map_fusionConstraint_comp_pairToCohomology (A B : TorusDModule k M) :
    ((deRhamCohomology k M).map (fusionConstraint X A B).hom).hom ∘ₗ
        pairToCohomology ((convolution k M).product A B) =
      pairToCohomology ((convolution k M).product B A) ∘ₗ exchangeFactors _ _ :=
  map_comp_pairToCohomology _ _ (fusionConstraint_mul X)

variable {X} {A B : TorusDModule k M}

/-- **The constraint takes the value of a section of the fusion product** of `A` and `B` to that of
the section with exchanged factors of the fusion product of `B` and `A`. -/
theorem map_fusionConstraint_fusionValue {V : Opens (PairPoint M X)}
    (s : (fusionProduct X (stalkFamily A) (stalkFamily B)).obj.obj
      (op ((Opens.map (exchangePoints M X)).obj V))) (y : (Opens.map (exchangePoints M X)).obj V) :
    ((deRhamCohomology k M).map (fusionConstraint X A B).hom).hom
        (pairToCohomology ((convolution k M).product A B) (fusionValue s y)) =
      pairToCohomology ((convolution k M).product B A)
        (fusionValue ((fusionProductExchange X _ _).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩) :=
  map_fusionValue _ _ (fusionConstraint_mul X) s y

/-- **It is the only isomorphism with this effect over the pairs of equal points** of the curve. -/
theorem eq_fusionConstraint_of_fusionValue {φ : letI := convolutionMonoidal k M; A ⊗ B ≅ B ⊗ A}
    (h : ∀ (V : Opens (PairPoint M X))
      (s : (fusionProduct X (stalkFamily A) (stalkFamily B)).obj.obj
        (op ((Opens.map (exchangePoints M X)).obj V))) (y : (Opens.map (exchangePoints M X)).obj V),
      y.1.coordinate false = y.1.coordinate true →
        ((deRhamCohomology k M).map φ.hom).hom
            (pairToCohomology ((convolution k M).product A B) (fusionValue s y)) =
          pairToCohomology ((convolution k M).product B A) (fusionValue
            ((fusionProductExchange X _ _).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩)) :
    φ = fusionConstraint X A B :=
  Iso.ext (eq_of_map_fusionValue X ((convolution k M).product A B) fun s y hy =>
    (h ⊤ s y hy).trans (map_fusionConstraint_fusionValue (V := ⊤) s y).symm)

end RefinedNotions.TorusDModule

end
