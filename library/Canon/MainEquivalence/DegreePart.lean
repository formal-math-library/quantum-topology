import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.MainEquivalence.BundleDegrees

/-!
# Bundles with given degrees

Let `L` be a subgroup of a split reductive group. The bundles under `L` on a curve with degrees in a
set are a class of points of the stack of these bundles.

## Main definitions

* `HopfAlgebra.CellDatum.degreeSet`: the degrees that satisfy given bounds.
* `HopfAlgebra.CellDatum.degreePart`: the bundles with degrees in a set.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands ClassicalLanglands.BunG TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- The degrees of the bundles with the bounds `θ` for the highest weights and the degrees `d` of
characters, where the bounds in `J` are reached. Here `g` is the genus of the curve. -/
def degreeSet {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ}
    (χ : Fin r → Λ) (g : ℕ) (J : Set b.support) (θ : b.support → ℤ) (d : Fin r → ℤ) :
    Set (Λ →+ ℤ) :=
  {μ | (∀ i ∈ b.support, -(2 * g : ℤ) ≤ μ (D.P.root i)) ∧ (∀ i, μ ((V i).weight 0) ≤ θ i) ∧
    (∀ j ∈ J, μ ((V j).weight 0) = θ j) ∧ ∀ a, μ (χ a) = d a}

variable [IsAlgClosed k] {L F : Type u} [CommRing L] [HopfAlgebra k L]
  [Algebra.FinitePresentation k L] [Field F] [Algebra k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

variable (b) in
/-- The bundles that come from a torsor over the ground field with degrees in `S`. -/
def degreePart (φ : H →ₐc[k] L) (C : TwoChartCover X.hom)
    (ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F) (S : Set (Λ →+ ℤ)) :
    ObjectProperty (BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))) := fun e ↦
  ∃ (W : TwoChartTorsor L C.toTwoChartCurve k) (μ : Λ →+ ℤ), μ ∈ S ∧ D.HasDegrees b φ ψ W μ ∧
    Nonempty (TwoChartTorsor.Hom (Algebra.ofId k e.algebra) W (restriction C e).family)

end HopfAlgebra.CellDatum

end
