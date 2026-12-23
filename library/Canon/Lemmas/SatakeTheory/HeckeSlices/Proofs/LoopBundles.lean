/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedSlice
import Canon.Lemmas.SatakeTheory.PairAtlas.PointedCover

/-!
# Bundles changed by loops

A bundle with a frame on the formal disc at a point is changed there by a loop. If the bundle is
given by a transition on two charts, then its changes by loops in the coordinate are given by the
products of the transition and the loops.

## Main definitions

* `SatakeTheory.HeckeSlices.IsLoopBundle`: the bundle changed by a loop.
* `SatakeTheory.HeckeSlices.HasTransition`: frames of the bundle with a given transition.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open AlgebraicGeometry.SchemeTorsor LanglandsStatement ClassicalLanglands
open AlgebraicGeometry.SplitTorus

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : specOver (.of k k) ⟶ X}

/-- The bundle `b` is obtained from the bundle with the frame `σ` by the loop `g` at `x`. -/
def IsLoopBundle {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
    {hs : IsCoordinate X.hom s} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
    {E₁ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k k))} (σ : DiscFrame hV hs hx E₁)
    (b : BunPoint X (hopfGroup k H)) (g : LoopGroup k H b.algebra) : Prop :=
  ∃ M : Modification b.algebra (oneTuple x) E₁, M.source = b.torsor ∧
    modificationClass σ M = loopTorsorClass k H b.algebra g

/-- The frame `σ` belongs to the bundle with the transition `γ` on two charts: a bundle with the
transition `γ h(s)` is its change by the loop `h(t)`. -/
def HasTransition (D : PointedCover x)
    {E₁ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k k))}
    (σ : DiscFrame D.isAffineOpen₁ D.isCoordinate D.le_preimage E₁) (γ : Points k H D.R) : Prop :=
  ∀ (A : CommAlgCat.{u} k) (h : Points k H (LaurentPolynomial A))
    (φ : LaurentPolynomial A →ₐ[k] D.R ⊗[k] A) (_ : ∀ a, φ (LaurentPolynomial.C a) = 1 ⊗ₜ a)
    (_ : φ (LaurentPolynomial.T 1) = D.a₁ D.coordinate ⊗ₜ 1)
    (ψ : LaurentPolynomial A →ₐ[k] LaurentSeries A)
    (_ : ∀ a, ψ (LaurentPolynomial.C a) = HahnSeries.C a)
    (_ : ψ (LaurentPolynomial.T 1) = HahnSeries.single 1 1)
    (E : SchemeTorsor (hopfGroup k H) (X ⊗ affineBase A))
    (e₀ : affineBase ((chartFunctor D.R₀).obj A) ⟶ E.tot)
    (e₁ : affineBase ((chartFunctor D.R₁).obj A) ⟶ E.tot),
    e₀ ≫ E.proj = chartIncl (chartι D.isAffineOpen₀) A →
    e₁ ≫ E.proj = chartIncl (chartι D.isAffineOpen₁) A →
    affineMap ((chartMap D.a₁).app A) ≫ e₁ = lift (affineMap ((chartMap D.a₀).app A) ≫ e₀)
      (algHomEquivSpec (pointHom (pointsMap k H Algebra.TensorProduct.includeLeft γ *
        pointsMap k H φ h))) ≫ E.act →
    IsLoopBundle σ ⟨A, E⟩ (pointsMap k H ψ h)

end SatakeTheory.HeckeSlices
