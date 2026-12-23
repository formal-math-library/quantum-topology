/-
The hypotheses on two kernels at a corner of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.FaceKernel

/-!
# Kernels at a corner

At the corner of a seam the cross propagator is the composite of two kernels over the seam.  They
have polar extensions near a seam point, at radius zero they are forms up to the face on common
motions and a horizontal shear which does not see heights, and a cut-off of the seam is given.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.IsCornerModel`: these hypotheses.

This file contains auxiliary definitions only.
-/

open Metric
open scoped NNReal

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The kernels at a corner**: two kernels in coordinates at the seam with polar extensions, at
radius zero forms up to the face on common motions and a horizontal shear which does not see
heights, and a cut-off of the seam. -/
structure IsCornerModel (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (k k' : SeamPair n → SeamPair n [⋀^Fin n]→L[ℝ] ℝ)
    (Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ)
    (F F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) →
      (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] X)
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) : Prop where
  pos : 0 < ε
  polar : ∃ L, IsPolarKernel Φ ε z₀ L
  polar' : ∃ L, IsPolarKernel Ψ ε z₀ L
  law : HasPolarLaw k Φ ε z₀
  law' : HasPolarLaw k' Ψ ε z₀
  face : ∀ b ∈ closedBall z₀ (ε / 4), IsFaceKernel (F b)
  face' : ∀ b ∈ closedBall z₀ (ε / 4), IsFaceKernel (F' b)
  flat : ∀ b ∈ closedBall z₀ (ε / 4), HasFlatPart Φ (F b) (π b) (Γ b) b
  flat' : ∀ b ∈ closedBall z₀ (ε / 4), HasFlatPart Ψ (F' b) (π b) (Γ b) b
  horizontal_shear : ∀ b θ a, Γ b θ a 0 = 0
  shear_eq : ∀ b θ a, Γ b θ a = Γ b (seamInclusion (horizontal θ)) a
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K χ
  support : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0

end QuantisationTheory.BVBFV.CrossPropagator

end
