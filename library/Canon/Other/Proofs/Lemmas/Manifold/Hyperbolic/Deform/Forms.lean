import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Sl2
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Orientation
import Canon.Other.Proofs.Manifold.Hyperbolic.Volume
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Forms on hyperbolic space with values in the Lie algebra

In the coordinates of the upper half-space the flat bundle of the Lie algebra is trivial, so a
form with values in it is a function of the point and the tangent vectors. The hyperbolic norm of
such a form reads the value in the frame that a translation and a dilation carry from the base
point.

## Main results

* `Canon.EquivariantForm.IsEquivariant`
* `Canon.EquivariantForm.IsWeakPrimitive`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped MatrixGroups ContDiff

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- Coordinates of the upper half-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Forms of degree `q` with values in the Lie algebra. -/
abbrev Form (q : ℕ) : Type := Space → Space [⋀^Fin q]→L[ℝ] Sl2

/-- The upper half-space in coordinates. -/
def upperHalf : Set Space := {v | 0 < v 2}

/-- An isometry in the coordinates of the upper half-space. -/
def chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) : Space :=
  (γ (euclideanChart.symm v)).toEuclidean

/-- The form `α` turns the isometries of `Γ` into their action on the Lie algebra. -/
def IsEquivariant (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) {q : ℕ} (α : Form q) :
    Prop :=
  ∀ (γ : Γ), ∀ v ∈ upperHalf, ∀ u : Fin q → Space,
    α (chartMap γ.1 v) (fun j => fderiv ℝ (chartMap γ.1) v (u j)) = Sl2.adjoint γ.1 (α v u)

/-- The squared norm of an element of the Lie algebra at the base point, the trace of `X Xᴴ`. -/
def fibreNormSq (X : Sl2) : ℝ := 2 * ‖X 0‖ ^ 2 + ‖X 1‖ ^ 2 + ‖X 2‖ ^ 2

/-- The isometry that takes a point to the base point by a translation and a dilation. -/
def toBasePoint (v : Space) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  if hv : 0 < v 2 then
    toIsometryEquiv (dilationMatrix
      (Units.mk0 ((Real.sqrt (v 2))⁻¹ : ℂ)
        (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv).ne'))) *
      translationMatrix (-⟨v 0, v 1⟩))
  else 1

/-- The squared hyperbolic norm of a form at a point, summed over an orthonormal frame. -/
def normSq {q : ℕ} (α : Form q) (v : Space) : ℝ :=
  ∑ s : Fin q → Fin 3, fibreNormSq (Sl2.adjoint (toBasePoint v)
    (α v fun j => v 2 • EuclideanSpace.single (s j) 1))

/-- The form is equivariant, square integrable on a fundamental domain of `Γ`, and measurable. -/
structure IsSquareIntegrable (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) {q : ℕ}
    (α : Form q) : Prop where
  isEquivariant : IsEquivariant Γ α
  aestronglyMeasurable : ∀ u : Fin q → Space,
    AEStronglyMeasurable (fun v => α v u) (volume.restrict upperHalf)
  exists_lintegral_lt_top : ∃ Ω : Set UpperHalfSpace3,
    IsFundamentalDomain Γ Ω hyperbolicMeasure ∧
      ∫⁻ p in Ω, ENNReal.ofReal (normSq α p.toEuclidean) ∂hyperbolicMeasure < ⊤

/-- In the weak sense `d η = α` on the open set `U`. -/
def IsWeakPrimitive {q : ℕ} (U : Set Space) (α : Form (q + 1)) (η : Form q) : Prop :=
  (∀ u : Fin q → Space, LocallyIntegrableOn (fun v => η v u) U) ∧
    ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ u : Fin (q + 1) → Space, ∫ v, φ v • α v u =
        -∑ j : Fin (q + 1), (-1 : ℝ) ^ (j : ℕ) •
          ∫ v, (fderiv ℝ φ v (u j)) • η v (u ∘ j.succAbove)

end Canon.EquivariantForm

end
