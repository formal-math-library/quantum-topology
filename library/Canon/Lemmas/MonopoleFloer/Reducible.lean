/-
Reducible critical points of monopole Floer theory below the blow-up.
-/
import Canon.MonopoleFloer.Perturbation

/-!
# Reducible zeros of the gradient

The critical points on the boundary of the blow-up lie over the zeros `(a, 0)` of the gradient, one
for each eigenvector of the perturbed Dirac operator at `a` up to phase. They are non-degenerate if
`a` is so among the connections, and if the operator has no kernel and simple eigenvalues.

For a torsion class the zeros of the unperturbed gradient form a torus, and a function of the
coordinates of this torus leaves finitely many of them.

## Main definitions

* `MonopoleFloer.reducibleDirac he u q a`: the perturbed Dirac operator at `(a, 0)`.
* `MonopoleFloer.IsReducibleZero he u q a`, `MonopoleFloer.IsMorseZero he u q a`: the zeros `(a, 0)`
  of the gradient, and non-degeneracy among the connections.
* `MonopoleFloer.HasSimpleSpectrum he u q a`: the operator at `(a, 0)` has no kernel and simple
  eigenvalues.
* `MonopoleFloer.coordinatePerturbation e h F`: the gradient of a function of the coordinates on the
  torus of flat connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The Dirac operator of the perturbed functional at the reducible pair `(a, 0)`. -/
def reducibleDirac (a : Y → Fin 3 → ℝ) (φ : Y → ℍ[ℝ]) : Y → ℍ[ℝ] := fun y =>
  diracOperator he u a φ y + deriv (fun s : ℝ => (q (a, s • φ)).2 y) 0

/-- The reducible pair `(a, 0)` is a zero of the gradient. -/
def IsReducibleZero (a : Y → Fin 3 → ℝ) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a ∧ gradient he u q (a, 0) = 0

/-- The reducible zero `(a, 0)` is non-degenerate among the connections: the derivative of the
gradient vanishes only on the tangents to the gauge orbit. -/
def IsMorseZero (a : Y → Fin 3 → ℝ) : Prop :=
  ∀ b : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
    (fieldDerivative (gradient he u q) ![(b, 0)] (a, 0)).1 = 0 →
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ b = fun y k => -2 * frameDeriv e k f y

/-- The Dirac operator at `(a, 0)` has no kernel, and its eigenspaces are complex lines. -/
def HasSimpleSpectrum (a : Y → Fin 3 → ℝ) : Prop :=
  ∀ (μ : ℝ) (φ η : Y → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η →
    φ ≠ 0 → reducibleDirac he u q a φ = μ • φ → reducibleDirac he u q a η = μ • η →
    μ ≠ 0 ∧ ∃ z : ℂ, η = fun y => SeibergWitten.spinorSMul (SeibergWitten.direction he u y) z (φ y)

variable [MeasurableSpace Y] [BorelSpace Y] {n : ℕ} (e)

/-- The coordinates of the connection `a` on the torus of flat connections, for the forms `h i`. -/
def torusCoordinates (h : Fin n → Y → Fin 3 → ℝ) (a : Y → Fin 3 → ℝ) (i : Fin n) : ℝ :=
  -(1 / 2) * ∫ y, ∑ k, a y k * h i y k ∂frameVolume e

/-- The gradient of the function `F` of the coordinates on the torus of flat connections. -/
def coordinatePerturbation (h : Fin n → Y → Fin 3 → ℝ) (F : (Fin n → ℝ) → ℝ) (x : Field Y) :
    Field Y :=
  (fun y k => -2 * ∑ i, fderiv ℝ F (torusCoordinates e h x.1) (Pi.single i 1) * h i y k, 0)

end MonopoleFloer
