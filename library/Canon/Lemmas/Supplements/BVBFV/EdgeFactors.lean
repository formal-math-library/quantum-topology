/-
One edge between two bulk points, with a form at each of them.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors

/-!
# One edge between two bulk points

The integrand `κ(x₀, x₁) u(x₀) v(x₁)` on configurations of two bulk points, in the form in which
Stokes' theorem for configurations is stated.

## Main definitions

* `Supplements.edgeData P η`: gauge data with propagator `η` and no residual fields.
* `Supplements.edgeFactors κ u v`: the factors of the integrand.
-/

open scoped Manifold
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- Gauge data with the propagator `η` and no residual fields. -/
def edgeData (P : PolarisedManifold n) (η : P.PairForm n) : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := Empty
  deg := Empty.elim
  chi r := r.elim
  chiDual r := r.elim
  eta := η

/-- A form on two bulk points and a form at each of them, as factors. -/
def edgeFactors {P : PolarisedManifold n} {k q p : ℕ} (κ : P.PairForm k)
    (u : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (v : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    List (PointFactor n 2 0 P.M P.N) :=
  [.pair (Sum.inl 0) (Sum.inl 1) k κ, .point (Sum.inl 0) q u, .point (Sum.inl 1) p v]

end Supplements
