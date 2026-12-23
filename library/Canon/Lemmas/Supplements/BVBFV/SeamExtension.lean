/-
Fields continued over the seam of two glued pieces by the kernel of a propagator.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing

/-!
# Continuing a field over the seam

A polarised manifold is glued from two pieces along `S`.  With a kernel `η(x, y)` on pairs of points
of the second piece a field `a` of the first is continued to the form `∫_S η(x, y) a(y)` of `x`, and
with a kernel on the first piece a field `b` of the second to the form `∫_S b(x) η(x, y)` of `y`.  A
kernel which is singular at `x = y` gives a continuation singular at the seam, so only its integrals
against other forms are defined here.

## Main definitions

* `Supplements.extensionIntegralA G η γ a`: the integral of `γ` times the continuation of `a`.
* `Supplements.extensionIntegralB G η b μ`: the integral of the continuation of `b` times `μ`.
-/

open scoped Manifold ContDiff
open BVBFV Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n p q : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The integral over the second piece of `γ` times the continuation of the field `a` of the first:
the integral of `γ(x) η(x, y) a(y)` over `x` in the piece and `y` in the seam.  The sign is that of
moving `η`, of degree `n`, past `γ` and the integral over the seam. -/
def extensionIntegralA (η : P₂.PairForm n)
    (γ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (a : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) : ℝ :=
  (-1) ^ (n * (1 + q)) *
    integral ((𝓡∂ (n + 1)).prod (𝓡 n)) (P₂.orientation.prod G.seamOrientation)
      (wedgeForms (pullback _ (𝓡∂ (n + 1)) Prod.fst γ)
        (wedgeForms
          (pullback _ ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id (P₂.incl ∘ G.seam₂)) η)
          (pullback _ (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁ ∘ Prod.snd) a)))

/-- The integral over the first piece of the continuation of the field `b` of the second times `μ`:
the integral of `b(x) η(x, y) μ(y)` over `x` in the seam and `y` in the piece.  The sign is that of
moving `η`, of degree `n`, past `b`. -/
def extensionIntegralB (η : P₁.PairForm n)
    (b : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (μ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) : ℝ :=
  (-1) ^ (n * q) *
    integral ((𝓡 n).prod (𝓡∂ (n + 1))) (G.seamOrientation.prod P₁.orientation)
      (wedgeForms (pullback _ (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂ ∘ Prod.fst) b)
        (wedgeForms
          (pullback _ ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map (P₁.incl ∘ G.seam₁) id) η)
          (pullback _ (𝓡∂ (n + 1)) Prod.snd μ)))

end Supplements
