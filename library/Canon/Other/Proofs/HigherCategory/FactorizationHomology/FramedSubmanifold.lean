import Canon.Other.Proofs.HigherCategory.Bordism.SmoothFamily
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Framed submanifolds of a vector space

A framed `n`-manifold, possibly non-compact and without boundary, is recorded as an
`n`-dimensional smooth submanifold of a finite-dimensional real vector space together with a
continuous basis of its tangent spaces.
-/

open Set

namespace Canon

/-- A framed `n`-manifold: a smooth `n`-dimensional submanifold of a finite-dimensional real
vector space `E`, with a continuously varying basis of its tangent spaces.


-/
structure FramedSubmanifold (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The points of the manifold. -/
  carrier : Set E
  /-- It is an `n`-dimensional smooth submanifold. -/
  isSubmanifold : Bordism.IsFibrewiseSubmanifold n (carrier ×ˢ (univ : Set PUnit.{1}))
  /-- The vectors of the framing. -/
  vec : carrier → Fin n → E
  continuous_vec : Continuous vec
  linearIndependent : ∀ p, LinearIndependent ℝ (vec p)
  span_eq : ∀ p : carrier,
    Submodule.span ℝ (range (vec p)) = Submodule.span ℝ (tangentConeAt ℝ carrier p.1)

end Canon
