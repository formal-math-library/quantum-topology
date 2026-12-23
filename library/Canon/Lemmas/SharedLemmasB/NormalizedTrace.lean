import Canon.Lemmas.PlanarAlgebra.RightTrace
import Canon.Lemmas.PlanarAlgebra.TraceBasics

/-!
# The normalised trace of a planar algebra: the two definitions agree

The normalised trace of a planar algebra is defined twice: by
`PlanarAlgebraB.Presentation.normalizedTrace`, which divides the right trace by a power of the loop
parameter, and, as a linear map, by `PlanarAlgebraB.Presentation.IsPlanar.traceLinear`, which
closes the strings by `TangleB.closure`. The two agree at every element:
`SharedLemmasB.NormalizedTrace.traceLinear_apply`.
-/

universe u v w

open PlanarAlgebraB

namespace SharedLemmasB.NormalizedTrace

variable {L : ℕ → Type u} {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- The linear normalised trace of a planar algebra takes the values of its normalised trace. -/
theorem traceLinear_apply (hΦ : Φ.IsPlanar) (k : ℕ) (x : P k) :
    Presentation.IsPlanar.traceLinear hΦ k x = Φ.normalizedTrace k x :=
  (Φ.normalizedTrace_eq_trace k x).symm

end SharedLemmasB.NormalizedTrace
