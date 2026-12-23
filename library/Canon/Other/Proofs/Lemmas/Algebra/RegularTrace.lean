import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The regular trace of an algebra

The trace of left multiplication on an algebra over a field, which need not be commutative (for a
commutative algebra it is `Algebra.trace`).
-/

namespace Canon

noncomputable section

universe u v

/-- The trace of left multiplication on an algebra. -/
def regularTrace (k : Type u) [Field k] (B : Type v) [Ring B] [Algebra k B] : B →ₗ[k] k :=
  LinearMap.trace k B ∘ₗ (Algebra.lmul k B).toLinearMap

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem regularTrace_apply (x : A) :
    regularTrace K A x = LinearMap.trace K A (Algebra.lmul K A x) :=
  rfl

theorem regularTrace_comm (x y : A) : regularTrace K A (x * y) = regularTrace K A (y * x) := by
  simp only [regularTrace_apply, map_mul]
  exact LinearMap.trace_mul_comm K _ _

end

end Canon
