/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.LeftClosure
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.Traces

/-!
# The traces of a planar algebra do not depend on the tangles

## Main results

* `PlanarAlgebraB.Presentation.traces_toFun`: the four traces of an element are read from any
  combination of tangles that presents it.
-/

universe u v w

namespace PlanarAlgebraB.Presentation

variable {L : ℕ → Type u} {K : Type w} {P : ℕ → Type v} [Field K] [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **The traces `PlanarAlgebraB.Presentation.traces` of an element are the values of its closures,
whatever combination `y` of tangles presents it**: the left trace is the partition function of the
closure of `y` around the left, the right trace and `Tr` that of the closure around the right, and
the normalised trace is `Tr` over the `k`-th power of the loop parameter. -/
theorem traces_toFun (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) :
    Φ.traces k (Φ.toFun k y) =
      (Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y),
        Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k) y),
        Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k) y),
        (Φ.loopParameter false)⁻¹ ^ k *
          Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k) y)) :=
  Prod.ext (Φ.partitionFunction_closureLeft_congr k (Function.surjInv_eq (Φ.surjective k) _))
    (Prod.ext (Φ.rightTrace_toFun k y)
      (Prod.ext (Φ.rightTrace_toFun k y) (Φ.normalizedTrace_toFun k y)))

end PlanarAlgebraB.Presentation
