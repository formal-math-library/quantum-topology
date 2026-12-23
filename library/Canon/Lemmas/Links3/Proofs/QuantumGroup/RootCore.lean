/-
The quantum group over series in a square root and its core.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Core

/-!
# The quantum group `U_√h` and the submodule `X_h`

Some proofs about the universal invariant use the quantum group over power series in `√h` and its
core subalgebra under names of their own. They are the official ones.

## Main results

* `Published3.Links.RootCore.exists_algEquiv`: the quantum group `U_√h`.
* `Published3.Links.RootCore.toSubmodule_coreSubalgebra`: the submodule `X_h`.
-/

open PowerSeries QuantumGroup

namespace Published3.Links.RootCore

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] (C : CartanDatum I)

/-- **The quantum group `U_√h`.** The algebra of the proofs is isomorphic to the official one by an
isomorphism that takes the generators to the generators. -/
theorem exists_algEquiv : ∃ e : Bridge.UhFormal.U k C ≃ₐ[k⟦X⟧] UhSqrt k C,
    (∀ i, e (UhB.E k C (UhSqrt.parameter k) i) = UhB.E k C (UhSqrt.parameter k) i) ∧
    (∀ i, e (UhB.F k C (UhSqrt.parameter k) i) = UhB.F k C (UhSqrt.parameter k) i) ∧
    ∀ i, e (UhB.H k C (UhSqrt.parameter k) i) = UhB.H k C (UhSqrt.parameter k) i :=
  ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable {C} [CharZero k] [Fintype I] [DecidableEq I] {w : List I}

/-- **The submodule `X_h`.** The core subalgebra of the proofs has the elements of the official
submodule `X_h`. -/
theorem toSubmodule_coreSubalgebra (h : Canon.FormalQuantumGroup.IsStandardData C.toOther
    (Bridge.UhFormal.scaling k C) w) :
    Subalgebra.toSubmodule (Bridge.UhFormal.coreSubalgebra h) = UhSqrt.coreSubmodule k C w :=
  (Bridge.UhFormal.coreSubmodule_eq h).symm

end Published3.Links.RootCore
