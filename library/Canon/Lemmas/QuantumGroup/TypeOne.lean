/-
Type 1 modules of the quantum group as sums of weight spaces.
-/
import Canon.QuantumGroup.WeightModule
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Type 1 modules and sums of weight spaces

A module of the quantum group is of type 1 when it is spanned by its weight vectors of integral
weight.  This file restates the condition through the supremum of the weight spaces at the
integral weights, the form in which sums of weight spaces are computed.

## Main results

* `QuantumGroup.isTypeOne_iff_iSup`: a module is of type 1 if and only if the supremum of its
  weight spaces at the integral weights is the whole module.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- A module is of type 1 if and only if the supremum of its weight spaces at the integral
weights, those whose value on each `R.root i` is divisible by `d i`, is the whole module. -/
theorem isTypeOne_iff_iSup :
    IsTypeOne q R V ↔
      (⨆ (wt : Λ →+ ℤ) (_ : ∀ i, (C.d i : ℤ) ∣ wt (R.root i)), weightSpace q R V wt) = ⊤ := by
  have h : {v : V | ∃ wt : Λ →+ ℤ, (∀ i, (C.d i : ℤ) ∣ wt (R.root i)) ∧
      v ∈ weightSpace q R V wt} =
      ⋃ (wt : Λ →+ ℤ) (_ : ∀ i, (C.d i : ℤ) ∣ wt (R.root i)),
        (weightSpace q R V wt : Set V) := by
    ext v
    constructor
    · rintro ⟨wt, hwt, hv⟩
      exact Set.mem_iUnion₂.2 ⟨wt, hwt, hv⟩
    · intro hv
      obtain ⟨wt, hwt, hv⟩ := Set.mem_iUnion₂.1 hv
      exact ⟨wt, hwt, hv⟩
  unfold IsTypeOne
  rw [h, Submodule.span_iUnion₂]
  simp only [Submodule.span_eq]

end QuantumGroup
