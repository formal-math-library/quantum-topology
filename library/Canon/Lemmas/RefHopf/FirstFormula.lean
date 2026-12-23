/-
The first formula for the indicators of a semisimple Hopf algebra in characteristic zero.
-/
import Canon.Lemmas.Hopf.IndicatorCyclic
import Canon.Lemmas.Hopf.InvolutorySemisimple
import Canon.Lemmas.RefHopf.FiniteDimensional
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic

/-!
# The first formula for indicators

Let `H` be a semisimple Hopf algebra over an algebraically closed field of characteristic zero.
No finite dimension is assumed: it follows from semisimplicity.

* `Hopf.comm_comul_normalizedIntegral_of_isSemisimpleRing`: the coproduct of the normalised
  integral is symmetric.
* `Hopf.frobeniusSchurIndicator_eq_trace_restrict`: the `m`-th indicator of `V` is the trace of
  the cyclic shift on the invariants of `V^{⊗m}`.
-/

open Coalgebra
open scoped TensorProduct

namespace Hopf

variable {k H : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [IsSemisimpleRing H]

variable (k H) in
/-- The coproduct of the normalised integral of a semisimple Hopf algebra in characteristic zero
is symmetric. -/
theorem comm_comul_normalizedIntegral_of_isSemisimpleRing :
    TensorProduct.comm k H H (comul (normalizedIntegral k H)) =
      comul (normalizedIntegral k H) := by
  have := finiteDimensional_of_isSemisimpleRing k H
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra k H)
  exact comm_comul_eq_of_isLeftIntegral (isInvolutory_of_isSemisimpleRing k H)
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (isLeftIntegral_normalizedIntegral k H)
    (counit_normalizedIntegral k H)

/-- The shift `v₁ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁` maps the invariants of `V^{⊗m}` to themselves,
and its trace there is the `m`-th Frobenius–Schur indicator of `V`. -/
theorem frobeniusSchurIndicator_eq_trace_restrict {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V) {m : ℕ} (hm : 1 ≤ m)
    (α : Module.End k (⨂[k]^m V))
    (hα : ∀ f : Fin m → V, α (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun i => f (finRotate m i)))
    (W : Submodule k (⨂[k]^m V))
    (hW : ∀ x, x ∈ W ↔ ∀ h, tensorPowerRep ρ m h x = counit (R := k) h • x) :
    ∃ h : ∀ x ∈ W, α x ∈ W,
      frobeniusSchurIndicator m ρ = LinearMap.trace k W (α.restrict h) := by
  obtain ⟨h, e⟩ := cyclicShift_mem_and_trace_restrict_eq ρ
    (isLeftIntegral_normalizedIntegral k H) (counit_normalizedIntegral k H)
    (comm_comul_normalizedIntegral_of_isSemisimpleRing k H) hm α hα W hW
  exact ⟨h, e.symm⟩

end Hopf
