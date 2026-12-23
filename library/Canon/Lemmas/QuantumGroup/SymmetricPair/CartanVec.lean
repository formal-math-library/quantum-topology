/-
The element of the Cartan subalgebra of an element of the root lattice.
-/
import Canon.Lemmas.Gauge.Serre
import Canon.QuantumGroup.CartanDatum

/-!
# The Cartan element of an element of the root lattice

* `QuantumGroup.CartanDatum.cartanVec`: `β ↦ ∑ β_j d_j h_j`, the map given by the invariant form.
-/

noncomputable section

open Finsupp

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] [Fintype I] {C : CartanDatum I}

variable (C) in
/-- The element of the Cartan subalgebra of a root under the invariant form, `α_i ↦ d_i h_i`. -/
def cartanVec (β : I →₀ ℤ) : Matrix.ToLieAlgebra ℂ C.cartan :=
  ∑ j, ((β j : ℂ) * (C.d j : ℂ)) • CartanMatrix.serreH C.cartan j

variable (C) in
/-- `α_i ↦ d_i h_i`. -/
theorem cartanVec_single (i : I) :
    C.cartanVec (single i 1) = (C.d i : ℂ) • CartanMatrix.serreH C.cartan i := by
  rw [cartanVec, Finset.sum_eq_single i (fun b _ hb => by simp [single_eq_of_ne hb]) (by simp)]
  simp

variable (C) in
/-- The element of an opposite. -/
theorem cartanVec_neg (β : I →₀ ℤ) : C.cartanVec (-β) = -C.cartanVec β := by
  simp [cartanVec, neg_mul, neg_smul, Finset.sum_neg_distrib]

variable (C) in
/-- The Cartan element is additive. -/
theorem cartanVec_add (β γ : I →₀ ℤ) :
    C.cartanVec (β + γ) = C.cartanVec β + C.cartanVec γ := by
  simp [cartanVec, add_mul, add_smul, Finset.sum_add_distrib]

end QuantumGroup.CartanDatum

end
