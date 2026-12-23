import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Vectors of power series modulo `h`

For vectors with entries in the ring `k⟦X⟧`, `h = X`, the quotient by the multiples of `h` sees the
constant coefficients.
-/

namespace Published3

open PowerSeries

/-- A vector of power series is zero modulo `h` exactly when its constant coefficients are zero. -/
theorem mk_pi_eq_zero_iff {k : Type*} [CommRing k] {n : Type*} (v : n → k⟦X⟧) :
    (Submodule.Quotient.mk v :
        (n → k⟦X⟧) ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ (n → k⟦X⟧))) = 0 ↔
      ∀ j, constantCoeff (v j) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [← X_dvd_iff]
  refine ⟨fun ⟨w, _, hw⟩ j => ⟨w j, congrFun hw.symm j⟩, fun h => ?_⟩
  choose w hw using h
  exact ⟨w, Submodule.mem_top, funext fun j => (hw j).symm⟩

end Published3
