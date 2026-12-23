import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Other.Proofs.QuantumInvariant.Hennings.Integral
import Canon.Published3.Hennings.Integral

/-!
# Hennings integrals

The functionals that the proofs use for the Hennings invariant of a ribbon Hopf algebra are the
official Hennings integrals.
-/

open scoped TensorProduct

namespace Published3.Links.HenningsIntegral

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- **Hennings integrals.** For a ribbon element the Hennings integrals of the proofs are the
official ones. -/
theorem isHenningsIntegral_iff (hv : Canon.IsRibbonElement R v) (χ : H →ₗ[k] k) :
    Canon.IsHenningsIntegral hv χ ↔ IsHenningsIntegral k v χ := by
  have e : Ring.inverse v = ((hv.isUnit.unit⁻¹ : Hˣ) : H) :=
    Ring.inverse_unit hv.isUnit.unit
  refine ⟨fun ⟨ha, hi, h, h'⟩ => ⟨⟨hi, (Hopf.map_adjoint_eq_counit_smul_iff χ).1 ha⟩, h, e ▸ h'⟩,
    fun h => ⟨(Hopf.map_adjoint_eq_counit_smul_iff χ).2 h.apply_mul, h.integral, h.isUnit_apply,
      e ▸ h.isUnit_apply_inverse⟩⟩

end Published3.Links.HenningsIntegral
