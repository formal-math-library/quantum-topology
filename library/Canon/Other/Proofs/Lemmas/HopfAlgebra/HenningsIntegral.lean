import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonUnimodular
import Canon.Other.Proofs.QuantumInvariant.Hennings.Integral

/-!
# Integrals that define a Hennings invariant

Over a field a Hennings integral is exactly a left integral that is non-zero at `v` and at `v⁻¹`:
ad-invariance follows. A right integral with this property gives one for the reverse structure.

## Main results

* `Canon.isHenningsIntegral_iff`: the characterisation.
* `Canon.IsRightIntegral.isHenningsIntegral_reverse`: `λ ∘ S` for a right integral `λ`.
-/

open scoped TensorProduct
open HopfAlgebra

namespace Canon

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H}

/-- The Hennings integrals are the left integrals that are non-zero at `v` and at `v⁻¹`. -/
theorem isHenningsIntegral_iff (hv : IsRibbonElement R v) {χ : H →ₗ[k] k} :
    IsHenningsIntegral hv χ ↔
      IsLeftIntegral χ ∧ χ v ≠ 0 ∧ χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0 :=
  ⟨fun h => ⟨h.2.1, h.2.2.1.ne_zero, h.2.2.2.ne_zero⟩,
    fun ⟨hχ, hpos, hneg⟩ =>
      ⟨hv.isAdInvariant hχ hpos hneg, hχ, isUnit_iff_ne_zero.2 hpos, isUnit_iff_ne_zero.2 hneg⟩⟩

/-- For a right integral `λ` with `λ(v) λ(v⁻¹) ≠ 0`, `λ ∘ S` is a Hennings integral of the reverse
structure. -/
theorem IsRightIntegral.isHenningsIntegral_reverse {lam : H →ₗ[k] k} (hlam : IsRightIntegral lam)
    (hv : IsRibbonElement R v) (h : lam v * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0) :
    IsHenningsIntegral hv.reverse (lam ∘ₗ antipode k) := by
  obtain ⟨hpos, hneg⟩ := mul_ne_zero_iff.1 h
  have hinv : ((hv.reverse.isUnit.unit⁻¹ : Hˣ) : H) = v :=
    left_inv_eq_right_inv hv.reverse.isUnit.val_inv_mul hv.isUnit.val_inv_mul
  refine (isHenningsIntegral_iff hv.reverse).2 ⟨hlam.comp_antipode, ?_, ?_⟩
  · rwa [LinearMap.comp_apply, hv.reverse.antipode_eq]
  · rwa [hinv, LinearMap.comp_apply, hv.antipode_eq]

end Canon
