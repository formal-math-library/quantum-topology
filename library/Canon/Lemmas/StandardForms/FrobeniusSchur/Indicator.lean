/-
The second indicator over an algebraically closed field, given an involutive antipode.
-/
import Canon.Hopf.Dual
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.FrobeniusSchurTwo
import Canon.Lemmas.Hopf.InvolutorySemisimple
import Canon.Lemmas.Hopf.SweedlerPeriod
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic

/-!
# The second indicator of an involutory semisimple Hopf algebra

For a semisimple Hopf algebra of finite dimension with involutive antipode and dimension non-zero
in the field, `Hopf.trace_mul'_comul_cases` applies to the normalised integral. The dimension is
non-zero when the dual algebra is semisimple as well.

## Main results

* `StandardForms.FrobeniusSchur.trace_antipode_sq_ne_zero`: semisimple and cosemisimple give
  `tr S² ≠ 0`.
* `StandardForms.FrobeniusSchur.finrank_ne_zero`: with an involutive antipode the dimension is
  non-zero in the field.
* `StandardForms.FrobeniusSchur.indicator_two_cases`: the values of the second indicator and what
  they say about invariant forms.
-/

open Coalgebra HopfAlgebra

namespace StandardForms.FrobeniusSchur

variable {k : Type*} {H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- When `H` and its dual algebra are semisimple the trace of the squared antipode is non-zero. -/
theorem trace_antipode_sq_ne_zero [IsSemisimpleRing H] (hD : IsSemisimpleRing (Hopf.Dual k H)) :
    LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0 := by
  let ε : Hopf.Dual k H →ₐ[k] k :=
    AlgHom.ofLinearMap (Hopf.Dual.counit k H) (Hopf.Dual.counit_one k H)
      (Hopf.Dual.counit_mul k H)
  obtain ⟨Φ, hΦ, h1⟩ := Hopf.exists_left_integral_of_isSemisimpleRing ε
  refine Hopf.trace_antipode_sq_ne_zero_iff.2
    ⟨inferInstance, Φ.ofConv, (Hopf.isLeftIntegralOn_iff_convMul _).2 fun ψ => ?_, h1⟩
  exact hΦ (WithConv.toConv ψ)

/-- With an involutive antipode and semisimple dual algebra, the dimension of a semisimple Hopf
algebra is non-zero in the field. -/
theorem finrank_ne_zero [IsSemisimpleRing H] (hS : Hopf.IsInvolutory k H)
    (hD : IsSemisimpleRing (Hopf.Dual k H)) : (Module.finrank k H : k) ≠ 0 := by
  have h := trace_antipode_sq_ne_zero (k := k) (H := H) hD
  rwa [Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.trace_id] at h

/-- For an involutive antipode and a dimension that is non-zero in an algebraically closed field,
the second indicator of an irreducible representation is `0`, `1` or `-1`; it is non-zero exactly
for a self-dual one, and its sign is the symmetry of the invariant form. -/
theorem indicator_two_cases [IsAlgClosed k] [IsSemisimpleRing H] (hS : Hopf.IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : H →ₐ[k] Module.End k V) (hρ : Hopf.IsIrreducibleRep ρ) :
    FiniteDimensional k V ∧
      (Hopf.frobeniusSchurIndicator 2 ρ = 0 ∨ Hopf.frobeniusSchurIndicator 2 ρ = 1 ∨
        Hopf.frobeniusSchurIndicator 2 ρ = -1) ∧
      (Hopf.frobeniusSchurIndicator 2 ρ ≠ 0 ↔
        ∃ e : V ≃ₗ[k] Module.Dual k V, Hopf.IsRepHom ρ (Hopf.dualRep ρ) e.toLinearMap) ∧
      (Hopf.frobeniusSchurIndicator 2 ρ = 1 ↔
        ∃ b : LinearMap.BilinForm k V,
          b.Nondegenerate ∧ Hopf.IsInvariantForm ρ b ∧ ∀ x y, b y x = b x y) ∧
      (Hopf.frobeniusSchurIndicator 2 ρ = -1 ↔
        ∃ b : LinearMap.BilinForm k V,
          b.Nondegenerate ∧ Hopf.IsInvariantForm ρ b ∧ ∀ x y, b y x = -b x y) := by
  have hV : FiniteDimensional k V := hρ.finiteDimensional
  have hr := Hopf.isRightIntegral_normalizedIntegral k H
  have h1 := Hopf.counit_normalizedIntegral k H
  have hc := Hopf.comm_comul_eq_of_isLeftIntegral hS hd
    (Hopf.isLeftIntegral_normalizedIntegral k H) h1
  refine ⟨hV, ?_⟩
  rw [Hopf.frobeniusSchurIndicator, Hopf.sweedlerPower, Hopf.convPow_id_two_apply]
  obtain ⟨hmem, hneg⟩ := Hopf.trace_mul'_comul_mem_and_eq_neg_one_iff hρ hr h1 hc
  refine ⟨hmem, ?_, ?_, ?_⟩
  · rw [ne_eq, Hopf.trace_mul'_comul_eq_zero_iff hρ hr h1 hc, not_not]
  · rw [Hopf.trace_mul'_comul_eq_one_iff hρ hr h1 hc]
    exact exists_congr fun b =>
      ⟨fun ⟨hn, hs, hi⟩ => ⟨hn, hi, fun x y => hs y x⟩,
        fun ⟨hn, hi, hs⟩ => ⟨hn, fun x y => hs y x, hi⟩⟩
  · rw [hneg]
    refine exists_congr fun b => ⟨fun ⟨_, hi, hn, hs⟩ => ⟨hn, hi, hs⟩,
      fun ⟨hn, hi, hs⟩ => ⟨?_, hi, hn, hs⟩⟩
    rintro rfl
    have := hρ.1
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hn.1 v fun w => rfl)

end StandardForms.FrobeniusSchur
