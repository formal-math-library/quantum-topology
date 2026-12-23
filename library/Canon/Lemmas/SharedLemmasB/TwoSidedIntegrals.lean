import Canon.FurtherTheory.TwoSidedIntegral
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic

/-!
# Two-sided integrals of a semisimple bialgebra

A two-sided integral `FurtherTheory.IsTwoSidedIntegral` has no prescribed counit, while
`Hopf.normalizedIntegral` is the one of counit `1` of a bialgebra that is semisimple as a ring. The
two-sided integrals of such a bialgebra are the multiples of the normalised one.
-/

open Coalgebra FurtherTheory Hopf

namespace SharedLemmasB

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]

/-- **The two-sided integrals are the multiples of the normalised integral**, and the factor is the
counit. -/
theorem isTwoSidedIntegral_iff {Λ : H} :
    IsTwoSidedIntegral k Λ ↔ Λ = counit (R := k) Λ • normalizedIntegral k H := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.2 (normalizedIntegral k H)
    rw [counit_normalizedIntegral, one_smul] at h1
    exact h1.symm.trans (isLeftIntegral_normalizedIntegral k H Λ)
  · rw [h]
    exact ⟨fun x => by rw [mul_smul_comm, isLeftIntegral_normalizedIntegral k H x, smul_comm],
      fun x => by rw [smul_mul_assoc, isRightIntegral_normalizedIntegral k H x, smul_comm]⟩

/-- The normalised integral is the two-sided integral of counit `1`. -/
theorem isTwoSidedIntegral_and_counit_iff {Λ : H} :
    IsTwoSidedIntegral k Λ ∧ counit (R := k) Λ = 1 ↔ Λ = normalizedIntegral k H := by
  refine ⟨fun ⟨h, h1⟩ => by rw [isTwoSidedIntegral_iff.1 h, h1, one_smul], ?_⟩
  rintro rfl
  exact ⟨⟨isLeftIntegral_normalizedIntegral k H, isRightIntegral_normalizedIntegral k H⟩,
    counit_normalizedIntegral k H⟩

end SharedLemmasB
