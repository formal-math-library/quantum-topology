import Canon.Lemmas.FurtherNotions.ConformalNets.TypeOneCommutant
import Canon.Lemmas.VonNeumann.MinimalProjection

/-!
# Factors of type I are the factors with a minimal projection

A factor that is isomorphic to the algebra of all bounded operators on some Hilbert space has a
minimal projection, the projection onto a line, and conversely.

## Main results

* `VonNeumannAlgebra.isTypeI_iff_exists_minimalProjection`.
-/

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra on a nonzero Hilbert space is a factor of type I exactly when it is a
factor and has a minimal projection. -/
theorem isTypeI_iff_exists_minimalProjection [Nontrivial H] (M : VonNeumannAlgebra H) :
    M.IsTypeI ↔ M.IsFactor ∧ ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧
      ∀ g ∈ M, IsStarProjection g → f * g = g → g = 0 ∨ g = f := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hM, f, hf, hp, h0, hmin⟩ => ?_⟩
  · obtain ⟨e, he0, hes, hee, he⟩ := FurtherNotions.ConformalNets.exists_minimal_of_isTypeI h
    refine ⟨e, e.2, ⟨congrArg Subtype.val hee, congrArg Subtype.val hes⟩,
      fun h => he0 (Subtype.ext h), fun g hg hp hfg => ?_⟩
    obtain ⟨c, hc⟩ := he ⟨g, hg⟩
    have h1 : g = c • (e : H →L[ℂ] H) := by
      have h2 : g * e = g := by
        have := congrArg star hfg
        rwa [star_mul, hp.isSelfAdjoint.star_eq, show star (e : H →L[ℂ] H) = e from
          congrArg Subtype.val hes] at this
      have h3 : (e : H →L[ℂ] H) * g * e = c • (e : H →L[ℂ] H) := congrArg Subtype.val hc
      rwa [hfg, h2] at h3
    have h2 : c * c = c := by
      have h3 : g * g = g := hp.isIdempotentElem.eq
      rw [h1, smul_mul_smul_comm, show (e : H →L[ℂ] H) * e = e from congrArg Subtype.val hee] at h3
      exact smul_left_injective ℂ (fun h => he0 (Subtype.ext h)) h3
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h2 with rfl | rfl
    · exact .inl (by rw [h1, zero_smul])
    · exact .inr (by rw [h1, one_smul])
  · exact (isFactor_iff_isFactorB.1 hM).isTypeI_of_minimalProjection hp hf h0 hmin

end VonNeumannAlgebra
