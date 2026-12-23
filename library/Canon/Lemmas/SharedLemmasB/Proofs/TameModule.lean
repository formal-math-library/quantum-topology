import Canon.Bridge.Proofs.Skein.TameModule

/-!
# Tame modules: the two definitions agree

`Skein.IsTame` splits a module over `ℚ[A, A⁻¹]` into cyclic submodules, `Canon.Skein.IsTame` asks
for an isomorphism with a sum of quotients of the ring by ideals. The first has no submodule
isomorphic to `ℚ[A, A⁻¹] ⧸ (φ_{2N})`, the second no injective linear map from that quotient.
-/

open scoped LaurentPolynomial

namespace SharedLemmasB

universe u

/-- A module is tame in one sense exactly when it is tame in the other. -/
theorem isTame_iff_other {S : Type u} [AddCommGroup S] [Module ℚ[T;T⁻¹] S] :
    Skein.IsTame S ↔ Canon.Skein.IsTame S := by
  classical
  refine ⟨fun h => h.toOther (LinearEquiv.refl _ S), ?_⟩
  rintro ⟨⟨ι, I, ⟨e⟩⟩, N, hN, hf⟩
  refine ⟨Skein.exists_isInternal_span_singleton_iff.2
    (Skein.exists_iSupIndep_span_singleton_of_linearEquiv e.symm
      (Skein.exists_iSupIndep_span_singleton_directSum I)), N, hN, fun p => ⟨fun c => ?_⟩⟩
  exact hf (p.subtype ∘ₗ c.symm.toLinearMap) (p.subtype_injective.comp c.symm.injective)

end SharedLemmasB
