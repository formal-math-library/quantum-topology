import Canon.Other.Proofs.Lemmas.Algebra.IrreducibleSurjective

/-!
# Representations with a cyclic vector and a projection to its line

A finite-dimensional representation over an algebraically closed field with a cyclic vector and
an element acting into the line of that vector, such that every non-zero vector has a translate
which this element does not kill, is onto all endomorphisms.
-/

namespace Canon

open Module (End)

variable {k A : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- If `v₀` is cyclic, `ρ π` maps into the line of `v₀`, and every non-zero vector is moved by
some `ρ a` out of the kernel of `ρ π`, then `ρ` is surjective. -/
theorem surjective_of_cyclic_rankOne {ρ : A →ₐ[k] End k V} {v₀ : V} {π : A}
    (hcyc : ∀ v, ∃ a, ρ a v₀ = v) (hπ : ∀ v, ρ π v ∈ k ∙ v₀)
    (hsep : ∀ v ≠ 0, ∃ a, ρ π (ρ a v) ≠ 0) : Function.Surjective ρ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact fun f => ⟨0, Subsingleton.elim _ _⟩
  have hirr : Representation.IsIrreducible (ρ : A →* End k V) := by
    have : Nontrivial (Subrepresentation (ρ : A →* End k V)) := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨⊥, ⊤, fun h => hv ?_⟩
      have : v ∈ (⊥ : Subrepresentation (ρ : A →* End k V)) := h ▸ trivial
      exact this
    exact IsSimpleOrder.mk fun S => by
      by_cases hS : ∀ v ∈ S, v = 0
      · exact Or.inl (SetLike.ext fun v => ⟨hS v, fun h => h ▸ S.toSubmodule.zero_mem⟩)
      · push Not at hS
        obtain ⟨v, hv, hv0⟩ := hS
        obtain ⟨a, ha⟩ := hsep v hv0
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hπ (ρ a v))
        have hmem : c • v₀ ∈ S.toSubmodule :=
          hc ▸ S.apply_mem_toSubmodule π (S.apply_mem_toSubmodule a hv)
        have hc0 : c ≠ 0 := fun h => ha (by rw [← hc, h, zero_smul])
        have hv₀ : v₀ ∈ S.toSubmodule := by
          simpa [smul_smul, hc0] using S.toSubmodule.smul_mem c⁻¹ hmem
        refine Or.inr (SetLike.ext fun w => ⟨fun _ => trivial, fun _ => ?_⟩)
        obtain ⟨b, rfl⟩ := hcyc w
        exact S.apply_mem_toSubmodule b hv₀
  exact surjective_of_isIrreducible hirr

end Canon
