import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex

/-!
# Lagrangian subspaces exist

A finite-dimensional real space with an alternating form has a subspace that is its own orthogonal:
a largest isotropic one, as an isotropic subspace with a further orthogonal vector extends.
-/

noncomputable section

namespace Canon

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- An alternating form on a finite-dimensional space has a Lagrangian subspace. -/
theorem exists_isLagrangian {ω : LinearMap.BilinForm ℝ V} (hω : ω.IsAlt) :
    ∃ L : Submodule ℝ V, IsLagrangian ω L := by
  obtain ⟨L, hL, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {L : Submodule ℝ V | L ≤ ω.orthogonal L} ⟨⊥, show (⊥ : Submodule ℝ V) ≤ _ from bot_le⟩
  refine ⟨L, le_antisymm (fun v hv => ?_) hL⟩
  by_contra hvL
  refine hmax (L ⊔ Submodule.span ℝ {v}) ?_ (lt_of_le_of_ne le_sup_left fun h => hvL ?_)
  · intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hd
    have h₁ : ω c a = 0 := hL ha c hc
    have h₂ : ω c v = 0 := hv c hc
    have h₃ : ω v a = 0 := by rw [← LinearMap.IsAlt.neg hω, show ω a v = 0 from hv a ha, neg_zero]
    simp [h₁, h₂, h₃, hω v]
  · rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)

end Canon

end
