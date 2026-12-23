import Canon.Lemmas.Comodule.Grothendieck

/-!
# Finite-dimensional subcomodules

Every finite-dimensional subspace of a comodule lies in a finite-dimensional subcomodule.

## Main results

* `Comod.exists_fdComod_le`: the statement.
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace Comod

variable {k A : Type u} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- Every finite-dimensional subspace of a comodule lies in a finite-dimensional subcomodule. -/
theorem exists_fdComod_le (M : Comod.{u, u, u} k A) {F : Submodule k M} (hF : F.FG) :
    ∃ (V : FDComod k A) (f : V.toComod ⟶ M), Function.Injective (Hom.toLinearMap f) ∧
      F ≤ LinearMap.range (Hom.toLinearMap f) := by
  obtain ⟨W, hfin, hFW, hW⟩ : ∃ W : Submodule k M, Module.Finite k W ∧ F ≤ W ∧
      W ≤ (LinearMap.range (W.subtype.rTensor A)).comap M.coact := by
    induction F, hF using Submodule.fg_induction with
    | singleton v =>
      obtain ⟨W, hfin, hv, hW⟩ := exists_stable_finite_mem M v
      exact ⟨W, hfin, (Submodule.span_singleton_le_iff_mem v W).2 hv, hW⟩
    | sup F₁ F₂ _ _ h₁ h₂ =>
      obtain ⟨W₁, hfin₁, hF₁, hW₁⟩ := h₁
      obtain ⟨W₂, hfin₂, hF₂, hW₂⟩ := h₂
      have key : ∀ {W W' : Submodule k M}, W ≤ W' →
          LinearMap.range (W.subtype.rTensor A) ≤ LinearMap.range (W'.subtype.rTensor A) := by
        intro W W' h
        rw [← Submodule.subtype_comp_inclusion W W' h, LinearMap.rTensor_comp]
        exact LinearMap.range_comp_le_range _ _
      exact ⟨W₁ ⊔ W₂, inferInstance, sup_le_sup hF₁ hF₂, sup_le
        (hW₁.trans (Submodule.comap_mono (key le_sup_left)))
        (hW₂.trans (Submodule.comap_mono (key le_sup_right)))⟩
  obtain ⟨c, hc, h₁, h₂⟩ := exists_comod_of_injective M W.subtype W.injective_subtype
    fun w => hW w.2
  exact ⟨{ carrier := W, coact := c, coassoc := h₁, counit := h₂ }, ofHom W.subtype hc.symm,
    W.injective_subtype, hFW.trans W.range_subtype.ge⟩

end Comod
