/-
Stratified isotopies of representation spaces of isomorphic groups.
-/
import Canon.Casson.Walker.Isotopy
import Canon.Lemmas.SU2Rep.LocusMap

/-!
# Transport of stratified isotopies

An isomorphism of groups carries an isotopy of the space of representations in `SU(2)` that respects
the strata to such an isotopy.

## Main results

* `ComparisonTheorems.Walker.IsStratifiedIsotopy.permCongr`
-/

open Matrix
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- A smooth family of maps read through an isomorphism of groups is smooth. -/
theorem IsSmoothFamily.of_mulEquiv (e : Γ ≃* Γ')
    {φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {φ' : ℝ → (Γ' →* specialUnitaryGroup (Fin 2) ℂ) → Γ' →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ t ρ γ, φ' t ρ (e γ) = φ t (ρ.comp (e : Γ →* Γ')) γ)
    (hφ : IsSmoothFamily φ) : IsSmoothFamily φ' := by
  intro γ
  obtain ⟨k, δ, F, hF, hFφ⟩ := hφ (e.symm γ)
  refine ⟨k, e ∘ δ, F, hF, fun t ρ => ?_⟩
  have h1 := hFφ t (ρ.comp (e : Γ →* Γ'))
  rw [← h, e.apply_symm_apply] at h1
  exact h1

/-- A representation is irreducible when its composition with an isomorphism is. -/
theorem isIrreducible_comp_mulEquiv_iff (e : Γ ≃* Γ') {ρ : Γ' →* specialUnitaryGroup (Fin 2) ℂ} :
    SU2Rep.IsIrreducible (ρ.comp (e : Γ →* Γ')) ↔ SU2Rep.IsIrreducible ρ := by
  refine ⟨fun h => ?_, fun h => SU2Rep.isIrreducible_comp_of_surjective h e.surjective⟩
  have h' := SU2Rep.isIrreducible_comp_of_surjective (φ := (e.symm : Γ' →* Γ)) h e.symm.surjective
  convert h' using 1
  ext1 x
  exact congrArg ρ (e.apply_symm_apply x).symm

/-- **An isotopy that respects the strata** is carried by an isomorphism of groups to such an
isotopy. -/
theorem IsStratifiedIsotopy.permCongr (e : Γ ≃* Γ')
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (h : IsStratifiedIsotopy Φ) :
    IsStratifiedIsotopy fun t => e.monoidHomCongrLeftEquiv.permCongr (Φ t) := by
  obtain ⟨h0, hs, hs', hconj, hred⟩ := h
  refine ⟨(congrArg e.monoidHomCongrLeftEquiv.permCongr h0).trans (Equiv.permCongr_refl _),
    hs.of_mulEquiv e fun t ρ γ => congrArg (Φ t _) (e.symm_apply_apply γ),
    hs'.of_mulEquiv e fun t ρ γ => congrArg ((Φ t).symm _) (e.symm_apply_apply γ),
    fun t g ρ => congrArg e.monoidHomCongrLeftEquiv (hconj t g (ρ.comp (e : Γ →* Γ'))),
    fun t ρ hρ => ?_⟩
  exact (congrArg e.monoidHomCongrLeftEquiv (hred t (ρ.comp (e : Γ →* Γ'))
    (mt (isIrreducible_comp_mulEquiv_iff e).1 hρ))).trans
      (e.monoidHomCongrLeftEquiv.apply_symm_apply ρ)

end ComparisonTheorems.Walker
