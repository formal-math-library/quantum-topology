import Canon.Lemmas.MainEquivalence.ParabolicComodules.WeightFiltration

/-!
# Representations as extensions by weights

Let `l` be a one-parameter group whose filtration by weights is kept by a group, as by its
attractor.  Then each representation is an extension of one with weights less than `m` by one with
weights at least `m`.

## Main results

* `MainEquivalence.exists_shortExact_weightsGE`: the extension.
-/

noncomputable section

universe u

open CategoryTheory

namespace MainEquivalence

section Cocharacter

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ}
  {V : FDComod k A} {m : ℤ}

/-- Projections of the filtration to smaller weights are zero. -/
theorem act_weightFunctional_eq_zero {n : ℤ} (h : n < m) {v : V} (hv : v ∈ weightsGE ψ V m) :
    FDComod.act (FDComod.weightFunctional ψ n) V v = 0 := by
  suffices h : weightsGE ψ V m ≤ LinearMap.ker (FDComod.act (FDComod.weightFunctional ψ n) V) from
    h hv
  refine iSup₂_le fun i hi v hv => ?_
  rw [LinearMap.mem_ker, FDComod.act_weightFunctional_eq ψ V hv, if_neg (by omega)]

/-- **Representations are extensions** of representations with smaller weights by those with
weights at least `m`. -/
theorem exists_shortExact_weightsGE
    (h : ∀ (f : A →ₗ[k] k), ∀ v ∈ weightsGE ψ V m, FDComod.act f V v ∈ weightsGE ψ V m) :
    ∃ (N M : FDComod k A) (i : N ⟶ V) (p : V ⟶ M) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ weightsGE ψ N m = ⊤ ∧ weightsGE ψ M m = ⊥ := by
  let N := FDComod.ofStable V (weightsGE ψ V m) h
  let i : N ⟶ V := FDComod.ofStableι V (weightsGE ψ V m) h
  have hi : Function.Injective (FDComod.Hom.toLinearMap i) := Subtype.val_injective
  let p := FDComod.cokernelπ i
  refine ⟨N, _, i, p, FDComod.comp_cokernelπ i, FDComod.shortExact_cokernelπ i hi, ?_, ?_⟩
  · rw [← top_le_iff, ← FDComod.iSup_weightSpace ψ N]
    refine iSup_le fun n x hx => ?_
    rcases le_or_gt m n with hn | hn
    · exact mem_weightsGE hn hx
    have h₁ := FDComod.act_weightFunctional_eq ψ V (FDComod.map_mem_weightSpace ψ i hx) n
    have h₂ : FDComod.Hom.toLinearMap i x ∈ weightsGE ψ V m := x.2
    rw [if_pos rfl, act_weightFunctional_eq_zero hn h₂] at h₁
    exact hi (h₁.symm.trans (map_zero _).symm) ▸ zero_mem _
  · refine le_bot_iff.1 (iSup₂_le fun n hn y hy => ?_)
    obtain ⟨v, rfl⟩ := FDComod.cokernelπ_surjective i y
    have h₁ := FDComod.act_weightFunctional_eq ψ _ hy n
    rw [if_pos rfl] at h₁
    have h₂ := LinearMap.congr_fun (FDComod.act_comm (FDComod.weightFunctional ψ n) p) v
    have h₃ : FDComod.act (FDComod.weightFunctional ψ n) V v ∈
        LinearMap.ker (FDComod.Hom.toLinearMap p) := by
      rw [FDComod.ker_cokernelπ]
      exact ⟨⟨_, mem_weightsGE hn (FDComod.act_weightFunctional_mem ψ V n v)⟩, rfl⟩
    exact h₁.symm.trans (h₂.symm.trans h₃)

end Cocharacter

end MainEquivalence
