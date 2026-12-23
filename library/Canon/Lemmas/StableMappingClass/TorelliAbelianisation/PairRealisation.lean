/-
Transitivity on symplectic pairs from the realisation of the isometries.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.StandardStabiliser
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PairTransitive

/-!
# Realisation of symplectic pairs

If every isometry of the form is the action of an element of the stabiliser of the word, and the
stabiliser is transitive on primitive vectors, then it is transitive on symplectic pairs: the
first vector is moved to the top handle, the second is then reached by a transvection fixing it,
and a permutation of the handles moves the pair to any handle.

## Main results

* `StableMappingClass.Torelli.isPairTransitive_of_isometries`
-/

open Surface.Johnson
open StableMappingClass.Unimodular (isometries IsPrimitive topA topB lower exists_inclVec_eq
  exists_isometry_normalForm form_topA_topB)

noncomputable section

namespace StableMappingClass.Torelli

variable {g n : ℕ}

/-- A permutation of the handles acts by an isometry. -/
theorem domLCongr_mem_isometries (σ : Equiv.Perm (Fin g)) :
    Finsupp.domLCongr (Equiv.sumCongr σ σ) ∈ isometries (form (g := g)) := by
  intro u v
  suffices h : form.compl₁₂ (Finsupp.domLCongr (M := ℤ) (R := ℤ) (Equiv.sumCongr σ σ)).toLinearMap
      (Finsupp.domLCongr (Equiv.sumCongr σ σ)).toLinearMap = form from
    LinearMap.congr_fun₂ h u v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| Finsupp.lhom_ext' fun q =>
    LinearMap.ext_ring ?_
  rcases p with i | i <;> rcases q with j | j <;> simp [form_single, J_entries]

/-- Transitivity on primitive vectors and realisation of isometries give transitivity on
symplectic pairs. -/
theorem isPairTransitive_of_isometries
    (hiso : ∀ A ∈ isometries (form (g := n + 1)), ∃ φ, wordAction (n + 1) φ = A)
    (htrans : ∀ x, IsPrimitive form x → ∃ γ, wordAction (n + 1) γ (topA n) = x) :
    IsPairTransitive (n + 1) := by
  intro i a b hab
  obtain ⟨γ, hγ⟩ := htrans a ⟨-b, by simp [hab]⟩
  obtain ⟨b', rfl⟩ : ∃ b', wordAction (n + 1) γ b' = b := (wordAction (n + 1) γ).surjective b
  rw [← hγ, form_action] at hab
  have h := Unimodular.isLattice_form (n + 1)
  have hba : form (topB n) (topA n) = 1 := by rw [h.swap, form_topA_topB, neg_neg]
  set m := form (topB n) b' with hm
  obtain ⟨r, hr⟩ := exists_inclVec_eq (v := b' - topB n - m • topA n)
    (by rw [map_sub, map_sub, map_zsmul, hab, form_topA_topB, Unimodular.form_self]; simp)
    (by rw [map_sub, map_sub, map_zsmul, ← hm, hba, Unimodular.form_self]; simp)
  obtain ⟨A, hA, hAn⟩ := exists_isometry_normalForm r m
    (Subgroup.one_mem (isometries (form (g := n))))
  obtain ⟨φ, hφ⟩ := hiso A hA
  obtain ⟨σ, hσ⟩ := hiso _ (domLCongr_mem_isometries (Equiv.swap i (Fin.last n)))
  refine ⟨γ * (φ * σ), ?_, ?_⟩
  · rw [action_mul_apply, action_mul_apply, hσ, Finsupp.domLCongr_single, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.swap_apply_left, hφ, hAn.apply_topA, hγ]
  · rw [action_mul_apply, action_mul_apply, hσ, Finsupp.domLCongr_single, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.swap_apply_left, hφ, hAn.apply_topB, hr]
    exact congrArg (wordAction (n + 1) γ) (by abel)

end StableMappingClass.Torelli
