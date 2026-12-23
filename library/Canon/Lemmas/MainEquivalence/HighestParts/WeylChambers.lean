import Canon.Lemmas.ClassicalLanglands.Schubert.Saturation

/-!
# Chambers of two bases of a root pairing

An element of the Weyl group carries the chamber of one base to that of another.

## Main results

* `RootPairing.Base.exists_coweightWeyl_eq`: the chambers and the cones of coroots correspond.
-/

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Finite ι]
  [P.IsReduced]

/-- An element of the Weyl group carries the chamber of one base to that of another. -/
theorem exists_coweightWeyl_eq (b b' : P.Base) :
    ∃ w ∈ b.coweightWeyl, (∀ x, b.IsDominantCoweight (w x) ↔ b'.IsDominantCoweight x) ∧
      ∀ v, w v ∈ b.corootCone ↔ v ∈ b'.corootCone := by
  let := P.indexNeg
  have hneg (i : ι) : P.coroot (-i) = -P.coroot i := by
    rw [indexNeg_neg, coroot_reflectionPerm, coreflection_apply_self]
  obtain ⟨w, hw, hr⟩ := b.exists_isDominantCoweight_apply (∑ᶠ k ∈ {k | b'.IsPos k}, P.coroot k)
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
  -- simple coroots of `b'` become positive for `b`
  have h₁ {j : ι} (hj : j ∈ b'.support) : b.IsPos (σ j) := by
    by_contra h
    have h' := b.root'_nonneg_of_isPos hr ((IsPos.neg_iff_not b _).2 h)
    have h'' := (hσ j).2 (∑ᶠ k ∈ {k | b'.IsPos k}, P.coroot k)
    rw [b'.root'_finsum_coroot_isPos hj] at h''
    have h₀ : P.root' (-σ j) = -P.root' (σ j) := by
      rw [indexNeg_neg]
      simp [root', root_reflectionPerm, reflection_apply_self]
    rw [h₀, LinearMap.neg_apply, h''] at h'
    omega
  have h₂ {v : N} (hv : v ∈ b'.corootCone) : w v ∈ b.corootCone := by
    induction hv using AddSubmonoid.closure_induction with
    | mem v h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact (hσ j).1 ▸ b.coroot_mem_corootCone_of_isPos (h₁ hj)
    | zero => exact (map_zero w).symm ▸ zero_mem _
    | add u v _ _ hu hv => exact (map_add w u v).symm ▸ add_mem hu hv
  -- simple coroots of `b` come from positive ones for `b'`
  have h₃ {j : ι} (hj : j ∈ b.support) : b'.IsPos (σ.symm j) := by
    by_contra h
    have h' := h₂ (b'.coroot_mem_corootCone_of_isPos ((IsPos.neg_iff_not b' _).2 h))
    rw [hneg, map_neg, ← (hσ _).1, σ.apply_symm_apply] at h'
    exact P.flip.ne_zero j (b.eq_zero_of_mem_corootCone (b.coroot_mem_corootCone hj) h')
  refine ⟨w, hw, fun x => ⟨fun hx j hj => ?_, fun hx j hj => ?_⟩, fun v => ⟨fun hv => ?_, h₂⟩⟩
  · exact (hσ j).2 x ▸ b.root'_nonneg_of_isPos hx (h₁ hj)
  · have h := (hσ (σ.symm j)).2 x
    rw [σ.apply_symm_apply] at h
    exact h ▸ b'.root'_nonneg_of_isPos hx (h₃ hj)
  · suffices h : ∀ u ∈ b.corootCone, w.symm u ∈ b'.corootCone by simpa using h _ hv
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem u h =>
      obtain ⟨j, hj, rfl⟩ := h
      have h := (hσ (σ.symm j)).1
      rw [σ.apply_symm_apply] at h
      rw [h, w.symm_apply_apply]
      exact b'.coroot_mem_corootCone_of_isPos (h₃ hj)
    | zero => exact (map_zero w.symm).symm ▸ zero_mem _
    | add u v _ _ hu hv => exact (map_add w.symm u v).symm ▸ add_mem hu hv

end RootPairing.Base
