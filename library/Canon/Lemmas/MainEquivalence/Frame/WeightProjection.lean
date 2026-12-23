import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-!
# Truncation by eigenvalues

Let the eigenvectors with rational eigenvalues of an operator span a vector space. Then those in an
invariant subspace span this subspace, and the sums of the eigenspaces whose eigenvalues have their
integral parts in a given set are the images of commuting projections.
-/

noncomputable section

open DirectSum Module Polynomial

namespace Module.End

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {E : Module.End K V}

/-- The components of the elements of an invariant subspace in different eigenspaces. -/
theorem mem_of_sum_mem {N : Submodule K V} (hN : ∀ v ∈ N, E v ∈ N) {ι : Type*} {μ : ι → K}
    (hμ : Function.Injective μ) {f : ι →₀ V} (hf : ∀ i, f i ∈ E.eigenspace (μ i))
    (h : (f.sum fun _ x => x) ∈ N) (i : ι) : f i ∈ N := by
  classical
  by_cases hi : i ∈ f.support
  · let q : K[X] := Lagrange.interpolate f.support μ (Pi.single i 1)
    have h1 : aeval E q (f.sum fun _ x => x) = f i := by
      simp only [Finsupp.sum, map_sum]
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [aeval_apply_of_hasEigenvector ⟨hf i, Finsupp.mem_support_iff.1 hi⟩,
          Lagrange.eval_interpolate_at_node _ hμ.injOn hi, Pi.single_eq_same, one_smul]
      · intro j hj hji
        rw [aeval_apply_of_hasEigenvector ⟨hf j, Finsupp.mem_support_iff.1 hj⟩,
          Lagrange.eval_interpolate_at_node _ hμ.injOn hj, Pi.single_eq_of_ne hji, zero_smul]
    have h2 (j : ℕ) : ∀ v ∈ N, (E ^ j) v ∈ N := by
      induction j with
      | zero => exact fun v hv => hv
      | succ j ih =>
        intro v hv
        rw [pow_succ]
        exact ih _ (hN v hv)
    rw [← h1, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
    exact sum_mem fun j _ => N.smul_mem _ (h2 j _ h)
  · rw [Finsupp.notMem_support_iff.1 hi]
    exact zero_mem _

/-- The eigenvectors in an invariant subspace span it. -/
theorem mem_iSup_eigenspace_inf {N : Submodule K V} (hN : ∀ v ∈ N, E v ∈ N) {ι : Type*} {μ : ι → K}
    (hμ : Function.Injective μ) {v : V} (hv : v ∈ N) (h : v ∈ ⨆ i, E.eigenspace (μ i)) :
    v ∈ ⨆ i, E.eigenspace (μ i) ⊓ N := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 h
  exact (Submodule.mem_iSup_iff_exists_finsupp _ _).2
    ⟨f, fun i => ⟨hf i, mem_of_sum_mem hN hμ hf hv i⟩, rfl⟩

/-- The eigenvectors in an invariant subspace span it, if all eigenvectors span. -/
theorem iSup_eigenspace_inf (hE : ⨆ μ, E.eigenspace μ = ⊤) {N : Submodule K V}
    (hN : ∀ v ∈ N, E v ∈ N) {v : V} (hv : v ∈ N) : v ∈ ⨆ μ, E.eigenspace μ ⊓ N :=
  mem_iSup_eigenspace_inf hN Function.injective_id hv (hE ▸ Submodule.mem_top)

/-- Eigenvectors in a sum of invariant subspaces are sums of eigenvectors in these. -/
theorem eigenspace_inf_sup_le {N N' : Submodule K V} (hN : ∀ v ∈ N, E v ∈ N)
    (hN' : ∀ v ∈ N', E v ∈ N') (h : N ≤ ⨆ μ, E.eigenspace μ) (h' : N' ≤ ⨆ μ, E.eigenspace μ)
    (μ : K) : E.eigenspace μ ⊓ (N ⊔ N') ≤ E.eigenspace μ ⊓ N ⊔ E.eigenspace μ ⊓ N' := by
  classical
  rintro v ⟨hv, hv'⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hv'
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 (h hx)
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).1 (h' hy)
  have h₁ := mem_of_sum_mem (E := E) (N := ⊥) (by simp) Function.injective_id
    (f := f + g - Finsupp.single μ v)
    (fun ν => sub_mem (add_mem (hf ν) (hg ν)) ?_) ?_ μ
  · rw [Submodule.mem_bot, Finsupp.sub_apply, Finsupp.single_eq_same, sub_eq_zero] at h₁
    rw [← h₁]
    exact add_mem (Submodule.mem_sup_left ⟨hf μ, mem_of_sum_mem hN Function.injective_id hf hx μ⟩)
      (Submodule.mem_sup_right ⟨hg μ, mem_of_sum_mem hN' Function.injective_id hg hy μ⟩)
  · obtain rfl | hν := eq_or_ne ν μ
    · rwa [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hν]
      exact zero_mem _
  · rw [Finsupp.sum_sub_index (by simp), Finsupp.sum_add_index' (by simp) (by simp),
      Finsupp.sum_single_index rfl, hxy, sub_self]
    exact zero_mem _

end Field

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {E : Module.End ℚ V}

open Classical in
/-- An operator with eigenvectors that span has projections to the sums of the eigenspaces whose
eigenvalues have integral parts in a given set. They preserve all invariant subspaces. -/
theorem exists_floor_projection (hE : ⨆ μ, E.eigenspace μ = ⊤) :
    ∃ π : Set ℤ → Module.End ℚ V,
      (∀ S μ, ∀ v ∈ E.eigenspace μ, π S v = if ⌊μ⌋ ∈ S then v else 0) ∧
        ∀ N : Submodule ℚ V, (∀ v ∈ N, E v ∈ N) → ∀ S, ∀ v ∈ N, π S v ∈ N := by
  have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top E.eigenspaces_iSupIndep hE
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E.eigenspace) hI
  let π (S : Set ℤ) : Module.End ℚ V := DirectSum.toModule ℚ ℚ V
    (fun μ => if ⌊μ⌋ ∈ S then (E.eigenspace μ).subtype else 0) ∘ₗ e.symm.toLinearMap
  have h1 (S : Set ℤ) (μ : ℚ) (v : V) (hv : v ∈ E.eigenspace μ) :
      π S v = if ⌊μ⌋ ∈ S then v else 0 := by
    have h2 : e.symm v = DirectSum.lof ℚ ℚ (fun μ => E.eigenspace μ) μ ⟨v, hv⟩ :=
      e.symm_apply_eq.2 (DirectSum.coeLinearMap_lof E.eigenspace μ ⟨v, hv⟩).symm
    change DirectSum.toModule ℚ ℚ V _ (e.symm v) = _
    rw [h2, DirectSum.toModule_lof]
    split_ifs <;> rfl
  refine ⟨π, h1, fun N hN S v hv => ?_⟩
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 (hE ▸ Submodule.mem_top)
  rw [Finsupp.sum, map_sum]
  refine sum_mem fun μ _ => ?_
  rw [h1 S μ _ (hf μ)]
  split_ifs
  · exact mem_of_sum_mem hN Function.injective_id hf hv μ
  · exact zero_mem _

end Module.End

end
