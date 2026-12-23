/-
Products of point evaluations as coefficients of observables.
-/
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.PermSum

/-!
# Products of point evaluations

The value of an array at a tuple of points and a word of letters, made symmetric, is a coefficient
of observables: the product of the evaluations of one letter at one point each.

## Main definitions

* `BVTheory.pointTerm`: the symmetric point evaluation.

## Main results

* `BVTheory.pointTerm_mem`: it is a coefficient of observables.
* `BVTheory.mulTerm_pointTerm`: the product of two of them, up to a sign.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ} {U : Set M} {d : ℤ}

/-- The symmetric evaluation at the points `y` and the letters `α` of the projection of an array to
the sections of the bundle. -/
def pointTerm (y : Fin k → M) (α : Fin k → Fin E.size) : Functional E k :=
  onSmooth fun s => ∑ π : Equiv.Perm (Fin k), E.projectKernel (reindex π s) y α

/-- The evaluation on smooth arrays. -/
theorem pointTerm_apply (y : Fin k → M) (α : Fin k → Fin E.size) {s : Kernel E k}
    (hs : IsSmoothKernel s) :
    pointTerm y α s = ∑ π : Equiv.Perm (Fin k), E.projectKernel (reindex π s) y α :=
  onSmooth_apply _ hs

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- The evaluation at one tuple of points is a functional with support in that tuple. -/
theorem isDistribution_pointValue (y : Fin k → M) (α : Fin k → Fin E.size) :
    IsDistribution (onSmooth fun s : Kernel E k => E.projectKernel s y α) ∧
      distSupport (onSmooth fun s : Kernel E k => E.projectKernel s y α) ⊆ {y} := by
  refine isDistribution_of_localised isCompact_singleton (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => onSmooth_of_not _ hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [onSmooth_apply _ hs, onSmooth_apply _ ht, onSmooth_apply _ (hs.add ht)]
    simp [FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib]
  · rw [onSmooth_apply _ hs, onSmooth_apply _ (hs.const_smul c)]
    simp [FieldBundle.projectKernel, mul_left_comm, Finset.mul_sum]
  · rw [onSmooth_apply _ hs, onSmooth_apply _ (hs.mul_fun hφ)]
    have h : φ y = 1 := (h1 y rfl).self_of_nhds
    simp [FieldBundle.projectKernel, h]
  · rw [onSmooth_apply _ hs, onSmooth_apply _ hs.projectKernel, projectKernel_projectKernel]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    simp only [onSmooth_apply _ (hσ' _), FieldBundle.projectKernel]
    refine ContDiff.sum fun β _ => contDiff_const.mul ?_
    exact contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hσ β).comp
      (contMDiff_id.prodMk contMDiff_const))

/-- **The symmetric point evaluation is a coefficient of observables.** -/
theorem pointTerm_mem {y : Fin k → M} {α : Fin k → Fin E.size} (hy : ∀ i, y i ∈ U)
    (hα : E.wordDegree α + d = 0) : pointTerm y α ∈ observableTerms E k U d := by
  classical
  obtain ⟨h1, h2⟩ := isDistribution_pointValue (E := E) y α
  have hc := isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) h2
  let P : Equiv.Perm (Fin k) → Functional E k := fun π =>
    onSmooth fun s => E.projectKernel (reindex π s) y α
  have hP : ∀ π, IsDistribution (P π) ∧
      distSupport (P π) ⊆ (fun x : Fin k → M => x ∘ π) '' {y} := fun π => by
    obtain ⟨h3, h4⟩ := h1.reindex_spec hc π (H := P π)
      (fun s hs => (onSmooth_apply _ hs).trans
        (onSmooth_apply (fun s : Kernel E k => E.projectKernel s y α) (hs.reindex π)).symm)
      fun s hs => onSmooth_of_not _ hs
    exact ⟨h3, h4.trans (image_mono h2)⟩
  have he : pointTerm y α = ∑ π, P π := by
    rw [pointTerm, ← onSmooth_sum]
    exact congrArg _ (funext fun s => by rw [Finset.sum_apply])
  obtain ⟨h3, h4⟩ := exists_isDistribution_sum Finset.univ (fun π _ => (hP π).1) fun π _ =>
    (isCompact_singleton.image (f := fun x : Fin k → M => x ∘ π)
      (continuous_pi fun i => continuous_apply (π i))).of_isClosed_subset
      (isClosed_distSupport _) (hP π).2
  refine ⟨he ▸ h3, ⟨range y, range_subset_iff.2 hy, (finite_range y).isCompact,
    he ▸ h4.trans (iUnion₂_subset fun π _ => (hP π).2.trans ?_)⟩, fun θ s hs => ?_,
    fun s hs h0 => ?_⟩
  · rintro _ ⟨_, rfl, rfl⟩ i -
    exact mem_range_self _
  · rw [pointTerm_apply _ _ (hs.1.reindex θ), pointTerm_apply _ _ hs.1]
    simp only [reindex_reindex]
    exact Equiv.sum_comp (Equiv.mulRight θ) fun π => E.projectKernel (reindex π s) y α
  · rw [pointTerm_apply _ _ hs.1]
    refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun β _ => ?_
    by_cases h : ∏ i, E.proj (y i) (α i) (β i) = 0
    · simp [h]
    · have hβ : E.wordDegree (β ∘ π) + d = 0 := by
        rw [wordDegree_comp_perm, ← wordDegree_eq_of_prod_proj_ne_zero h, hα]
      simp [reindex, h0 _ _ hβ]

omit [T2Space M] in
/-- The tensor product of two point evaluations, over the permutations within the blocks. -/
theorem tensor_pointTerm (y : Fin k → M) (α : Fin k → Fin E.size) (z : Fin l → M)
    (β : Fin l → Fin E.size) (hz : IsDistribution (pointTerm z β))
    (hzc : IsCompact (distSupport (pointTerm z β))) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    tensor (pointTerm y α) (pointTerm z β) s = (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin l),
        E.projectKernel (reindex (blockPerm σ τ) s) (Fin.append y z) (Fin.append α β) := by
  rw [tensor_apply, pointTerm_apply _ _ (isSmoothKernel_apply_tensorSlice hz hzc hs),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [FieldBundle.projectKernel, reindex, pointTerm_apply _ _ (hs.tensorSlice _ _),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← (Fin.appendEquiv k l).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, tensorSlice, append_comp_blockPerm, koszulSign_blockPerm,
    wordDegree_comp_perm]
  by_cases h : ∏ i, E.proj (y i) (α i) (α' i) = 0
  · simp [h]
  by_cases h' : ∏ i, E.proj (z i) (β i) (β' i) = 0
  · simp [h']
  rw [wordDegree_eq_of_prod_proj_ne_zero h, wordDegree_eq_of_prod_proj_ne_zero h']
  ring

/-- **The product of two point evaluations** is the one at all the points, up to a sign. -/
theorem mulTerm_pointTerm (y : Fin k → M) (α : Fin k → Fin E.size) (z : Fin l → M)
    (β : Fin l → Fin E.size) :
    mulTerm (k + l) (pointTerm y α) (pointTerm z β) =
      (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) •
        pointTerm (Fin.append y z) (Fin.append α β) := by
  have hy := pointTerm_mem (U := univ) (fun i => mem_univ (y i)) (add_neg_cancel (E.wordDegree α))
  have hz := pointTerm_mem (U := univ) (fun i => mem_univ (z i)) (add_neg_cancel (E.wordDegree β))
  have hyc := hy.2.1.isCompact_distSupport
  have hzc := hz.2.1.isCompact_distSupport
  rw [mulTerm_add]
  funext s
  by_cases hs : IsSmoothKernel s
  swap
  · simp [pointTerm, onSmooth_of_not _ hs]
  let P : Equiv.Perm (Fin (k + l)) → ℝ := fun ρ =>
    E.projectKernel (reindex ρ s) (Fin.append y z) (Fin.append α β)
  have hcard : ∀ j : ℕ, Fintype.card (Equiv.Perm (Fin j)) = j.factorial := fun j => by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hsum : ∑ ρ, tensor (pointTerm y α) (pointTerm z β) (reindex ρ s) =
      ((k.factorial * l.factorial : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) * ∑ ρ, P ρ) := by
    simp only [tensor_pointTerm y α z β hz.1 hzc (hs.reindex _), reindex_reindex]
    rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm]
    refine congrArg _ ?_
    calc ∑ σ : Equiv.Perm (Fin k), ∑ ρ, ∑ τ : Equiv.Perm (Fin l), P (blockPerm σ τ * ρ)
        = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin l), ∑ ρ, P ρ :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun τ _ => sum_perm_mul_left _ P)
      _ = _ := by simp [hcard, mul_assoc]
  rw [onSmooth_apply _ hs, Pi.smul_apply, pointTerm_apply _ _ hs, smul_eq_mul, shuffleProduct,
    sum_shuffles_eq_inv_mul (fun π => tensor (pointTerm y α) (pointTerm z β) (reindex π s))
      fun σ τ ρ => by
        rw [← reindex_reindex]
        exact tensor_reindex_blockPerm hy.1 hyc hz.1 hzc hy.2.2.1 hz.2.2.1 σ τ (hs.reindex ρ),
    hsum, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero k.factorial_ne_zero l.factorial_ne_zero)

end BVTheory
