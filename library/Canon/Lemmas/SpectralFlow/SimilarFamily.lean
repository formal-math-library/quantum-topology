/-
Affine families along similarities, and uniform bounds off their kernels.
-/
import Canon.Lemmas.SpectralFlow.AffineFamily
import Canon.Lemmas.SpectralFlow.RegularTransport
import Mathlib.Topology.Order.Compact

/-!
# Similar families and bounds off the kernels

An affine family pulled back along a similarity of its inner product space has the same flows.
A segment of regular operators whose kernels lie in one subspace is uniformly bounded below on
the orthogonal complement of that subspace.

## Main results

* `SpectralFlow.AffineFamily.flow_comapSimilarity`: the flows of the pulled back family.
* `SpectralFlow.exists_pos_le_norm_add_smul`: the uniform bound.
-/

open Module Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] {V : Type*} [AddCommGroup V] [Module ℝ V]
  {X : Type*} [AddCommGroup X] [Module ℝ X]

namespace AffineFamily

/-- An affine family pulled back along a similarity. -/
def comapSimilarity (F : AffineFamily X S V) (e : S' ≃ₗ[ℝ] S) {κ : ℝ} (hκ : 0 < κ)
    (he : ∀ a b, ⟪e a, e b⟫ = κ * ⟪a, b⟫) : AffineFamily X S' V where
  operator := F.operator
  model := e.symm.conj.toLinearMap.toAffineMap.comp F.model
  embed := F.embed ∘ₗ e.toLinearMap
  embed_injective := F.embed_injective.comp e.injective
  eigenspace_eq x μ := by
    rw [F.eigenspace_eq x μ, Submodule.map_comp]
    congr 1
    ext v
    rw [Submodule.mem_map_equiv]
    simp [mem_eigenspace_toPMap_iff, LinearEquiv.conj_apply_apply, e.symm_apply_eq]
  regular x := (F.regular x).of_similarity e.symm (inv_pos.mpr hκ)
    (fun a b => by
      conv_rhs => rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, he,
        inv_mul_cancel_left₀ hκ.ne'])
    fun v => by simp [LinearEquiv.conj_apply_apply]
  bounded x y := by
    obtain ⟨C, hC⟩ := F.bounded x y
    have hn : ∀ a, ‖e a‖ = √κ * ‖a‖ := fun a => by
      rw [norm_eq_sqrt_real_inner, he, Real.sqrt_mul hκ.le, ← norm_eq_sqrt_real_inner]
    refine ⟨C, fun v => le_of_mul_le_mul_left ?_ (Real.sqrt_pos.mpr hκ)⟩
    rw [← hn, mul_left_comm, ← hn]
    simpa [LinearEquiv.conj_apply_apply] using hC (e v)

/-- Pulling back along a similarity keeps the flows. -/
theorem flow_comapSimilarity (F : AffineFamily X S V) (e : S' ≃ₗ[ℝ] S) {κ : ℝ} (hκ : 0 < κ)
    (he : ∀ a b, ⟪e a, e b⟫ = κ * ⟪a, b⟫) (x y : X) :
    (F.comapSimilarity e hκ he).flow x y = F.flow x y :=
  (F.comapSimilarity e hκ he).flow_eq (F.isSpectralFlow_flow x y)

end AffineFamily

/-- A regular operator is bounded below off a subspace that contains its kernel. -/
theorem RegularOperator.exists_pos_le_norm_of_ker_le {T : End ℝ S} (hT : RegularOperator T)
    {U : Submodule ℝ S} (hU : ∀ v, T v = 0 → v ∈ U) :
    ∃ m, 0 < m ∧ ∀ v ∈ Uᗮ, m * ‖v‖ ≤ ‖T v‖ := by
  obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 0
  refine ⟨m, hm, fun v hv => ?_⟩
  have h : v ∈ (spectralSubspace (T.toPMap ⊤) (Icc ((0 : ℝ) - 0) (0 + 0)))ᗮ := by
    refine Submodule.orthogonal_le ?_ hv
    rw [sub_zero, zero_add, spectralSubspace_Icc_self]
    exact fun w hw => hU w (by simpa using mem_eigenspace_toPMap_iff.mp hw)
  simpa using hb v h

/-- **A uniform bound.** If the operators `T + t • B`, `t ∈ [0, 1]`, are regular with kernels in
`U`, they are uniformly bounded below on the orthogonal complement of `U`. -/
theorem exists_pos_le_norm_add_smul {T B : End ℝ S} {U : Submodule ℝ S} {K : ℝ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, RegularOperator (T + t • B))
    (hB : ∀ v, ‖B v‖ ≤ K * ‖v‖)
    (hker : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, T v + t • B v = 0 → v ∈ U) :
    ∃ m, 0 < m ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Uᗮ, m * ‖v‖ ≤ ‖T v + t • B v‖ := by
  refine isCompact_Icc.induction_on (p := fun s : Set ℝ =>
      ∃ m, 0 < m ∧ ∀ t ∈ s, ∀ v ∈ Uᗮ, m * ‖v‖ ≤ ‖T v + t • B v‖)
    ⟨1, one_pos, fun t ht => absurd ht (notMem_empty t)⟩ ?_ ?_ fun t ht => ?_
  · rintro s u hsu ⟨m, hm, h⟩
    exact ⟨m, hm, fun t ht => h t (hsu ht)⟩
  · rintro s u ⟨m, hm, h⟩ ⟨m', hm', h'⟩
    refine ⟨min m m', lt_min hm hm', ?_⟩
    rintro t (ht | ht) v hv
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)).trans (h t ht v hv)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)).trans (h' t ht v hv)
  obtain ⟨m, hm, hb⟩ := (hreg t ht).exists_pos_le_norm_of_ker_le
    (fun v hv => hker t ht v (by simpa using hv))
  refine ⟨{u | |u - t| * |K| < m / 2}, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hm])), m / 2, half_pos hm,
    fun u hu v hv => ?_⟩
  have he : T v + u • B v = (T + t • B) v + (u - t) • B v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, sub_smul]
    abel
  have h2 := norm_sub_le_norm_add ((T + t • B) v) ((u - t) • B v)
  rw [← he, norm_smul, Real.norm_eq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_left
    ((hB v).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg v)))
    (abs_nonneg (u - t))
  nlinarith [hb v hv, norm_nonneg v, show |u - t| * |K| < m / 2 from hu]

end SpectralFlow

end
