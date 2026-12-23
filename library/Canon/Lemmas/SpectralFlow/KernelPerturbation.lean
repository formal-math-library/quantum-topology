/-
Rayleigh quotients on spectral subspaces of half-lines.
-/
import Canon.Lemmas.SpectralFlow.RegularFamily

/-!
# The sign of the Rayleigh quotient on spectral subspaces

On the spectral subspace of a bounded set of numbers of one sign the quotient `⟪T v, v⟫` of a
symmetric operator has that sign.

## Main results

* `SpectralFlow.inner_apply_nonneg_of_mem_spectralSubspace`,
  `SpectralFlow.inner_apply_nonpos_of_mem_spectralSubspace`: the two signs.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- On the spectral subspace of a bounded set of non-negative numbers a symmetric operator has
non-negative Rayleigh quotient. -/
theorem inner_apply_nonneg_of_mem_spectralSubspace {T : End ℝ S} (hT : T.IsSymmetric) {R : ℝ}
    (hR : 0 < R) {s : Set ℝ} (hs : s ⊆ Set.Icc 0 R) {v : S}
    (hv : v ∈ spectralSubspace (T.toPMap ⊤) s) : 0 ≤ ⟪T v, v⟫ := by
  have h := norm_sub_smul_le_of_mem_spectralSubspace hT (c := R / 2) (ρ := R / 2)
    (fun μ hμ _ => abs_le.mpr ⟨by linarith [(hs hμ).1], by linarith [(hs hμ).2]⟩) hv
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs] at h'
  nlinarith [sq_nonneg ‖T v‖]

/-- On the spectral subspace of a bounded set of non-positive numbers a symmetric operator has
non-positive Rayleigh quotient. -/
theorem inner_apply_nonpos_of_mem_spectralSubspace {T : End ℝ S} (hT : T.IsSymmetric) {R : ℝ}
    (hR : 0 < R) {s : Set ℝ} (hs : s ⊆ Set.Icc (-R) 0) {v : S}
    (hv : v ∈ spectralSubspace (T.toPMap ⊤) s) : ⟪T v, v⟫ ≤ 0 := by
  have h := norm_sub_smul_le_of_mem_spectralSubspace hT (c := -R / 2) (ρ := R / 2)
    (fun μ hμ _ => abs_le.mpr ⟨by linarith [(hs hμ).1], by linarith [(hs hμ).2]⟩) hv
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs, sq_abs] at h'
  nlinarith [sq_nonneg ‖T v‖]

end SpectralFlow
