/-
The spectral flow of a family of operators only depends on the eigenspaces up to a linear
equivalence.
-/
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Spectral flow and linear equivalences

The spectral flow of a family of partially defined operators is stated through eigenspaces alone.
So if a linear equivalence `U` between two spaces carries, for every parameter `t` and every real
`μ`, the eigenspace of `D t` for `μ` onto the eigenspace of `D' t` for `μ`, the two families have
the same gap levels and the same spectral flows.  This applies to families conjugate under `U`,
for instance to the operators of two gauge equivalent configurations.

## Main results

* `SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map`: the spectral flows agree.
-/

namespace SpectralFlow

open Module

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- If a linear equivalence carries every eigenspace of `T` onto the eigenspace of `T'` for the
same number, the two operators have the same number of eigenvalues in every set. -/
theorem eigenCount_eq_of_eigenspace_eq_map (U : V ≃ₗ[ℝ] V') {T : V →ₗ.[ℝ] V}
    {T' : V' →ₗ.[ℝ] V'} (h : ∀ μ, eigenspace T' μ = (eigenspace T μ).map (U : V →ₗ[ℝ] V'))
    (s : Set ℝ) : eigenCount T' s = eigenCount T s :=
  eigenCount_eq_of_forall_eigenspace (U : V →ₗ[ℝ] V') U.injective fun μ _ => h μ

/-- If a linear equivalence carries the eigenspaces of `D t` onto those of `D' t` for all `t`,
a partition with gap levels for `D` is one for `D'` and counts the same integer. -/
theorem IsPartitionCount.of_eigenspace_eq_map (U : V ≃ₗ[ℝ] V') {D : ℝ → (V →ₗ.[ℝ] V)}
    {D' : ℝ → (V' →ₗ.[ℝ] V')}
    (h : ∀ t μ, eigenspace (D' t) μ = (eigenspace (D t) μ).map (U : V →ₗ[ℝ] V'))
    {α β : ℝ} {n : ℤ} (hn : IsPartitionCount D α β n) : IsPartitionCount D' α β n := by
  obtain ⟨k, t, a, h0, hk, hgap, hsum⟩ := hn
  refine ⟨k, t, a, h0, hk, fun i hi => ⟨(hgap i hi).1,
    (hgap i hi).2.of_eigenspace_eq_map (U : V →ₗ[ℝ] V') U.injective fun s _ μ _ => h s μ⟩, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eigenCount_eq_of_eigenspace_eq_map U (h (t (i + 1))),
    eigenCount_eq_of_eigenspace_eq_map U (h (t i))]

/-- If a linear equivalence carries the eigenspaces of `D t` onto those of `D' t` for all `t`,
a spectral flow of `D` is a spectral flow of `D'`. -/
theorem IsSpectralFlow.of_eigenspace_eq_map (U : V ≃ₗ[ℝ] V') {D : ℝ → (V →ₗ.[ℝ] V)}
    {D' : ℝ → (V' →ₗ.[ℝ] V')}
    (h : ∀ t μ, eigenspace (D' t) μ = (eigenspace (D t) μ).map (U : V →ₗ[ℝ] V'))
    {α β : ℝ} {n : ℤ} (hn : IsSpectralFlow D α β n) : IsSpectralFlow D' α β n :=
  (hn.isPartitionCount.of_eigenspace_eq_map U h).isSpectralFlow

/-- **Spectral flow is invariant under linear equivalences.**  If a linear equivalence `U`
carries, for all `t` and `μ`, the eigenspace of `D t` for `μ` onto the eigenspace of `D' t` for
`μ`, the families `D` and `D'` have the same spectral flows over every interval. -/
theorem isSpectralFlow_iff_of_eigenspace_eq_map (U : V ≃ₗ[ℝ] V') {D : ℝ → (V →ₗ.[ℝ] V)}
    {D' : ℝ → (V' →ₗ.[ℝ] V')}
    (h : ∀ t μ, eigenspace (D' t) μ = (eigenspace (D t) μ).map (U : V →ₗ[ℝ] V'))
    {α β : ℝ} {n : ℤ} : IsSpectralFlow D' α β n ↔ IsSpectralFlow D α β n := by
  refine ⟨fun hn => hn.of_eigenspace_eq_map U.symm fun t μ => ?_,
    fun hn => hn.of_eigenspace_eq_map U h⟩
  rw [h t μ, ← Submodule.map_comp]
  have hc : ((U.symm : V' →ₗ[ℝ] V).comp (U : V →ₗ[ℝ] V')) = LinearMap.id :=
    LinearMap.ext fun x => U.symm_apply_apply x
  rw [hc, Submodule.map_id]

end SpectralFlow
