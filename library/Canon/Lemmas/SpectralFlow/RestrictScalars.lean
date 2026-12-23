/-
Spectral flow of the real operators underlying a family of operators over `𝕜 = ℝ` or `ℂ`.
-/
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.SpectralFlow.Flow
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Spectral flow and restriction of scalars

The multiplicities of `SpectralFlow.eigenCount` are dimensions over the field of scalars `𝕜`.
An operator on a vector space over `𝕜` is also a real operator, and its eigenspaces for real
numbers are the same sets of vectors; their real dimensions are `[𝕜 : ℝ]` times their
dimensions over `𝕜`.  So the family of real operators underlying a family of operators over `𝕜`
has the same gap levels, and its spectral flow is `[𝕜 : ℝ]` times the spectral flow of the
family: twice, for `𝕜 = ℂ`.

## Main results

* `SpectralFlow.eigenCount_toPMap_restrictScalars`: the real count is `[𝕜 : ℝ]` times the count
  over `𝕜`.
* `SpectralFlow.isGapLevel_restrictScalars_iff`: the gap levels are the same.
* `SpectralFlow.isSpectralFlow_restrictScalars_iff`: the spectral flows of the underlying real
  family are the multiples by `[𝕜 : ℝ]` of the spectral flows over `𝕜`.
-/

namespace SpectralFlow

open Module Set Topology

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [Module ℝ V]
  [IsScalarTower ℝ 𝕜 V]

/-- The eigenspace, for the real number `μ`, of the real operator underlying an operator `T`
over `𝕜` is the eigenspace of `T` for `μ`, as a real subspace. -/
theorem eigenspace_toPMap_restrictScalars (T : End 𝕜 V) (μ : ℝ) :
    eigenspace ((T.restrictScalars ℝ).toPMap ⊤) μ =
      (eigenspace (T.toPMap ⊤) μ).restrictScalars ℝ := by
  rw [eigenspace_toPMap, eigenspace_toPMap_ofReal]
  ext v
  rw [End.mem_eigenspace_iff, Submodule.restrictScalars_mem, End.mem_eigenspace_iff,
    LinearMap.restrictScalars_apply, ofReal_smul_eq]

/-- The spectral subspace of the real operator underlying an operator `T` over `𝕜` is the
spectral subspace of `T`, as a real subspace. -/
theorem spectralSubspace_toPMap_restrictScalars (T : End 𝕜 V) (s : Set ℝ) :
    spectralSubspace ((T.restrictScalars ℝ).toPMap ⊤) s =
      (spectralSubspace (T.toPMap ⊤) s).restrictScalars ℝ := by
  unfold spectralSubspace
  simp_rw [Submodule.restrictScalars_iSup, eigenspace_toPMap_restrictScalars]

/-- The number of eigenvalues in `s` of the real operator underlying an operator `T` over `𝕜`,
counted with real multiplicity, is the real dimension of `𝕜` times the number of eigenvalues of
`T` in `s`, counted with multiplicity over `𝕜`. -/
theorem eigenCount_toPMap_restrictScalars (T : End 𝕜 V) (s : Set ℝ) :
    eigenCount ((T.restrictScalars ℝ).toPMap ⊤) s = finrank ℝ 𝕜 * eigenCount (T.toPMap ⊤) s := by
  unfold eigenCount
  rw [spectralSubspace_toPMap_restrictScalars, Module.finrank_mul_finrank ℝ 𝕜]
  rfl

/-- The spectral subspace of the real operator underlying an operator `T` over `𝕜` is
finite-dimensional over the reals exactly when the spectral subspace of `T` is
finite-dimensional over `𝕜`. -/
theorem finiteDimensional_spectralSubspace_restrictScalars_iff (T : End 𝕜 V) (s : Set ℝ) :
    FiniteDimensional ℝ (spectralSubspace ((T.restrictScalars ℝ).toPMap ⊤) s) ↔
      FiniteDimensional 𝕜 (spectralSubspace (T.toPMap ⊤) s) := by
  rw [spectralSubspace_toPMap_restrictScalars]
  constructor
  · intro h
    have h' : Module.Finite ℝ (spectralSubspace (T.toPMap ⊤) s) := h
    exact Module.Finite.of_restrictScalars_finite ℝ 𝕜 _
  · intro h
    have h' : Module.Finite ℝ (spectralSubspace (T.toPMap ⊤) s) := Module.Finite.trans 𝕜 _
    exact h'

/-- The real operators underlying a family of operators over `𝕜` have the gap levels of the
family. -/
theorem isGapLevel_restrictScalars_iff (D : ℝ → End 𝕜 V) (σ τ a : ℝ) :
    IsGapLevel (fun t => ((D t).restrictScalars ℝ).toPMap ⊤) σ τ a ↔
      IsGapLevel (fun t => (D t).toPMap ⊤) σ τ a := by
  have hpos : finrank ℝ 𝕜 ≠ 0 := Module.finrank_pos.ne'
  unfold IsGapLevel
  simp only [eigenspace_toPMap_restrictScalars, eigenCount_toPMap_restrictScalars,
    finiteDimensional_spectralSubspace_restrictScalars_iff,
    Submodule.restrictScalars_eq_bot_iff, mul_right_inj' hpos]

/-- **Spectral flow of the underlying real family.**  The spectral flows of the family of real
operators underlying a family of operators over `𝕜` are the products of the real dimension of
`𝕜` with the spectral flows of the family. -/
theorem isSpectralFlow_restrictScalars_iff_exists (D : ℝ → End 𝕜 V) (α β : ℝ) (m : ℤ) :
    IsSpectralFlow (fun t => ((D t).restrictScalars ℝ).toPMap ⊤) α β m ↔
      ∃ n : ℤ, IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ∧ m = finrank ℝ 𝕜 * n := by
  unfold IsSpectralFlow IsPartitionCount
  constructor
  · rintro ⟨k, t, a, h0, hk, hgap, rfl⟩
    refine ⟨_, ⟨k, t, a, h0, hk, fun i hi => ⟨(hgap i hi).1,
      (isGapLevel_restrictScalars_iff D _ _ _).mp (hgap i hi).2⟩, rfl⟩, ?_⟩
    simp only [eigenCount_toPMap_restrictScalars, Nat.cast_mul, Finset.mul_sum, mul_sub]
  · rintro ⟨n, ⟨k, t, a, h0, hk, hgap, rfl⟩, rfl⟩
    refine ⟨k, t, a, h0, hk, fun i hi => ⟨(hgap i hi).1,
      (isGapLevel_restrictScalars_iff D _ _ _).mpr (hgap i hi).2⟩, ?_⟩
    simp only [eigenCount_toPMap_restrictScalars, Nat.cast_mul, Finset.mul_sum, mul_sub]

/-- The integer `n` is the spectral flow of a family of operators over `𝕜` exactly when the
real dimension of `𝕜` times `n` is the spectral flow of the underlying family of real
operators. -/
theorem isSpectralFlow_restrictScalars_iff (D : ℝ → End 𝕜 V) (α β : ℝ) (n : ℤ) :
    IsSpectralFlow (fun t => ((D t).restrictScalars ℝ).toPMap ⊤) α β (finrank ℝ 𝕜 * n) ↔
      IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n := by
  have hpos : (finrank ℝ 𝕜 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [isSpectralFlow_restrictScalars_iff_exists]
  constructor
  · rintro ⟨n', h, e⟩
    rwa [mul_left_cancel₀ hpos e]
  · exact fun h => ⟨n, h, rfl⟩

end SpectralFlow
