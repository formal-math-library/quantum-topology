/-
Highest weight vectors of finite-dimensional modules with integral weights.
-/
import Canon.Lemmas.LinearAlgebra.MaximalWeightVector
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Highest `ℓ`-weight vectors

Operators `k i` act with eigenvalues `qi i ^ μ i`, `μ : I → ℤ`, and operators `xp (j, s)` raise the
weight by the column `j` of a matrix with nonzero determinant, as the `x⁺` of a quantum loop
algebra do.  A finite-dimensional space spanned by its weight spaces then has a vector killed by all
`xp` that is an eigenvector of any commuting family commuting with the `k i`.

## Main statement

* `QuantumLoop.exists_highest_lweight_vector`.
-/

namespace QuantumLoop

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V]

/-- A finite-dimensional space with integral weights, not all zero, has a common eigenvector of
the commuting operators `H a` that every raising operator `xp j s` kills. -/
theorem exists_highest_lweight_vector {I σ κ : Type*} [Fintype I] [DecidableEq I]
    {a : Matrix I I ℤ} (ha : a.det ≠ 0) {qi : I → K}
    (hqi : ∀ i, Function.Injective fun m : ℤ => qi i ^ m) (hqi0 : ∀ i, qi i ≠ 0)
    {k : I → Module.End K V}
    (hspan : ⨆ μ : I → ℤ, ⨅ i, (k i).eigenspace (qi i ^ μ i) = ⊤)
    {xp : I → σ → Module.End K V}
    (hkx : ∀ i j s, k i * xp j s = qi i ^ a i j • (xp j s * k i))
    {H : κ → Module.End K V} (hkH : ∀ i b, k i * H b = H b * k i)
    (hHH : ∀ b c, H b * H c = H c * H b) :
    ∃ (μ : I → ℤ) (v : V), v ≠ 0 ∧ (∀ i, k i v = qi i ^ μ i • v) ∧ (∀ j s, xp j s v = 0) ∧
      ∀ b, ∃ c : K, H b v = c • v := by
  -- a functional that is positive on every column
  set A := a.map (Int.castRingHom ℚ) with hA
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, hA]
    change ((Int.castRingHom ℚ).mapMatrix a).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h => ha (Int.cast_eq_zero.1 h)
  set c := Matrix.vecMul (fun _ => (1 : ℚ)) A⁻¹ with hc
  have hc1 : ∀ j, ∑ i, c i * (a i j : ℚ) = 1 := fun j => by
    have h := congrFun (Matrix.vecMul_vecMul (fun _ => (1 : ℚ)) A⁻¹ A) j
    rw [Matrix.nonsing_inv_mul A hdet, Matrix.vecMul_one, ← hc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp [hA]
  have hW : ∀ (μ : I → ℤ) (v : V), v ∈ (⨅ i, (k i).eigenspace (qi i ^ μ i)) ↔
      ∀ i, k i v = qi i ^ μ i • v := fun μ v => by
    simp
  obtain ⟨μ, v, hv, hv0, hX, hH⟩ := LinearMap.exists_maximal_weight_vector
    (fun μ : I → ℤ => ⨅ i, (k i).eigenspace (qi i ^ μ i))
    (LinearMap.finite_setOf_iInf_eigenspace_ne_bot k (fun i m => qi i ^ m) hqi) hspan
    (fun μ => ∑ i, c i * (μ i : ℚ)) (fun p : I × σ => xp p.1 p.2)
    (fun p μ v hv => ⟨fun i => μ i + a i p.1, by
      simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, hc1]
      exact lt_add_of_pos_right _ one_pos, (hW _ _).2 fun i => by
      rw [← Module.End.mul_apply, hkx, LinearMap.smul_apply, Module.End.mul_apply,
        (hW μ v).1 hv i, map_smul, smul_smul, zpow_add₀ (hqi0 i), mul_comm]⟩)
    H (fun b μ v hv => (hW μ _).2 fun i => by
      rw [← Module.End.mul_apply, hkH, Module.End.mul_apply, (hW μ v).1 hv i, map_smul])
    (fun b b' μ v _ => LinearMap.congr_fun (hHH b b') v)
  exact ⟨μ, v, hv0, (hW μ v).1 hv, fun j s => hX (j, s), hH⟩

end QuantumLoop
