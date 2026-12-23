/-
Spectral flows of families that commute with a quaternionic structure.
-/
import Canon.Lemmas.SpectralFlow.Flow
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Quaternionic families

If two anticommuting complex structures map every eigenspace of every operator of a family into
itself, all eigenspaces are modules over the quaternions and the spectral flow is a multiple of
four.

## Main results

* `SpectralFlow.four_dvd_finrank_of_anticomm`: dimensions of quaternionic spaces.
* `SpectralFlow.IsSpectralFlow.four_dvd_of_map_le`: spectral flows of quaternionic families.
-/

open Module
open scoped Quaternion

namespace SpectralFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A finite-dimensional real vector space with two anticommuting complex structures has
dimension a multiple of four. -/
theorem four_dvd_finrank_of_anticomm {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (J K : End ℝ W) (hJ : J * J = -1) (hK : K * K = -1)
    (hJK : K * J = -(J * K)) : 4 ∣ finrank ℝ W := by
  let q : QuaternionAlgebra.Basis (End ℝ W) (-1 : ℝ) 0 (-1) :=
    { i := J
      j := K
      k := J * K
      i_mul_i := by rw [hJ]; simp
      j_mul_j := by rw [hK]; simp
      i_mul_j := rfl
      j_mul_i := by rw [hJK]; simp }
  let φ : ℍ[ℝ] →ₐ[ℝ] End ℝ W := q.liftHom
  let _ : Module ℍ[ℝ] W := Module.compHom W φ.toRingHom
  have : IsScalarTower ℝ ℍ[ℝ] W :=
    ⟨fun r x w => by
      change φ (r • x) w = r • φ x w
      rw [map_smul, LinearMap.smul_apply]⟩
  exact ⟨finrank ℍ[ℝ] W, by rw [← Module.finrank_mul_finrank ℝ ℍ[ℝ] W, Quaternion.finrank_eq_four]⟩

/-- **The spectral flow of a quaternionic family.** If two anticommuting complex structures map
each eigenspace of each operator of a family into itself, four divides the spectral flow. -/
theorem IsSpectralFlow.four_dvd_of_map_le {D : ℝ → (V →ₗ.[ℝ] V)} (J K : End ℝ V)
    (hJ : J * J = -1) (hK : K * K = -1) (hJK : K * J = -(J * K))
    (hDJ : ∀ t μ, (eigenspace (D t) μ).map J ≤ eigenspace (D t) μ)
    (hDK : ∀ t μ, (eigenspace (D t) μ).map K ≤ eigenspace (D t) μ)
    {α β : ℝ} {n : ℤ} (h : IsSpectralFlow D α β n) : (4 : ℤ) ∣ n := by
  obtain ⟨k, t, a, -, -, hstep, rfl⟩ := h.isPartitionCount
  have key : ∀ (τ : ℝ) (s : Set ℝ), FiniteDimensional ℝ (spectralSubspace (D τ) s) →
      (4 : ℤ) ∣ (eigenCount (D τ) s : ℤ) := fun τ s _ => by
    have hS : ∀ R : End ℝ V, (∀ μ, (eigenspace (D τ) μ).map R ≤ eigenspace (D τ) μ) →
        ∀ v ∈ spectralSubspace (D τ) s, R v ∈ spectralSubspace (D τ) s := fun R hR v hv => by
      have : (spectralSubspace (D τ) s).map R ≤ spectralSubspace (D τ) s := by
        unfold spectralSubspace
        simp only [Submodule.map_iSup]
        exact iSup₂_mono fun μ _ => hR μ
      exact this (Submodule.mem_map_of_mem hv)
    refine Int.natCast_dvd_natCast.mpr
      (four_dvd_finrank_of_anticomm (J.restrict (hS J (hDJ τ))) (K.restrict (hS K (hDK τ)))
        ?_ ?_ ?_)
    · exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hJ v)
    · exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hK v)
    · exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hJK v)
  refine Finset.dvd_sum fun i hi => ?_
  obtain ⟨hle, hgap⟩ := hstep i (Finset.mem_range.mp hi)
  have hfin : ∀ τ ∈ Set.Icc (t i) (t (i + 1)),
      FiniteDimensional ℝ (spectralSubspace (D τ) (Set.Icc 0 (a i))) := fun τ hτ =>
    have := (hgap.2 τ hτ).2.2.1
    Submodule.finiteDimensional_of_le
      (spectralSubspace_mono (D τ) (Set.Icc_subset_Icc (neg_nonpos.mpr hgap.1.le) le_rfl))
  exact dvd_sub (key _ _ (hfin _ (Set.right_mem_Icc.mpr hle)))
    (key _ _ (hfin _ (Set.left_mem_Icc.mpr hle)))

end SpectralFlow
