/-
Direct summands of operators with regular weak solutions.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# Summands of solvable operators

An operator is solvable if an isometry with an adjoint intertwines it with a solvable operator.

## Main result

* `SpectralFlow.SolvableOperator.of_isometry`: the summand is solvable.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

namespace SpectralFlow

variable {S R : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup R]
  [InnerProductSpace ℝ R]

/-- **Summands of solvable operators are solvable.**  Let the isometry `i` with the adjoint `p`
intertwine `A` and the solvable operator `T`.  Then `A` is solvable. -/
theorem SolvableOperator.of_isometry {T : End ℝ S} (hT : SolvableOperator T) {A : End ℝ R}
    (i : R →ₗᵢ[ℝ] S) (p : S →ₗ[ℝ] R) (hp : ∀ v w, ⟪p v, w⟫ = ⟪v, i w⟫)
    (hi : ∀ w, T (i w) = i (A w)) : SolvableOperator A := by
  have hpi (w : R) : p (i w) = w := ext_inner_right ℝ fun z => by rw [hp, i.inner_map_map]
  have hA : A.IsSymmetric := fun v w => by
    rw [← i.inner_map_map, ← hi, hT.isSymmetric, hi, i.inner_map_map]
  have hpT (v : S) : p (T v) = A (p v) := ext_inner_right ℝ fun z => by
    rw [hp, hT.isSymmetric, hi, ← hp, hA]
  have hpc : Continuous p := (p.mkContinuous 1 fun v => by
    rw [one_mul]
    by_cases h0 : p v = 0
    · simp [h0]
    have h1 := real_inner_le_norm v (i (p v))
    rw [← hp, real_inner_self_eq_norm_sq, i.norm_map, sq] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 h0)).continuous
  have hlim {u : ℕ → R} (h : ∃ a, Tendsto (fun n => i (u n)) atTop (𝓝 a)) :
      ∃ a, Tendsto u atTop (𝓝 a) := by
    obtain ⟨a, ha⟩ := h
    exact ⟨p a, ((hpc.tendsto a).comp ha).congr fun n => hpi _⟩
  have hweak (μ : ℝ) (w : R) (v : S) : ⟪i w, T v - μ • v⟫ = ⟪w, A (p v) - μ • p v⟫ := by
    rw [real_inner_comm, ← hp, map_sub, map_smul, hpT, real_inner_comm]
  refine ⟨⟨hA, fun C u hu hu' => ?_, fun μ u hu hw => ?_⟩, fun μ f u hu hw => ?_⟩
  · obtain ⟨φ, hφ, h⟩ := hT.exists_cauchySeq_subseq C (fun n => i (u n))
      (fun n => (i.norm_map _).trans_le (hu n)) fun n => by
        rw [hi, i.norm_map]
        exact hu' n
    exact ⟨φ, hφ, i.isometry.isUniformInducing.cauchy_map_iff.1 (by rwa [Filter.map_map])⟩
  · refine hlim (hT.exists_tendsto μ _ (i.isometry.uniformContinuous.comp_cauchySeq hu) fun v => ?_)
    simpa only [hweak] using hw (p v)
  · refine hlim (hT.exists_tendsto_source μ (i f) _
      (i.isometry.uniformContinuous.comp_cauchySeq hu) fun v => ?_)
    have h1 : ⟪i f, v⟫ = ⟪f, p v⟫ := by rw [real_inner_comm, ← hp, real_inner_comm]
    simpa only [hweak, h1] using hw (p v)

end SpectralFlow
