import Canon.Lemmas.Manifold.DiscTheoremBalls

/-!
# Moving balls into open sets

## Main results

* `Manifold.exists_diffeomorph_mapsTo_ball`
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The closed unit ball of an embedded Euclidean space is moved into any open set that the
embedded space meets, by a diffeomorphism which preserves every orientation. -/
theorem exists_diffeomorph_mapsTo_ball {i : EuclideanSpace ℝ (Fin n) → M}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ i) (hinj : Injective i)
    {U : Set M} (hU : IsOpen U) (h : (U ∩ range i).Nonempty) :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Orientation I M, o.Preserves o g) ∧
      MapsTo (g ∘ i) (closedBall 0 1) U := by
  obtain ⟨_, ha, a, rfl⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hi.contMDiff.continuous) a ha
  let c : ℝ := ε / 2
  have hc : 0 < c := half_pos hε
  have hd : ∀ x, fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) => a + c • v) x =
      c • ContinuousLinearMap.id ℝ _ := fun x =>
    (((hasFDerivAt_id x).const_smul c).const_add a).fderiv
  obtain ⟨ρ, K, hK, hout, hin⟩ :=
    exists_compactlySupported_diffeomorph_eqOn_ball (f := fun v => a + c • v) isOpen_univ
      (subset_univ _) (contDiff_const.add (contDiff_id.const_smul c)).contDiffOn
      ((add_right_injective a).comp (smul_right_injective _ hc.ne')).injOn
      (fun x _ => by
        rw [hd]
        exact ⟨smul_right_injective _ hc.ne', fun y => ⟨c⁻¹ • y, smul_inv_smul₀ hc.ne' y⟩⟩)
      (by
        rw [hd]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos hc _)
  obtain ⟨g, hg, hgi, -⟩ := exists_diffeomorph_extend_ball hi hinj ρ hK hout
  refine ⟨g, hg, fun v hv => ?_⟩
  rw [comp_apply, hgi, hin v hv]
  refine hball ?_
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
  exact (mul_le_of_le_one_right hc.le (mem_closedBall_zero_iff.1 hv)).trans_lt (half_lt_self hε)

end Manifold
