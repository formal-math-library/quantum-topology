/-
Regular operators along a similarity of inner product spaces.
-/
import Canon.Lemmas.SpectralFlow.RegularOperator

/-!
# Regular operators along similarities

A linear equivalence that multiplies inner products by a positive number carries regular
operators to regular operators.

## Main results

* `SpectralFlow.RegularOperator.of_similarity`: the transport.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S']

/-- **Regularity passes along a similarity.** -/
theorem RegularOperator.of_similarity {T : End ℝ S} {T' : End ℝ S'} (hT : RegularOperator T)
    (e : S ≃ₗ[ℝ] S') {κ : ℝ} (hκ : 0 < κ) (he : ∀ a b, ⟪e a, e b⟫ = κ * ⟪a, b⟫)
    (hTT : ∀ v, T' (e v) = e (T v)) : RegularOperator T' := by
  have hn : ∀ a, ‖e a‖ = √κ * ‖a‖ := fun a => by
    rw [norm_eq_sqrt_real_inner, he, Real.sqrt_mul hκ.le, ← norm_eq_sqrt_real_inner]
  have hni : ∀ b, ‖e.symm b‖ = (√κ)⁻¹ * ‖b‖ := fun b => by
    conv_rhs => rw [← e.apply_symm_apply b, hn]
    rw [inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr hκ)]
  let L : S →L[ℝ] S' := e.toLinearMap.mkContinuous √κ fun a => (hn a).le
  let L' : S' →L[ℝ] S := e.symm.toLinearMap.mkContinuous (√κ)⁻¹ fun b => (hni b).le
  refine ⟨fun a b => ?_, fun C u hu hTu => ?_, fun k u hu hk => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [hTT, hTT, he, he]
    exact congrArg (κ * ·) (hT.isSymmetric a b)
  · obtain ⟨φ, hφ, hcau⟩ := hT.exists_cauchySeq_subseq ((√κ)⁻¹ * C) (fun n => e.symm (u n))
      (fun n => by
        rw [hni]
        exact mul_le_mul_of_nonneg_left (hu n) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (fun n => by
        have h : e.symm (T' (u n)) = T (e.symm (u n)) := by
          conv_lhs => rw [← e.apply_symm_apply (u n), hTT, e.symm_apply_apply]
        rw [← h, hni]
        exact mul_le_mul_of_nonneg_left (hTu n) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    refine ⟨φ, hφ, ?_⟩
    have h := L.uniformContinuous.comp_cauchySeq hcau
    have hLL : (L ∘ ((fun n => e.symm (u n)) ∘ φ)) = u ∘ φ :=
      funext fun n => e.apply_symm_apply (u (φ n))
    rwa [hLL] at h
  · obtain ⟨a, ha⟩ := hT.exists_tendsto k (L' ∘ u) (L'.uniformContinuous.comp_cauchySeq hu)
      fun v => by
        have h : ∀ n, ⟪(L' ∘ u) n, T v - k • v⟫ =
            κ⁻¹ * ⟪u n, T' (e v) - k • e v⟫ := fun n => by
          conv_rhs => rw [hTT, ← map_smul, ← map_sub, ← e.apply_symm_apply (u n), he,
            inv_mul_cancel_left₀ hκ.ne']
          rfl
        simp only [h]
        simpa using (hk (e v)).const_mul κ⁻¹
    refine ⟨e a, ?_⟩
    have h := (L.continuous.tendsto a).comp ha
    have hLL : (L ∘ (L' ∘ u)) = u := funext fun n => e.apply_symm_apply (u n)
    rwa [hLL] at h

end SpectralFlow

end
