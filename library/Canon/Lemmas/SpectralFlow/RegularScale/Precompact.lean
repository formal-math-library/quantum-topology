/-
A sequence bounded in every order of the scale has a subsequence that is Cauchy in every order.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.SpectralFlow.RegularScale.Completion

/-!
# Precompactness in all orders

Order `m + 1` is compact in order `m`, so a sequence of sections bounded in every order has, by a
diagonal argument, a subsequence that is Cauchy in every order.

## Main results

* `SpectralFlow.SolvableOperator.exists_subseq_cauchySeq_embed`: the subsequence.
-/

open Module Filter UniformSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- **Precompactness.**  A sequence bounded in every order has a subsequence that is Cauchy in
every order. -/
theorem exists_subseq_cauchySeq_embed {p : ℕ → S}
    (hp : ∀ m, ∃ C, ∀ n, ‖(hT.shiftEquiv ^ m) (p n)‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, CauchySeq fun n => hT.embed m (p (φ n)) := by
  refine SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => CauchySeq fun n => hT.embed m (p (φ n))) (fun m φ _ => ?_)
    fun m φ φ' σ h hσ he => ?_
  · obtain ⟨C, hC⟩ := hp m
    obtain ⟨D, hD⟩ := hp (m + 1)
    obtain ⟨ψ, hψ, hc⟩ := hT.exists_cauchySeq_subseq (max C (D + |hT.shiftConst| * C))
      (fun n => (hT.shiftEquiv ^ m) (p (φ n))) (fun n => (hC _).trans (le_max_left _ _))
      fun n => by
        set v := (hT.shiftEquiv ^ m) (p (φ n)) with hv
        have h1 : T v = hT.shiftEquiv v + hT.shiftConst • v := by
          rw [hT.shiftEquiv_apply, sub_add_cancel]
        have h2 : hT.shiftEquiv v = (hT.shiftEquiv ^ (m + 1)) (p (φ n)) := by
          rw [hv, pow_succ', LinearEquiv.mul_apply]
        rw [h1]
        refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (le_max_right _ _))
        · exact h2 ▸ hD _
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    refine ⟨ψ, hψ, ?_⟩
    have he : (fun n => hT.embed m (p ((φ ∘ ψ) n))) =
        ((↑) : S → Completion S) ∘ ((fun n => (hT.shiftEquiv ^ m) (p (φ n))) ∘ ψ) :=
      funext fun n => hT.embed_apply m _
    rw [he]
    exact hc.map (Completion.uniformContinuous_coe S)
  · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h
    refine ((hz.comp hσ).congr' ?_).cauchySeq
    filter_upwards [he] with n hn
    simp [hn]

end SpectralFlow.SolvableOperator
