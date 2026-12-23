import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Small Lipschitz perturbations

On a convex set a bound on the slope at each point is a Lipschitz bound, and a perturbation of the
identity with small Lipschitz constant is a homeomorphism.
-/

open Set Filter
open scoped Topology NNReal

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- On a convex set, a map whose slope at each point is bounded nearby has that Lipschitz
constant. -/
theorem norm_sub_le_of_eventually_le {s : Set E} (hs : Convex ℝ s) {f : E → F} {L : ℝ}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, ‖f y - f x‖ ≤ L * ‖y - x‖) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  have hf : ContinuousOn f s := fun z hz ↦ by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (h z hz) ?_
    have : Tendsto (fun y ↦ L * ‖y - z‖) (𝓝 z) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := z))).norm.const_mul L).tendsto z
    exact this.mono_left nhdsWithin_le_nhds
  let γ : ℝ → E := fun t ↦ AffineMap.lineMap x y t
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  have hmem : MapsTo γ (Icc 0 1) s := fun t ht ↦ hs.lineMap_mem hx hy ht
  set S := {t : ℝ | ‖f (γ t) - f x‖ ≤ L * ‖y - x‖ * t} with hS
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    rw [inter_comm, hS]
    exact isClosed_Icc.isClosed_le (((hf.comp hγ.continuousOn hmem).sub continuousOn_const).norm)
      (continuousOn_const.mul continuousOn_id)
  have key : Icc (0 : ℝ) 1 ⊆ S := hclosed.Icc_subset_of_forall_exists_gt
    (by simp [hS, γ]) fun t ht u hu ↦ by
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht.2
      have hev : ∀ᶠ t' in 𝓝[Icc 0 1] t, ‖f (γ t') - f (γ t)‖ ≤ L * ‖γ t' - γ t‖ :=
        (tendsto_nhdsWithin_iff.2 ⟨(hγ.tendsto t).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall hmem⟩).eventually (h _ (hmem ht'))
      have hle : 𝓝[>] t ≤ 𝓝[Icc 0 1] t :=
        (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT_of_mem ht.2))
      obtain ⟨t', h₁, ⟨htt', ht'u⟩⟩ := ((hev.filter_mono hle).and (Ioc_mem_nhdsGT hu)).exists
      refine ⟨t', ?_, htt', ht'u⟩
      have hd : ‖γ t' - γ t‖ = (t' - t) * ‖y - x‖ := by
        simp only [γ, AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, ← sub_smul]
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (le_of_lt htt'))]
      have h₀ : ‖f (γ t) - f x‖ ≤ L * ‖y - x‖ * t := ht.1
      calc ‖f (γ t') - f x‖ ≤ ‖f (γ t') - f (γ t)‖ + ‖f (γ t) - f x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * ((t' - t) * ‖y - x‖) + L * ‖y - x‖ * t := add_le_add (hd ▸ h₁) h₀
        _ = L * ‖y - x‖ * t' := by ring
  simpa [hS, γ] using key (right_mem_Icc.2 zero_le_one)

variable [CompleteSpace E]

/-- The identity perturbed by a map with Lipschitz constant less than one is a homeomorphism. -/
theorem exists_homeomorph_add_of_lipschitzWith {G : E → E} {δ : ℝ≥0} (hG : LipschitzWith δ G)
    (hδ : δ < 1) : ∃ Θ : E ≃ₜ E, ∀ x, Θ x = x + G x := by
  have happ : ApproximatesLinearOn (fun x ↦ x + G x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ δ := fun x _ y _ ↦ by
    simpa [add_sub_add_comm] using hG.norm_sub_le x y
  have hc : Subsingleton E ∨ δ <
      (‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊)⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      simpa using hδ
  exact ⟨happ.toHomeomorph _ hc, fun _ ↦ rfl⟩

end Canon
