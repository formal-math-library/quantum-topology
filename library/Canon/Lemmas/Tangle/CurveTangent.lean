/-
A smooth curve that meets an embedded disk in points that accumulate is tangent to it.
-/
import Mathlib

/-!
# Curves in an embedded compact set

A curve that meets the image of an embedded compact set in points that accumulate is tangent to it.

## Main results

* `mem_range_fderiv_of_frequently_mem`: the velocity of the curve is in the image of the derivative.
-/

open Set Function Filter Topology
open scoped ContDiff

/-- A curve that meets the image of an embedded compact set in points that accumulate is tangent to
it. -/
theorem mem_range_fderiv_of_frequently_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : F → E} {γ : ℝ → E} {K : Set F} (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) {x₀ : F} {s₀ : ℝ}
    {v : E} (hinj : ∀ x ∈ K, f x = f x₀ → x = x₀) (hd : Injective (fderiv ℝ f x₀))
    (hγ : HasDerivAt γ v s₀) (h0 : γ s₀ = f x₀) (hmem : ∃ᶠ s in 𝓝[≠] s₀, γ s ∈ f '' K) :
    v ∈ range (fderiv ℝ f x₀) := by
  classical
  let A : Set ℝ := {s | γ s ∈ f '' K}
  let τ : ℝ → F := fun s => if h : γ s ∈ f '' K then h.choose else x₀
  have hτ : ∀ {s}, s ∈ A → τ s ∈ K ∧ f (τ s) = γ s := fun {s} (h : γ s ∈ f '' K) => by
    simp only [τ, dif_pos h]
    exact h.choose_spec
  have hAd : UniqueDiffWithinAt ℝ A s₀ := uniqueDiffWithinAt_iff_accPt.2
    (accPt_iff_frequently_nhdsNE.2 hmem)
  have hA : s₀ ∈ A := by
    by_contra h
    have h1 : IsClosed (f '' K) := (hK.image hf.continuous).isClosed
    exact hmem ((hγ.continuousAt.eventually_mem (h1.isOpen_compl.mem_nhds h)).filter_mono
      nhdsWithin_le_nhds)
  have hτ0 : Tendsto τ (𝓝[A] s₀) (𝓝 x₀) := by
    intro V hV
    obtain ⟨U, hUV, hU, htU⟩ := mem_nhds_iff.1 hV
    have h1 : IsClosed (f '' (K \ U)) := ((hK.diff hU).image hf.continuous).isClosed
    have h2 : ∀ᶠ s in 𝓝 s₀, γ s ∈ (f '' (K \ U))ᶜ := by
      refine hγ.continuousAt.eventually_mem (h1.isOpen_compl.mem_nhds ?_)
      rintro ⟨t, ht, e⟩
      exact ht.2 (hinj t ht.1 (e.trans h0) ▸ htU)
    refine ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono fun s ⟨h3, h4⟩ => ?_
    by_contra h5
    exact h3 ⟨τ s, ⟨(hτ h4).1, fun h6 => h5 (hUV h6)⟩, (hτ h4).2⟩
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] F, L ∘L fderiv ℝ f x₀ = .id ℝ F := by
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f x₀ : F →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.2 hd)
    exact ⟨L.toContinuousLinearMap, ContinuousLinearMap.ext fun x => LinearMap.congr_fun hL x⟩
  have hd : HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ := hf.contDiffAt.hasStrictFDerivAt (by simp)
  have hφ : HasStrictFDerivAt (fun x => L (f x))
      ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F) x₀ :=
    (L.hasStrictFDerivAt.comp x₀ hd).congr_fderiv hL
  have h2 : τ s₀ = x₀ := hinj _ (hτ hA).1 ((hτ hA).2.trans h0)
  have h1 : HasDerivWithinAt τ (L v) A s₀ := by
    have h3 : HasFDerivAt (hφ.localInverse _ _ _)
        ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F) (L (γ s₀)) :=
      h0 ▸ hφ.to_localInverse.hasFDerivAt
    have h4 : ∀ᶠ s in 𝓝[A] s₀, τ s = hφ.localInverse _ _ _ (L (γ s)) := by
      refine ((hτ0.eventually hφ.eventually_left_inverse).and self_mem_nhdsWithin).mono
        fun s ⟨h4, h5⟩ => ?_
      rw [(hτ h5).2] at h4
      exact h4.symm
    exact (h3.comp_hasDerivAt s₀ (L.hasFDerivAt.comp_hasDerivAt s₀
      hγ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem h4 hA
  have h4 : HasFDerivAt f (fderiv ℝ f x₀) (τ s₀) := h2 ▸ hd.hasFDerivAt
  exact ⟨L v, (hAd.eq_deriv _ hγ.hasDerivWithinAt ((h4.comp_hasDerivWithinAt s₀ h1).congr_of_mem
    (fun s hs => (hτ hs).2.symm) hA)).symm⟩
