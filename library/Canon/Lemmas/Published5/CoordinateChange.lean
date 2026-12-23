/-
Changes of coordinates between smooth embeddings with the same image.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Changes of coordinates on embedded manifolds

Two smooth embeddings of `ℝ^m` with the same image near a point differ by a local diffeomorphism.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

/-- Two smooth embeddings of `ℝ^m`, with the image of the second in the image of the first near a
point, differ by a local diffeomorphism. -/
theorem exists_partialDiffeomorph_of_isSmoothEmbedding {m : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {φ φ' : EuclideanSpace ℝ (Fin m) → V}
    (h : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ φ) (h' : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ φ')
    {x x' : EuclideanSpace ℝ (Fin m)} (hx : φ' x' = φ x)
    (hr : ∀ᶠ u in 𝓝 (φ x), u ∈ range φ' → u ∈ range φ) :
    ∃ Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ∞,
      x' ∈ Φ.source ∧ Φ x' = x ∧ φ' =ᶠ[𝓝 x'] φ ∘ Φ := by
  have hφ : ContDiff ℝ ∞ φ := h.contMDiff.contDiff
  have hφ' : ContDiff ℝ ∞ φ' := h'.contMDiff.contDiff
  -- a linear projection to the tangent space
  have hinj : Function.Injective (fderiv ℝ φ x) := by
    rw [← mfderiv_eq_fderiv]
    exact h.isImmersion.injective_mfderiv (by simp) x
  obtain ⟨π₀, hπ₀⟩ := (fderiv ℝ φ x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let π : V →L[ℝ] EuclideanSpace ℝ (Fin m) := LinearMap.toContinuousLinearMap π₀
  have hπφ : HasFDerivAt (π ∘ φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x := by
    refine (π.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.coe_injective hπ₀
  obtain ⟨Ψ, hxΨ, hΨ⟩ := isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun z => (π.contDiff.comp hφ).contDiffAt) hπφ Function.bijective_id
  have hΨx : π (φ' x') = Ψ x := by rw [hx]; exact hΨ hxΨ
  -- the second embedding in the coordinates of the first
  have hev : φ' =ᶠ[𝓝 x'] φ ∘ (Ψ.symm ∘ π ∘ φ') := by
    obtain ⟨W, hW, hWs⟩ := (h.isEmbedding.nhds_eq_comap x ▸ Ψ.open_source.mem_nhds hxΨ :
      Ψ.source ∈ comap φ (𝓝 (φ x)))
    have ht : Tendsto φ' (𝓝 x') (𝓝 (φ x)) := hx ▸ hφ'.continuous.continuousAt
    filter_upwards [ht.eventually hr, ht hW] with z hz hzW
    obtain ⟨y, hy⟩ := hz (mem_range_self z)
    have hys : y ∈ Ψ.source := hWs (by rw [mem_preimage, hy]; exact hzW)
    have h1 : π (φ' z) = Ψ y := by rw [← hy]; exact hΨ hys
    change φ' z = φ (Ψ.symm (π (φ' z)))
    rw [h1, ← hy]
    exact congrArg φ (Ψ.left_inv hys).symm
  have h0 : (Ψ.symm ∘ π ∘ φ') x' = x := by
    change Ψ.symm (π (φ' x')) = x
    rw [hΨx]
    exact Ψ.left_inv hxΨ
  have hsmooth : ∀ᶠ z in 𝓝 x', ContDiffAt ℝ ∞ (Ψ.symm ∘ π ∘ φ') z := by
    have h1 : Continuous (π ∘ φ') := π.continuous.comp hφ'.continuous
    filter_upwards [h1.continuousAt (Ψ.open_target.mem_nhds
      (by rw [Function.comp_apply, hΨx]; exact Ψ.map_source hxΨ))] with z hz
    exact (Ψ.symm.contMDiffOn.contDiffOn.contDiffAt (Ψ.open_target.mem_nhds hz)).comp z
      (π.contDiff.comp hφ').contDiffAt
  have hdiff := hsmooth.self_of_nhds.differentiableAt (by simp)
  have hbij : Function.Bijective (fderiv ℝ (Ψ.symm ∘ π ∘ φ') x') := by
    have h1 : Function.Injective (fderiv ℝ (Ψ.symm ∘ π ∘ φ') x') := by
      have h2 := h'.isImmersion.injective_mfderiv (by simp) x'
      rw [mfderiv_eq_fderiv, hev.fderiv_eq,
        fderiv_comp x' (hφ.differentiable (by simp) _) hdiff] at h2
      exact Function.Injective.of_comp h2
    exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩
  obtain ⟨Φ, hs, hΦ⟩ := isLocalDiffeomorphAt_of_hasFDerivAt_bijective hsmooth hdiff.hasFDerivAt hbij
  refine ⟨Φ, hs, (hΦ hs).symm.trans h0, ?_⟩
  filter_upwards [hev, Φ.open_source.mem_nhds hs] with z hz hzs
  exact hz.trans (congrArg φ (hΦ hzs))

/-- A smooth embedding of `ℝ^m` with another point as origin. -/
theorem isSmoothEmbedding_comp_add {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : EuclideanSpace ℝ (Fin m) → V}
    (hγ : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ γ) (y : EuclideanSpace ℝ (Fin m)) :
    IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ fun x => γ (y + x) := by
  refine ⟨isImmersion_of_injective_mfderiv (by simp)
    (hγ.contMDiff.contDiff.comp (contDiff_const.add contDiff_id)).contMDiff fun x => ?_,
    hγ.isEmbedding.comp (Homeomorph.addLeft y).isEmbedding⟩
  rw [mfderiv_eq_fderiv, fderiv_comp_add_left, ← mfderiv_eq_fderiv]
  exact hγ.isImmersion.injective_mfderiv (by simp) _

end Published5
