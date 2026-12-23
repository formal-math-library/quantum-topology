import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient

/-!
# Low critical points in Morse charts

The second derivative at the centre of a Morse chart is the diagonal form in other linear
coordinates, so in dimension three the centre is low exactly when the index is at most one.

## Main results

* `IsMorseChart.exists_chartHessian_eq`: the second derivative at the centre;
* `IsMorseChart.isLowCritical_iff`: low means index at most one.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- At the centre of a Morse chart the second derivative is the diagonal form pulled back by a
linear isomorphism. -/
theorem IsMorseChart.exists_chartHessian_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M} {i : ℕ}
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : IsMorseChart f p i φ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ u v,
      chartHessian (𝓡 n) f p u v = ∑ l, 2 * morseSign i l * A u l * A v l := by
  obtain ⟨hφ, hp, h0, -⟩ := id h
  set c := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas _ p)
  have hpc : p ∈ c.source := mem_chart_source _ p
  set ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := φ ∘ c.symm
  set ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := c ∘ φ.symm
  have hψ0 : ψ (c p) = 0 := by simp [ψ, c.left_inv hpc, h0]
  have hψ : ContDiffAt ℝ ∞ ψ (c p) := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _
    (contMDiffAt_of_mem_maximalAtlas hφ (by rwa [c.left_inv hpc]))
    (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hpc)))
  have hψ' : ContDiffAt ℝ ∞ ψ' (ψ (c p)) := by
    rw [hψ0, ← h0]
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas hc (by rwa [φ.left_inv hp]))
      (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hp)))
  have hnear : ∀ᶠ y in 𝓝 (c p), y ∈ c.target ∧ c.symm y ∈ φ.source :=
    (c.open_target.eventually_mem (c.map_source hpc)).and
      ((c.continuousAt_symm (c.map_source hpc)).eventually
        (φ.open_source.eventually_mem (by rwa [c.left_inv hpc])))
  have hid : ψ' ∘ ψ =ᶠ[𝓝 (c p)] id := hnear.mono fun y hy => by
    simp [ψ, ψ', φ.left_inv hy.2, c.right_inv hy.1]
  have hinj : Function.Injective (fderiv ℝ ψ (c p)) := by
    have := fderiv_comp (c p) (hψ'.differentiableAt (by simp)) (hψ.differentiableAt (by simp))
    rw [hid.fderiv_eq, fderiv_id] at this
    exact Function.LeftInverse.injective (g := fderiv ℝ ψ' (ψ (c p))) fun v =>
      (DFunLike.congr_fun this v).symm
  refine ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ (c p))
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2
      (LinearMap.surjective_of_injective (f := (fderiv ℝ ψ (c p)).toLinearMap) hinj)),
    fun u v => ?_⟩
  have hform : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) => f p + morseForm i w)
      (ψ (c p)) := (contDiff_const.add (ContDiff.sum fun l _ => contDiff_const.mul
        (((contDiff_piLp 2).1 contDiff_id l).pow 2))).contDiffAt
  have hd0 : fderiv ℝ (fun w => f p + morseForm i w) (ψ (c p)) = 0 := by
    rw [hψ0, (hasFDerivAt_morseForm i (f p) 0).fderiv]
    simp
  have hev : f ∘ (extChartAt (𝓡 n) p).symm =ᶠ[𝓝 (c p)]
      (fun w => f p + morseForm i w) ∘ ψ := hnear.mono fun y hy => by
    simpa [ψ, morseForm, c, extChartAt] using h.2.2.2 _ hy.2
  rw [chartHessian, show extChartAt (𝓡 n) p p = c p by simp [c, extChartAt],
    hev.fderiv.fderiv_eq,
    fderiv_fderiv_comp_apply hform (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hd0]
  simp only [ContinuousLinearEquiv.coeFn_ofBijective]
  set B := fderiv ℝ (fderiv ℝ fun w => f p + morseForm i w) (ψ (c p)) (fderiv ℝ ψ (c p) u)
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (fderiv ℝ ψ (c p) v), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, smul_eq_mul]
  simp only [B, fderiv_fderiv_morseForm]
  ring

/-- The centre of a Morse chart in dimension three is low exactly for index at most one. -/
theorem IsMorseChart.isLowCritical_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {p : M}
    {i : ℕ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (h : IsMorseChart f p i φ)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f p) : IsLowCritical f p ↔ i ≤ 1 := by
  obtain ⟨A, hA⟩ := h.exists_chartHessian_eq
  rw [isLowCritical_iff_le_one (h.isNondegenerateCriticalPoint hf).2.2.1 (i := min i 3)
    (min_le_right _ _) (A := A) fun v => by
      simp only [hA, morseForm, morseSign_min, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring]
  omega

end Canon

end
