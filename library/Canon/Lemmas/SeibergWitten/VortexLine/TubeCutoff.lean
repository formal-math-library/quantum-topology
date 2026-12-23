/-
Cut-off functions of small tubes about a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Massive
import Canon.Lemmas.SeibergWitten.VortexLine.TubeBump

/-!
# Cut-off functions of small tubes

A function that is one at distance at most `R / ρ` from a closed orbit and vanishes at distance
`2 R / ρ` has derivatives of size `ρ / R`. The extended Hessian of its product with a field is its
product with the extended Hessian of the field up to such terms.

## Main results

* `SeibergWitten.VortexLine.LinearTube.exists_cutoff`: the functions.
* `SeibergWitten.VortexLine.norm_sliceOperator_smul_le`: products with such functions.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

include he in
/-- **Cut-off functions** of the tubes of radius `R / ρ`, for large `ρ`. -/
theorem LinearTube.exists_cutoff [T2Space Y] (T : LinearTube e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 0 < R → ∀ᶠ ρ in Filter.atTop, ∃ χ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧
      (∀ y ∈ T.image (R / ρ), χ y = 1) ∧ (∀ y ∉ T.image (2 * R / ρ), χ y = 0) ∧
      (∀ y, |χ y| ≤ 1) ∧ ∀ k y, |frameDeriv e k χ y| ≤ C * (ρ / R) := by
  obtain ⟨C, hC, h⟩ := T.exists_norm_frameDeriv_bump_le he
  refine ⟨C, hC, fun R hR => ?_⟩
  have h1 : Filter.Tendsto (fun ρ : ℝ => 2 * R / ρ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  filter_upwards [Filter.eventually_gt_atTop 0, h1.eventually (gt_mem_nhds T.radius_pos)]
    with ρ hρ hρR
  have hr : 0 < R / ρ := div_pos hR hρ
  rw [mul_div_assoc] at hρR ⊢
  exact ⟨T.bump (R / ρ), T.contMDiff_bump he hr hρR, fun y => T.bump_eq_one hr (by linarith),
    fun y => T.bump_eq_zero hr, fun y => abs_le.2 ⟨by linarith [(T.bump_mem_Icc (r := R / ρ) y).1],
      (T.bump_mem_Icc y).2⟩, fun k y => (h _ hr hρR k y).trans_eq (by
        rw [div_div_eq_mul_div, mul_div_assoc])⟩

variable {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The extended Hessian of a product with a function. -/
theorem sliceOperator_smul (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) {A : Y → ℝ}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) (V : FrameFields he SpinorPair) (y : Y) :
    sliceOperator hn isSmoothMap_zero hw (.mk he (fun y => A y • V y) (hA.smul V.contMDiff)) y =
      A y • sliceOperator hn isSmoothMap_zero hw V y +
        ∑ k, frameDeriv e k A y • sliceSymbol k (V y) := by
  have h1 : ∀ k, frameDeriv e k (fun y => A y • V y) y =
      A y • frameDeriv e k V y + frameDeriv e k A y • V y := fun k =>
    frameDeriv_fun_smul e k (hA.mdifferentiableAt (by simp))
      (V.contMDiff.mdifferentiableAt (by simp))
  rw [coe_sliceOperator_zero, coe_sliceOperator_zero, systemApply, systemApply, FrameFields.coe_mk]
  simp only [h1, map_add, map_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The extended Hessian of the product of a field with a function in square mean. -/
theorem meanNorm_sliceOperator_smul_add_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {w : MonopoleFloer.Field Y}
    (hw : IsSmoothField w) {A : Y → ℝ} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A)
    (V : FrameFields he SpinorPair) {m m' : Y → SpinorPair} (hm : Continuous m)
    (hm' : Continuous m') {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ y, |A y| ≤ 1)
    (h2 : ∀ k y, ‖frameDeriv e k A y‖ ≤ c) :
    meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw
        (.mk he (fun y => A y • V y) (hA.smul V.contMDiff)) y + m' y) ≤
      meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw V y + m y) +
        meanNorm e (fun y => m' y - A y • m y) + 3 * c * ‖V‖ := by
  have hL := (sliceOperator hn isSmoothMap_zero hw V).contMDiff.continuous.add hm
  have hS : Continuous fun y => ∑ k, frameDeriv e k A y • sliceSymbol k (V y) :=
    continuous_finsetSum _ fun k _ => (contMDiff_frameDeriv' he k hA).continuous.smul
      ((sliceSymbol k).continuous.comp V.contMDiff.continuous)
  have h3 : (fun y => sliceOperator hn isSmoothMap_zero hw
      (.mk he (fun y => A y • V y) (hA.smul V.contMDiff)) y + m' y) =
      ((fun y => A y • (sliceOperator hn isSmoothMap_zero hw V y + m y)) +
        fun y => m' y - A y • m y) + fun y => ∑ k, frameDeriv e k A y • sliceSymbol k (V y) :=
    funext fun y => by
      rw [sliceOperator_smul hn hw hA]
      simp only [Pi.add_apply, smul_add]
      abel
  rw [h3, V.norm_eq]
  refine (meanNorm_add_le he ((hA.continuous.smul hL).add (hm'.sub (hA.continuous.smul hm)))
    hS).trans (add_le_add ((meanNorm_add_le he (hA.continuous.smul hL)
      (hm'.sub (hA.continuous.smul hm))).trans (add_le_add ?_ le_rfl)) ?_)
  · refine (meanNorm_le_mul he hL zero_le_one fun y => ?_).trans_eq (one_mul _)
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)
  · refine meanNorm_le_mul he V.contMDiff.continuous (by positivity) fun y => ?_
    refine (norm_sum_le_of_le _ (n := fun _ => c * ‖V y‖) fun k _ => ?_).trans_eq ?_
    · rw [norm_smul, norm_sliceSymbol]
      exact mul_le_mul_of_nonneg_right (h2 k y) (norm_nonneg _)
    · simp [mul_assoc]

/-- **The extended Hessian of the product of a field with a cut-off function.** -/
theorem norm_sliceOperator_smul_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) (V : FrameFields he SpinorPair) {χ : Y → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (h1 : ∀ y, |χ y| ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (hχ' : ∀ k y, |frameDeriv e k χ y| ≤ K) :
    ‖sliceOperator hn isSmoothMap_zero hw (.mk he (fun y => χ y • V y) (hχ.smul V.contMDiff))‖ ≤
      ‖sliceOperator hn isSmoothMap_zero hw V‖ + 3 * K * ‖V‖ := by
  have h2 := meanNorm_sliceOperator_smul_add_le hn hw hχ V (m := fun _ => 0) (m' := fun _ => 0)
    continuous_const continuous_const hK h1 hχ'
  simp only [add_zero, smul_zero, sub_zero] at h2
  rw [FrameFields.norm_eq, (sliceOperator hn isSmoothMap_zero hw V).norm_eq]
  exact h2.trans_eq (congrArg (· + _) ((congrArg _ meanNorm_zero).trans (add_zero _)))

end SeibergWitten.VortexLine
