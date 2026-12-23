/-
Functions and cut-offs on small balls of a chart.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.LocalPrimitive
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Small balls of a chart

Functions with bounded derivatives along a frame satisfy a Lipschitz condition in a chart, and
there are cut-offs on balls of radius `t` with derivatives bounded by a multiple of `1 / t`.  The
multiples depend on the chart and the frame only.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_norm_comp_symm_sub_le`
* `SeibergWitten.FlowAsymptotics.exists_chartCutoff`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Functions with bounded derivatives are Lipschitz in a chart**. -/
theorem exists_norm_comp_symm_sub_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (x₀ : Y) {p : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hs : Metric.closedBall p s ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ∀ (q) (t B : ℝ),
      Metric.ball q t ⊆ Metric.closedBall p s →
        (∀ y ∈ chartPatch (𝓡 3) x₀ q t, ∀ k, ‖frameDeriv e k f y‖ ≤ B) →
          ∀ x ∈ Metric.ball q t, ∀ x' ∈ Metric.ball q t,
            ‖f ((extChartAt (𝓡 3) x₀).symm x) - f ((extChartAt (𝓡 3) x₀).symm x')‖ ≤
              C * B * ‖x - x'‖ := by
  choose c hc hcv using fun j : Fin 3 =>
    SobolevEmbedding.exists_coordinates he x₀ (EuclideanSpace.single j (1 : ℝ))
  have hb (j i : Fin 3) : ∃ A, ∀ x ∈ Metric.closedBall p s, ‖c j i x‖ ≤ A :=
    (isCompact_closedBall p s).exists_bound_of_continuousOn ((hc j i).continuousOn.mono hs)
  choose A hA using hb
  set A' : ℝ := ∑ j, ∑ i, |A j i|
  refine ⟨A', by positivity, fun f hf q t B hq hB x hx x' hx' => ?_⟩
  have hS {z} (hz : z ∈ Metric.ball q t) : z ∈ (extChartAt (𝓡 3) x₀).target := hs (hq hz)
  have hd {z} (hz : z ∈ Metric.ball q t) :
      DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 3) x₀).symm) z :=
    ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds (hS hz))).differentiableAt (by simp)
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hd hz) (fun z hz => ?_)
    (convex_ball q t) hx' hx
  have hzy : (extChartAt (𝓡 3) x₀).symm z ∈ chartPatch (𝓡 3) x₀ q t :=
    ⟨(extChartAt (𝓡 3) x₀).map_target (hS hz),
      by rwa [mem_preimage, (extChartAt (𝓡 3) x₀).right_inv (hS hz)]⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hzy 0)
  set L := fderiv ℝ (f ∘ (extChartAt (𝓡 3) x₀).symm) z
  have h1 (j : Fin 3) : ‖L (EuclideanSpace.single j (1 : ℝ))‖ ≤ ∑ i, |A j i| * B := by
    rw [← hcv j z (hS hz), map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_smul, norm_smul]
    refine mul_le_mul ((hA j i z (hq hz)).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
    rw [fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ (hS hz)
      ((hf _).mdifferentiableAt (by simp))]
    exact hB _ hzy i
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h2 : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h2, map_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul ((h1 j).trans_eq (Finset.sum_mul _ _ _).symm) (PiLp.norm_apply_le v j)
    (norm_nonneg _) (by positivity)

/-- **Cut-offs on small balls of a chart**. -/
theorem exists_chartCutoff [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (x₀ : Y) {p : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hs : Metric.closedBall p s ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q) (t : ℝ), 0 < t → Metric.ball q (2 * t) ⊆ Metric.closedBall p s →
      ∃ φ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧ (∀ y, φ y ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall q t, φ ((extChartAt (𝓡 3) x₀).symm x) = 1) ∧
          tsupport φ ⊆ chartPatch (𝓡 3) x₀ q (2 * t) ∧ ∀ k y, |frameDeriv e k φ y| ≤ C / t := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨D, hD⟩ := (b.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  have hX (k : Fin 3) := (isCompact_closedBall p s).exists_bound_of_continuousOn
    ((contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he k)
      x₀).continuousOn.mono hs)
  choose A hA using hX
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set A' : ℝ := ∑ k, |A k|
  refine ⟨D * A', by positivity, fun q t ht hq => ?_⟩
  set S := (extChartAt (𝓡 3) x₀).symm
  have hqS : Metric.closedBall q (3 / 2 * t) ⊆ (extChartAt (𝓡 3) x₀).target :=
    (Metric.closedBall_subset_ball (by linarith)).trans (hq.trans hs)
  set h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => b (t⁻¹ • (x - q))
  have hh : ContDiff ℝ ∞ h := hb.comp ((contDiff_id.sub contDiff_const).const_smul t⁻¹)
  have hsupp : Function.support h ⊆ Metric.closedBall q (3 / 2 * t) := fun x hx => by
    have h1 : t⁻¹ • (x - q) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) := by
      rw [← b.support_eq]
      exact hx
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht] at h1
    rw [mem_closedBall_iff_norm]
    linarith
  have htsupp : tsupport h ⊆ Metric.closedBall q (3 / 2 * t) :=
    closure_minimal hsupp Metric.isClosed_closedBall
  obtain ⟨φ, hφ, -, hφs, hφh⟩ := SobolevEmbedding.exists_test_function (I := 𝓡 3) x₀ hh
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp)
    (htsupp.trans hqS)
  have hφ0 {y} (hy : y ∈ (extChartAt (𝓡 3) x₀).source) : φ y = h (extChartAt (𝓡 3) x₀ y) := by
    rw [← hφh _ ((extChartAt (𝓡 3) x₀).map_source hy), (extChartAt (𝓡 3) x₀).left_inv hy]
  have hφt : tsupport φ ⊆ S '' Metric.closedBall q (3 / 2 * t) := by
    refine closure_minimal (fun y hy => ?_) (isCompact_image_closedBall x₀ hqS).isClosed
    have hys := hφs (subset_tsupport φ hy)
    refine ⟨extChartAt (𝓡 3) x₀ y, hsupp ?_, (extChartAt (𝓡 3) x₀).left_inv hys⟩
    rwa [Function.mem_support, ← hφ0 hys]
  refine ⟨φ, hφ, fun y => ?_, fun x hx => ?_, fun y hy => ?_, fun k y => ?_⟩
  · by_cases hy : y ∈ tsupport φ
    · rw [hφ0 (hφs hy)]
      exact ⟨b.nonneg, b.le_one⟩
    · rw [image_eq_zero_of_notMem_tsupport hy]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [hφh x (hqS (Metric.closedBall_subset_closedBall (by linarith) hx))]
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
      inv_mul_le_iff₀ ht, mul_one]
    exact mem_closedBall_iff_norm.1 hx
  · obtain ⟨x, hx, rfl⟩ := hφt hy
    refine ⟨(extChartAt (𝓡 3) x₀).map_target (hqS hx), ?_⟩
    rw [mem_preimage, (extChartAt (𝓡 3) x₀).right_inv (hqS hx)]
    exact Metric.closedBall_subset_ball (by linarith) hx
  · by_cases hy : y ∈ tsupport φ
    · obtain ⟨x, hx, rfl⟩ := hφt hy
      have hxT := hqS hx
      rw [frameDeriv, ← fderiv_comp_extChartAt_symm_chartVectorField (e k) x₀ hxT
        ((hφ _).mdifferentiableAt (by simp))]
      have hev : φ ∘ S =ᶠ[nhds x] h := by
        filter_upwards [(isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hxT] with z hz
          using hφh z hz
      have hd : fderiv ℝ h x = t⁻¹ • fderiv ℝ b (t⁻¹ • (x - q)) := by
        have h1 : HasFDerivAt (fun z => t⁻¹ • (z - q))
            (t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
          ((hasFDerivAt_id x).sub_const q).const_smul t⁻¹
        have h2 := ((hb.differentiable (by simp)) (t⁻¹ • (x - q))).hasFDerivAt.comp x h1
        refine HasFDerivAt.fderiv (h2.congr_fderiv ?_)
        ext v
        simp
      rw [hev.fderiv_eq, hd, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, div_eq_inv_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hD _) ?_ (norm_nonneg _) hD0) (by positivity)
      refine (hA k x (hq (Metric.closedBall_subset_ball (by linarith) hx))).trans
        ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun k => |A k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    · rw [frameDeriv_eq_zero_of_notMem_tsupport e k hy, abs_zero]
      positivity

end SeibergWitten.FlowAsymptotics
