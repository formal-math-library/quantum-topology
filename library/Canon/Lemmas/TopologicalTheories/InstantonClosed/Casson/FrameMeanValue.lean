/-
The mean value inequality read in a frame.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Manifold.FrameCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The mean value inequality in a frame

Near each point of a manifold with a global frame the change of a function is bounded by a
constant times the bound of its derivatives along the fields of the frame.

## Main results

* `Manifold.exists_norm_sub_le_of_frameDeriv`: the inequality.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The mean value inequality in a frame.**  A point has a compact neighbourhood `K` inside a
given open set, a smaller one `V` and a constant `C`, so that derivatives along the frame bounded
by `B` on `K` bound the changes on `V` by `C B`. -/
theorem exists_norm_sub_le_of_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {U : Set M}
    (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (V K : Set M) (C : ℝ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ K ∧ K ⊆ U ∧ IsCompact K ∧ 0 ≤ C ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (B : ℝ), 0 ≤ B →
        (∀ y ∈ K, MDifferentiableAt I 𝓘(ℝ, F) f y) →
        (∀ y ∈ K, ∀ a, ‖frameDeriv e a f y‖ ≤ B) →
          ∀ y ∈ V, ∀ y' ∈ V, ‖f y - f y'‖ ≤ C * B := by
  set φ := extChartAt I x₀ with hφ
  set z₀ : E := φ x₀ with hz₀
  have htgt : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hcs : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm x₀
  have hW : IsOpen (φ.target ∩ φ.symm ⁻¹' U) := hcs.isOpen_inter_preimage htgt hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW z₀ ⟨mem_extChartAt_target x₀, by
    show φ.symm z₀ ∈ U
    rwa [hz₀, hφ, extChartAt_to_inv]⟩
  have hB : closedBall z₀ (ε / 2) ⊆ φ.target ∩ φ.symm ⁻¹' U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  -- the coefficients of the images of vectors of the chart
  let g : E × E → ι → ℝ := fun p j => he.coeff j _
    (tangentMapWithin 𝓘(ℝ, E) I φ.symm φ.target ⟨p.1, p.2⟩).2
  have hg : ContinuousOn g (φ.target ×ˢ univ) := by
    have h1 : ContinuousOn (tangentMapWithin 𝓘(ℝ, E) I φ.symm φ.target)
        (TotalSpace.proj ⁻¹' φ.target) :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀).continuousOn_tangentMapWithin (by simp)
        htgt.uniqueMDiffOn
    exact (contMDiff_frame_coeff_totalSpace he).continuous.comp_continuousOn
      (h1.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.continuousOn
        fun p hp => hp.1)
  obtain ⟨C₀, hC₀⟩ := ((isCompact_closedBall z₀ (ε / 2)).prod (isCompact_closedBall (0 : E) 1)
    ).exists_bound_of_continuousOn (hg.mono (prod_mono (fun z hz => (hB hz).1) (subset_univ _)))
  set L : ℝ := max C₀ 0 * Fintype.card ι with hL
  refine ⟨φ.source ∩ φ ⁻¹' ball z₀ (ε / 2), φ.symm '' closedBall z₀ (ε / 2), L * ε,
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self (half_pos hε)⟩,
    fun y hy => ⟨φ y, ball_subset_closedBall hy.2, φ.left_inv hy.1⟩,
    image_subset_iff.2 fun z hz => (hB hz).2,
    (isCompact_closedBall _ _).image_of_continuousOn (hcs.mono fun z hz => (hB hz).1),
    mul_nonneg (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) hε.le,
    fun {F} _ _ f B hB0 hmd hbd y hy y' hy' => ?_⟩
  -- the derivative in the chart
  let D : E → E →L[ℝ] F := fun z =>
    (mfderiv I 𝓘(ℝ, F) f (φ.symm z)).comp (mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target z)
  have hder : ∀ z ∈ closedBall z₀ (ε / 2),
      HasFDerivWithinAt (f ∘ φ.symm) (D z) (closedBall z₀ (ε / 2)) z := fun z hz => by
    have hs : HasMFDerivWithinAt 𝓘(ℝ, E) I φ.symm φ.target z
        (mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target z) :=
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀) z (hB hz).1).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt
    have h := (hmd _ (mem_image_of_mem _ hz)).hasMFDerivAt.comp_hasMFDerivWithinAt z hs
    exact (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h).mono fun w hw => (hB hw).1
  have hLB : 0 ≤ L * B := mul_nonneg (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) hB0
  have hbound : ∀ z ∈ closedBall z₀ (ε / 2), ‖D z‖ ≤ L * B := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hLB fun v hv => ?_
    set w := mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target z v with hw
    have hexp : w = ∑ a, g (z, v) a • e a (φ.symm z) :=
      he.coeff_sum_eq (fun _ => w) (mem_univ (φ.symm z))
    have hDv : D z v = ∑ a, g (z, v) a • frameDeriv e a f (φ.symm z) := by
      show mfderiv I 𝓘(ℝ, F) f (φ.symm z) w = _
      rw [hexp, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    rw [hDv]
    refine (norm_sum_le_of_le (n := fun _ => max C₀ 0 * B) _ fun a _ => ?_).trans_eq ?_
    · rw [norm_smul]
      refine mul_le_mul ((norm_le_pi_norm (g (z, v)) a).trans ((hC₀ (z, v)
        ⟨hz, mem_closedBall_zero_iff.2 hv.le⟩).trans (le_max_left _ _)))
        (hbd _ (mem_image_of_mem _ hz) a) (norm_nonneg _) (le_max_right _ _)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hL]
      ring
  have h := (convex_closedBall z₀ (ε / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound
    (ball_subset_closedBall hy'.2) (ball_subset_closedBall hy.2)
  simp only [Function.comp_apply, φ.left_inv hy.1, φ.left_inv hy'.1] at h
  refine h.trans ?_
  have hd : ‖φ y - φ y'‖ ≤ ε := by
    rw [← dist_eq_norm]
    calc dist (φ y) (φ y') ≤ dist (φ y) z₀ + dist (φ y') z₀ := dist_triangle_right _ _ _
      _ ≤ ε := by linarith [mem_ball.1 hy.2, mem_ball.1 hy'.2]
  exact (mul_le_mul_of_nonneg_left hd hLB).trans_eq (mul_right_comm _ _ _)

end Manifold

end
