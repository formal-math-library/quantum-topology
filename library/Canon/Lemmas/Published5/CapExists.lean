/-
Caps in closed three-manifolds.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Published5.CapBall
import Canon.Lemmas.Published5.ConcentricNeck
import Canon.Lemmas.Published5.ReplaceMetric
import Canon.Lemmas.Published5.ShellNeck
import Canon.Published5.RicciSurgery.Cap

/-!
# Caps in closed three-manifolds

* `Published5.exists_metric_isCap`: every point of a three-manifold is the tip of a cap for some
  metric.
-/

open scoped Manifold ContDiff Pointwise RealInnerProductSpace
open Metric Riemannian Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Published5

open RicciSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ε : ℝ}

/-- Every point of a three-manifold with some metric is the tip of a rotationally symmetric cap for
another metric. Its scalar curvature is positive. -/
theorem exists_metric_isCap (h : RiemannianMetric 3 M) (x : M) (hε : 0 < ε) :
    ∃ (g : RiemannianMetric 3 M) (V : Set M)
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))), IsCap ε g x V e ∧
        Riemannian.ball g x (2 * ε⁻¹) ⊆ V ∪ e.source ∧
        V ∪ e.source ⊆ Riemannian.ball g x (2 * ε⁻¹ + 5) ∧
        ∃ K, IsCompact K ∧ V ∪ e.source ⊆ K ∧ ∀ y ∈ K, 0 < scalarCurvature g y := by
  have h1 : 1 < neckRadius ε :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hε) (Real.sqrt_pos.2 two_pos))
  have h0 : 0 < neckRadius ε := one_pos.trans h1
  set ρ := neckRadius ε
  have hρ2 : 1 < ρ ^ 2 := one_lt_pow₀ h1 two_ne_zero
  obtain ⟨f, hf, rfl, hfR⟩ := exists_chart_closedBall_subset (E := EuclideanSpace ℝ (Fin 3)) x
    (3 * ρ ^ 2)
  obtain ⟨F, hF, -⟩ := exists_metric_replace h hf (r := 2 * ρ ^ 2) (R := 3 * ρ ^ 2) (by positivity)
    (by linarith) hfR
  have hψ := contDiff_closing one_pos zero_le_two
  obtain ⟨G, hG⟩ := exists_metric_capFactor (E := EuclideanSpace ℝ (Fin 3)) hψ
  have hg (y) (hy : y ∈ ball 0 (2 * ρ ^ 2)) :
      chartMetric (F G).inner f y = radialMetric (capFactor (closing 1 2)) y :=
    (hF G y hy).trans (hG y)
  have hfB : ball 0 (2 * ρ ^ 2) ⊆ f.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hfR
  have hfb : ball 0 (ρ ^ 2) ⊆ f.target := (Metric.ball_subset_ball (by linarith)).trans hfB
  have hf1 : closedBall 0 1 ⊆ f.target := (closedBall_subset_ball hρ2).trans hfb
  have hfs (y) (hy : y ∈ f.target) := Manifold.isLocalDiffeomorphAt_chart_symm hf hy
  -- the cap and the neck together
  obtain ⟨c, hc, hct, hcs, hcj, -⟩ := exists_chart_of_injOn (isOpen_ball (x := 0) (ε := ρ ^ 2))
    (fun y => hfs y (hfb y.2)) (f.symm.injOn.mono hfb)
  -- the neck
  obtain ⟨z, e, he, hes⟩ := exists_isNeck_shell (g := F G) hf hε hfb fun y hy hy1 => by
    rw [hg y (Metric.ball_subset_ball (by linarith) hy)]
    ext u v
    rw [radialMetric_apply, capFactor_closing_eq (one_le_pow₀ hy1)]
    rfl
  have hes' : e.source = c.source \ f.symm '' closedBall 0 1 := by
    rw [hes, hcs, (f.symm.injOn.mono hfb).image_sdiff_subset (closedBall_subset_ball hρ2)]
  have hUe : f.symm '' closedBall 0 1 ∪ e.source = c.source := by
    rw [hes', union_sdiff_cancel (hcs ▸ image_mono (closedBall_subset_ball hρ2))]
  have hcg (y) (hy : y ∈ c.target) :
      chartMetric (F G).inner c y = radialMetric (capFactor (closing 1 2)) y := by
    rw [hct] at hy
    rw [← hg y (Metric.ball_subset_ball (by linarith) hy)]
    ext u v
    change (F G).inner (c.symm y) (mfderiv (𝓡 3) (𝓡 3) c.symm y u)
      (mfderiv (𝓡 3) (𝓡 3) c.symm y v) = _
    rw [hcj]
    rfl
  have hV : IsCompact (f.symm '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (f.continuousOn_symm.mono hf1)
  refine ⟨F G, f.symm '' closedBall 0 1, e, ⟨.inl ⟨(f.symm.homeomorphOfImageSubsetSource hf1
    rfl).symm⟩, ⟨z, he⟩, ?_, hUe ▸ c.open_source, ?_⟩, ?_, ?_, ?_⟩
  · rw [hes']
    exact inter_closure_sdiff hV.isClosed c.open_source (hUe ▸ subset_union_left)
  · exact interior_maximal (image_mono ball_subset_closedBall)
      (f.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hf1))
      (mem_image_of_mem _ (mem_ball_self one_pos))
  · rw [hUe, ← hcj]
    exact ball_subset_source_of_eq_cap hc hct hcg
  · rw [hUe, ← hcj]
    exact source_subset_ball_of_eq_cap hε hc hct hcg
  · refine ⟨f.symm '' closedBall 0 (ρ ^ 2), (isCompact_closedBall _ _).image_of_continuousOn
      (f.continuousOn_symm.mono ((closedBall_subset_ball (by linarith)).trans hfB)),
      (hUe.trans hcs).subset.trans (image_mono ball_subset_closedBall), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyB : y ∈ ball 0 (2 * ρ ^ 2) := closedBall_subset_ball (by linarith) hy
    have := scal_eq_of_chartMetric_eq (F G) hf (f.map_target (hfB hyB))
      (isMetricOn_radialMetric isOpen_ball (fun _ _ => (contDiff_capFactor hψ).contDiffAt)
        fun _ _ => capFactor_pos _ _) ((f.right_inv (hfB hyB)).symm ▸ hyB) hg
    rw [f.right_inv (hfB hyB)] at this
    rw [scalarCurvature, sum_inv_gram_mul_ricciTensor, this]
    exact scal_capFactor_pos hψ one_pos le_rfl .rfl

end Published5
