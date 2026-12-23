/-
Replacing a Riemannian metric on a ball.
-/
import Canon.Lemmas.Riemannian.Geometrisation.GraftMetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Replacing a metric on a ball

* `Published5.exists_chart_closedBall_subset`: there are coordinates with values in large balls.
* `Published5.exists_metric_replace`: on a ball in some coordinates a Riemannian metric may be
  replaced by any other one.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric

namespace Published5

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Every point is the centre of coordinates whose values contain a given ball. -/
theorem exists_chart_closedBall_subset (x : M) (R : ℝ) : ∃ f ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
    f.symm 0 = x ∧ closedBall (0 : E) R ⊆ f.target := by
  let f := chartAt E x
  obtain ⟨η, hη, hf⟩ := Metric.isOpen_iff.1 f.open_target _ (f.map_source (mem_chart_source E x))
  have hR : 0 < |R| + 1 := by positivity
  let A : E ≃ₜ E := (Homeomorph.smulOfNeZero (η / (|R| + 1)) (div_pos hη hR).ne').trans
    (Homeomorph.addLeft (f x))
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul (η / (|R| + 1)))
  have hA' : ContDiff ℝ ∞ A.symm := (contDiff_const.add contDiff_id).const_smul (η / (|R| + 1))⁻¹
  have hs : (f.trans A.symm.toOpenPartialHomeomorph).source = f.source := by simp
  have ht : (f.trans A.symm.toOpenPartialHomeomorph).target = A ⁻¹' f.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact univ_inter _
  refine ⟨f.trans A.symm.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, fun y hy => ht ▸ hf ?_⟩
  · rw [hs]
    exact hA'.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x))
  · rw [ht]
    exact (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).comp
      hA.contMDiff.contMDiffOn fun y hy => hy
  · change f.symm (f x + (η / (|R| + 1)) • 0) = x
    rw [smul_zero, add_zero, f.left_inv (mem_chart_source E x)]
  · change f x + (η / (|R| + 1)) • y ∈ _
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ hR]
    have := (mem_closedBall_zero_iff.1 hy).trans (le_abs_self R)
    gcongr
    linarith

end Chart

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- A metric may be replaced on a ball in some coordinates by any metric of the ball, in such a way
that the result at a point depends only on the new metric at its coordinates. The metric does not
change outside a larger ball. -/
theorem exists_metric_replace (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hfR : closedBall 0 R ⊆ f.target) :
    ∃ F : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) →
      ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      (∀ G, ∀ y ∈ ball 0 r, chartMetric (F G).inner f y = G.inner y) ∧
      (∀ G G' x, (x ∈ f.source → G.inner (f x) = G'.inner (f x)) → (F G).inner x =
        (F G').inner x) ∧
      ∀ G, ∀ x ∉ f.symm '' closedBall 0 R, (F G).inner x = h.inner x := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨r, R, hr, hrR⟩
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f.symm f.symm.source :=
    contMDiffOn_symm_of_mem_maximalAtlas hf
  have hs' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f.symm.symm f.symm.target :=
    contMDiffOn_of_mem_maximalAtlas hf
  choose F hF hF' using fun G => exists_graft G h hs hs' χ.contDiff.contMDiff
    (fun _ => ⟨χ.nonneg, χ.le_one⟩) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) hfR
    fun a ha => χ.zero_of_le_dist (le_of_lt (not_le.1 ha))
  refine ⟨F, fun G y hy => ?_, fun G G' x hx => ?_, hF⟩
  · ext u v
    have := hF' G y (hfR (ball_subset_closedBall (ball_subset_ball hrR.le hy))) u v
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), sub_self, zero_mul, zero_add,
      one_mul] at this
    exact this
  · by_cases hL : x ∈ f.symm '' closedBall 0 R
    · obtain ⟨a, ha, rfl⟩ := hL
      have ha' := hfR ha
      rw [f.right_inv ha'] at hx
      have hmd : f.symm.MDifferentiable (𝓡 n) (𝓡 n) :=
        ⟨hs.mdifferentiableOn (by simp), hs'.mdifferentiableOn (by simp)⟩
      ext u v
      obtain ⟨u, rfl⟩ := hmd.mfderiv_surjective ha' u
      obtain ⟨v, rfl⟩ := hmd.mfderiv_surjective ha' v
      refine (hF' G a ha' u v).trans (Eq.trans ?_ (hF' G' a ha' u v).symm)
      rw [hx (f.map_target ha')]
    · rw [hF G x hL, hF G' x hL]

end Published5
