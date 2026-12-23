import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# A continuous Riemannian metric on the flat circle that is not smooth

On the circle `ℝ / ℤ` there is a Riemannian metric of class `C⁰` for which the square of the
length of the unit coordinate vector field is not a smooth function.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

open Bundle

/-- The conformal factor of the rough metric of the circle: one plus the distance of the point
to the neutral element, a continuous function with a corner at the neutral element. -/
def roughFactor (q : FlatTorus 1) : ℝ := 1 + ‖(q 0 : AddCircle (1 : ℝ))‖

/-- The conformal factor of the rough metric is at least one. -/
theorem one_le_roughFactor (q : FlatTorus 1) : 1 ≤ roughFactor q :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The conformal factor of the rough metric is continuous. -/
theorem continuous_roughFactor : Continuous roughFactor :=
  continuous_const.add (continuous_norm.comp (continuous_apply (0 : Fin 1)))

/-- Near the origin of the line, the conformal factor of the rough metric is one plus the absolute
value of the coordinate. -/
theorem roughFactor_proj {x : EuclideanSpace ℝ (Fin 1)} (hx : |x 0| ≤ 1 / 2) :
    roughFactor (proj x) = 1 + |x 0| := by
  have h : ‖((x 0 : ℝ) : AddCircle (1 : ℝ))‖ = |x 0| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using hx)
  exact congrArg (fun t => 1 + t) h

set_option backward.isDefEq.respectTransparency false in
/-- A Riemannian metric of class `C⁰` on the circle: the flat metric multiplied by the conformal
factor `roughFactor`, which has a corner. -/
def roughMetric : ContMDiffRiemannianMetric (𝓡 1) 0 (EuclideanSpace ℝ (Fin 1))
    (fun q : FlatTorus 1 => TangentSpace (𝓡 1) q) where
  inner q := roughFactor q • innerForm 1
  symm q v w := congrArg (fun t => roughFactor q * t)
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).symm 0 v w)
  pos q v hv := mul_pos (lt_of_lt_of_le one_pos (one_le_roughFactor q))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).pos 0 v hv)
  isVonNBounded q :=
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).isVonNBounded 0).subset
      fun v (hv : roughFactor q * innerForm 1 v v < 1) =>
        lt_of_le_of_lt (le_mul_of_one_le_left
          (real_inner_self_nonneg (F := EuclideanSpace ℝ (Fin 1)) (x := v))
          (one_le_roughFactor q)) hv
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hc : ContMDiffAt (𝓡 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0
        (fun y : FlatTorus 1 => roughFactor y • innerForm 1) x :=
      (contMDiff_zero_iff.2 (continuous_roughFactor.smul continuous_const)).contMDiffAt
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 1)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy,
      fderiv_chart_transition hy (mem_chart_source _ y)]
    exact Or.inl rfl

/-- The rough metric is the flat metric multiplied by the conformal factor. -/
theorem roughMetric_inner (q : FlatTorus 1) (v w : EuclideanSpace ℝ (Fin 1)) :
    roughMetric.inner q v w = roughFactor q * inner ℝ v w :=
  rfl

/-- For the rough metric, the square of the length of the coordinate vector field is the
conformal factor. -/
theorem roughMetric_inner_torusFrame (q : FlatTorus 1) :
    roughMetric.inner q (torusFrame 0 q) (torusFrame 0 q) = roughFactor q := by
  rw [torusFrame_apply, roughMetric_inner]
  simp

/-- The conformal factor of the rough metric is not a smooth function on the circle: it has a
corner at the neutral element. -/
theorem not_contMDiff_roughFactor : ¬ ContMDiff (𝓡 1) 𝓘(ℝ) ∞ roughFactor := by
  intro h
  have h1 : ContDiff ℝ ∞ (roughFactor ∘ proj) := (contMDiff_iff_contDiff_comp_proj _).1 h
  have hl : DifferentiableAt ℝ (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) 0 :=
    differentiableAt_euclidean.2 fun i => by
      have hi : i = 0 := Subsingleton.elim i 0
      simp [hi]
  have h2 : DifferentiableAt ℝ
      (fun t : ℝ => roughFactor (proj (EuclideanSpace.single (0 : Fin 1) t))) 0 :=
    ((h1.differentiable (by simp)).differentiableAt
      (x := EuclideanSpace.single (0 : Fin 1) (0 : ℝ))).comp 0 hl
  have h3 : DifferentiableAt ℝ (fun t : ℝ => 1 + |t|) 0 := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have ht' : |t| ≤ 1 / 2 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ht.le
    rw [roughFactor_proj (by simpa using ht')]
    simp
  exact not_differentiableAt_abs_zero (by simpa using h3.const_add (-1))

/-- There is a continuous Riemannian metric on the circle `ℝ / ℤ` for which the square of the
length of the coordinate vector field is not a smooth function. -/
theorem exists_continuousMetric_not_contMDiff :
    ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 1) 0 (EuclideanSpace ℝ (Fin 1))
        (fun q : FlatTorus 1 => TangentSpace (𝓡 1) q),
      ¬ ContMDiff (𝓡 1) 𝓘(ℝ) ∞
        (fun q : FlatTorus 1 => g.inner q (torusFrame 0 q) (torusFrame 0 q)) := by
  refine ⟨roughMetric, fun h => not_contMDiff_roughFactor ?_⟩
  have he : (fun q : FlatTorus 1 => roughMetric.inner q (torusFrame 0 q) (torusFrame 0 q)) =
      roughFactor := funext roughMetric_inner_torusFrame
  rwa [he] at h

end Manifold.FlatTorus
