/-
Two-jets near a metric of constant curvature have sectional curvature near the constant.
-/
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureBounds

/-!
# Curvature near a metric of constant curvature

* `Riemannian.eventually_abs_sectionalCurvature_sub_lt`: if metrics converge at a point with two
  derivatives to a metric of curvature `κ` there, then all their sectional curvatures at the point
  are eventually within any `η` of `κ`.
-/

open Set Filter Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 5

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {l : Filter ι} {G : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
  {U : Set E} {y : E} {κ η : ℝ}

/-- **The sectional curvature near a metric of constant curvature.** The bound holds for all
planes at once. -/
theorem eventually_abs_sectionalCurvature_sub_lt (hG : ∀ᶠ i in l, IsMetricOn (G i) U)
    (hg : IsMetricOn g U) (hy : y ∈ U)
    (hlim : Tendsto (fun i => metricJet2 (G i) y) l (𝓝 (metricJet2 g y)))
    (hκ : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ) (hη : 0 < η) :
    ∀ᶠ i in l, ∀ u v, LinearIndependent ℝ ![u, v] →
      |sectionalCurvature (G i) y u v - κ| < η := by
  have he : IsMetricOn (fun _ : E => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) U :=
    { isOpen := hg.isOpen
      contDiffOn := contDiffOn_const
      symm := fun _ u v => real_inner_comm v u
      pos := fun _ _ u hu => real_inner_self_pos.2 hu }
  let den : MetricJet2 E × E × E → ℝ := fun p =>
    p.1.1 p.2.1 p.2.1 * p.1.1 p.2.2 p.2.2 - p.1.1 p.2.1 p.2.2 ^ 2
  have hden : Continuous den := by
    fun_prop
  have hsec : ∀ {h : E → E →L[ℝ] E →L[ℝ] ℝ}, IsMetricOn h U → ∀ u v,
      sectionalCurvature h y u v =
        jetCurvatureForm (metricJet2 h y) u v / den (metricJet2 h y, u, v) := fun hh u v => by
    rw [sectionalCurvature, hh.apply_curvature_swap hy, neg_neg, hh.apply_curvature_eq_jet hy]
    rfl
  set S := {q : E × E | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ inner ℝ q.1 q.2 = (0 : ℝ)} with hSdef
  have hS : IsCompact S := by
    refine ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : E) 1)).of_isClosed_subset
      ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const))) fun q hq => ?_
    exact ⟨mem_closedBall_zero_iff.2 hq.1.le, mem_closedBall_zero_iff.2 hq.2.1.le⟩
  have hli : ∀ q ∈ S, LinearIndependent ℝ ![q.1, q.2] := by
    intro q ⟨h1, h2, h3⟩
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have ha := congrArg (fun x => inner ℝ q.1 x) hab
    have hb := congrArg (fun x => inner ℝ q.2 x) hab
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
      h1, h2, h3, real_inner_comm q.1 q.2, one_pow, mul_one, mul_zero, add_zero, zero_add] at ha hb
    exact ⟨ha, hb⟩
  have hev : ∀ᶠ J in 𝓝 (metricJet2 g y), ∀ q ∈ S,
      |jetCurvatureForm J q.1 q.2 / den (J, q.1, q.2) - κ| < η := by
    refine hS.eventually_forall_of_forall_eventually fun q hq => ?_
    have hpos := gram_pos (g y) (hg.symm y) (hg.pos y hy) (hli q hq)
    have hc : ContinuousAt (fun p : MetricJet2 E × E × E =>
        |jetCurvatureForm p.1 p.2.1 p.2.2 / den p - κ|) (metricJet2 g y, q) :=
      (((continuousAt_jetCurvatureForm (hg.isInvertible hy)).div hden.continuousAt
        hpos.ne').sub continuousAt_const).abs
    refine (hc.eventually_lt continuousAt_const ?_)
    rw [← hsec hg, hκ _ _ (hli q hq), sub_self, abs_zero]
    exact hη
  filter_upwards [hG, hlim.eventually hev] with i hi hJ u v huv
  obtain ⟨p, q, hp, hq, hpq, heq⟩ := he.exists_orthonormal_pair hy huv
  rw [← heq (G i) U hi hy, hsec hi]
  refine hJ (p, q) ⟨?_, ?_, hpq⟩
  · rw [norm_eq_sqrt_real_inner, show inner ℝ p p = (1 : ℝ) from hp, Real.sqrt_one]
  · rw [norm_eq_sqrt_real_inner, show inner ℝ q q = (1 : ℝ) from hq, Real.sqrt_one]

end Riemannian
