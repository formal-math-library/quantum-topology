/-
A neck that shrinks in a closed three-manifold.
-/
import Canon.Lemmas.Published5.CloseMetrics
import Canon.Lemmas.Published5.ExactNeck
import Canon.Lemmas.Published5.NeckBall
import Canon.Lemmas.Published5.ShrinkingNeck

/-!
# A neck that shrinks by the Ricci flow

* `Published5.exists_isNeck_isCloseOn_ball`: a Ricci flow on a closed three-manifold with a neck
  that has been shrinking since the time `-1`. At the end the neck has constant scalar curvature and
  lies between two balls about its centre.
* `Published5.exists_isNeck_isCloseOn`: the same without the balls.
-/

open scoped Manifold ContDiff
open Metric Riemannian Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open RicciSurgery

/-- There is a Ricci flow on a closed three-manifold from the time `-1` to the time `0`, with a neck
that is close to the shrinking cylinder at all times. At the end its scalar curvature is one, it
contains the ball of radius `1 / ε` about its centre and lies in the ball of radius `1 / ε + 5`. -/
theorem exists_isNeck_isCloseOn_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (g : ℝ → RiemannianMetric 3 M) (x : M)
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))), IsRicciFlowOn g (Icc (-1) 0) ∧
        IsNeck ε (g 0) x e ∧ (∀ s ∈ Icc (-1) 0,
          IsCloseOn ε (shrinkingCylinder s) (chartMetric (g s).inner e) e.target) ∧
        (∀ y ∈ e.source, scalarCurvature (g 0) y = 1) ∧ Riemannian.ball (g 0) x ε⁻¹ ⊆ e.source ∧
        e.source ⊆ Riemannian.ball (g 0) x (ε⁻¹ + 5) := by
  have h1 : 1 < neckRadius ε :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hε) (Real.sqrt_pos.2 two_pos))
  obtain ⟨M, _, _, _, _, _, g, hg, e, he, het, h⟩ := exists_isRicciFlowOn_shrinkingCylinder h1
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
  have hv' : v ∈ e.target := by
    rw [het, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hv, not_le]
    exact ⟨h1, inv_lt_one_of_one_lt₀ h1⟩
  have hc (y) (hy : y ∈ e.target) : chartMetric (g 0).inner e y = cylinder y := by
    rw [h 0 (by simp) y hy]
    ext u v
    rw [shrinkingCylinder_apply, zero_mul, add_zero, sub_zero, one_mul]
    rfl
  have hc' (y) (hy : y ∈ e.target) : chartMetric (g 0).inner e y = (1 : ℝ) • cylinder y := by
    rw [hc y hy, one_smul]
  have hn : IsNeck ε (g 0) (e.symm v) e := (isNeck_iff_of_eq_smul_cylinder hε one_pos he het hc').2
    ⟨e.map_target hv', by rw [e.right_inv hv', hv]⟩
  refine ⟨M, _, ‹_›, ‹_›, _, ‹_›, g, e.symm v, e, hg, hn, fun s hs =>
    isCloseOn_of_eqOn hε e.open_target fun y hy => (h s hs y hy).symm, fun y hy => ?_,
    ball_subset_source_of_eq_cylinder he het hc hn.mem_source hn.norm_eq_one,
    source_subset_ball_of_eq_cylinder hε he het hc hn.mem_source hn.norm_eq_one⟩
  rw [scalarCurvature_of_eq_smul_cylinder one_pos he (fun y hy => ?_) hc' hy, inv_one]
  rintro rfl
  rw [het] at hy
  exact hy.2 (mem_closedBall_self (by positivity))

/-- There is a Ricci flow on a closed three-manifold from the time `-1` to the time `0`, with a neck
that is close to the shrinking cylinder at all times and has scalar curvature one at its centre at
the end. -/
theorem exists_isNeck_isCloseOn {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (g : ℝ → RiemannianMetric 3 M) (x : M)
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))), IsRicciFlowOn g (Icc (-1) 0) ∧
        IsNeck ε (g 0) x e ∧ scalarCurvature (g 0) x = 1 ∧ ∀ s ∈ Icc (-1) 0,
          IsCloseOn ε (shrinkingCylinder s) (chartMetric (g s).inner e) e.target := by
  obtain ⟨M, _, _, _, _, _, g, x, e, hg, hn, h, hR, _⟩ := exists_isNeck_isCloseOn_ball hε
  exact ⟨M, _, ‹_›, ‹_›, _, ‹_›, g, x, e, hg, hn, hR x hn.mem_source, h⟩

end Published5
