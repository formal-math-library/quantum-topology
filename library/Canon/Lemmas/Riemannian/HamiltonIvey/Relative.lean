/-
Hamilton-Ivey pinching relative to a scale of curvature.
-/
import Canon.Lemmas.Riemannian.HamiltonIvey.BlowUp
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences

/-!
# Pinching relative to a scale

Let `Q` be a scale of curvature with `Q (1 + t) ≥ 1`.  For every `ε > 0` the sectional and the
Ricci curvature of a metric pinched at time `t` are at least `-(ε max(R, 0) + exp (3 + 1/ε) Q)`:
where `R` is at most `K Q` the negative curvature is at most `o(K) Q`, and where `R / Q` is large
it is small against `R`.

* `Riemannian.HamiltonIvey.neg_mul_le_ricci_of_defect_le`: `X ≤ K` gives `Ric ≥ -K g`.
* `Riemannian.HamiltonIvey.IsPinchedIn.neg_le_sectionalCurvature_of_one_le`,
  `IsPinchedIn.neg_le_ricci_of_one_le`: the bounds in coordinates.
* `Riemannian.HamiltonIvey.IsPinched.neg_le_sectionalCurvature_of_one_le`,
  `IsPinched.neg_le_ricciTensor_of_one_le`: the bounds on a manifold.
-/

open scoped Manifold ContDiff
open Bundle
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 5

namespace Riemannian.HamiltonIvey

variable {g : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ}
  {U : Set (Coord.Space 3)} {y : Coord.Space 3} {t ε Q : ℝ}

/-- An upper bound `K` on all `X` gives `Ric ≥ -K g`. -/
theorem neg_mul_le_ricci_of_defect_le (hg : IsMetricOn g U) (hy : y ∈ U) {K : ℝ}
    (h : ∀ w, w ≠ 0 → defect g y w ≤ K) (v : Coord.Space 3) :
    -K * g y v v ≤ ricci g y v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Coord.ricci_eq_sum_ric hg hy]
  obtain ⟨b, hb, hbo⟩ := exists_orthogonal_basis_last hg hy hv
  have hpos := hg.pos y hy
  have hX : ∀ i, 2 * ricci g y (b i) (b i) / g y (b i) (b i) - Coord.scal g y ≤ K := fun i => by
    rw [← defect_eq_ricci hg hy]
    exact h _ fun h0 => b.ne_zero i (by ext j; exact congrFun h0 j)
  have hs := hg.scal_eq_sum hy b hbo
  rw [Fin.sum_univ_three] at hs
  have h0 := hX 0
  have h1 := hX 1
  rw [mul_div_assoc] at h0 h1
  have h2 : -K ≤ ricci g y (b 2) (b 2) / g y (b 2) (b 2) := by linarith
  rw [le_div_iff₀ (hpos _ (b.ne_zero 2))] at h2
  rwa [hb] at h2

/-- Every `X` at a scale. -/
theorem IsPinchedIn.defect_le_of_one_le (h : IsPinchedIn g y t) (ht : 0 ≤ t) (hε : 0 < ε)
    (hQ : 1 ≤ Q * (1 + t)) {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    defect g y w ≤ ε * max (Coord.scal g y) 0 + Real.exp (3 + ε⁻¹) * Q := by
  refine (le_of_bound_le (by linarith) hε (h.2 w hw)).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ (by linarith : 0 < 1 + t), mul_assoc]
  exact le_mul_of_one_le_right (Real.exp_pos _).le hQ

/-- **Sectional curvature at a scale.** -/
theorem IsPinchedIn.neg_le_sectionalCurvature_of_one_le (h : IsPinchedIn g y t) (ht : 0 ≤ t)
    (hg : IsMetricOn g U) (hy : y ∈ U) (hε : 0 < ε) (hQ : 1 ≤ Q * (1 + t)) {u v : Coord.Space 3}
    (huv : LinearIndependent ℝ ![u, v]) :
    -(ε * max (Coord.scal g y) 0 + Real.exp (3 + ε⁻¹) * Q) ≤ sectionalCurvature g y u v := by
  have hQ0 : 0 < Q := pos_of_mul_pos_left (one_pos.trans_le hQ) (by linarith)
  have hS : 0 ≤ ε * max (Coord.scal g y) 0 + Real.exp (3 + ε⁻¹) * Q :=
    add_nonneg (mul_nonneg hε.le (le_max_right _ _)) (mul_nonneg (Real.exp_pos _).le hQ0.le)
  refine (forall_le_sectionalCurvature_iff hg hy).2 (fun w hw => ?_) _ _ huv
  linarith [h.defect_le_of_one_le ht hε hQ hw]

/-- **Ricci curvature at a scale.** -/
theorem IsPinchedIn.neg_le_ricci_of_one_le (h : IsPinchedIn g y t) (ht : 0 ≤ t)
    (hg : IsMetricOn g U) (hy : y ∈ U) (hε : 0 < ε) (hQ : 1 ≤ Q * (1 + t)) (v : Coord.Space 3) :
    -(ε * max (Coord.scal g y) 0 + Real.exp (3 + ε⁻¹) * Q) * g y v v ≤ ricci g y v v :=
  neg_mul_le_ricci_of_defect_le hg hy (fun _ hw => h.defect_le_of_one_le ht hε hQ hw) v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {x : M}

/-- **Sectional curvature of a pinched manifold at a scale.** -/
theorem IsPinched.neg_le_sectionalCurvature_of_one_le (h : IsPinched g₀ t) (ht : 0 ≤ t)
    (hε : 0 < ε) (hQ : 1 ≤ Q * (1 + t))
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) (hx : x ∈ e.source) {u v : Coord.Space 3}
    (huv : LinearIndependent ℝ ![u, v]) :
    -(ε * max (Global.scal g₀ x) 0 + Real.exp (3 + ε⁻¹) * Q) ≤
      sectionalCurvature (chartMetric g₀.inner e) (e x) u v := by
  rw [Global.scal_eq g₀ he hx]
  exact (h.isPinchedIn he hx).neg_le_sectionalCurvature_of_one_le ht
    (isMetricOn_chartMetric g₀ he) (e.map_source hx) hε hQ huv

/-- **Ricci curvature of a pinched manifold at a scale.** -/
theorem IsPinched.neg_le_ricciTensor_of_one_le (h : IsPinched g₀ t) (ht : 0 ≤ t) (hε : 0 < ε)
    (hQ : 1 ≤ Q * (1 + t)) (x : M) (v : TangentSpace (𝓡 3) x) :
    -(ε * max (Global.scal g₀ x) 0 + Real.exp (3 + ε⁻¹) * Q) * g₀.inner x v v ≤
      ricciTensor g₀ x v v := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  rw [Global.scal_eq g₀ he hx, ricciTensor_eq_ricci g₀ he hx,
    ← chartMetric_apply_mfderiv g₀ he hx v v]
  exact (h.isPinchedIn he hx).neg_le_ricci_of_one_le ht (isMetricOn_chartMetric g₀ he)
    (e.map_source hx) hε hQ _

end Riemannian.HamiltonIvey
