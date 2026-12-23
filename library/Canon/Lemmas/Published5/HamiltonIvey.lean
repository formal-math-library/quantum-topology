/-
The theorem of Hamilton and Ivey.
-/
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.HamiltonIvey.Normalisation
import Canon.Published5.RicciSurgery.PinchedTowardPositive

/-!
# The theorem of Hamilton and Ivey

For a metric on a three-manifold and a tangent vector `v` let `X(v) = 2 Ric(v, v) / g(v, v) - R`,
the number `Riemannian.HamiltonIvey.defectAt`.

* `Published5.forall_le_sectionalCurvatures_iff`, `exists_defectAt_eq`: the largest `X(v)` at a
  point is minus twice the least sectional curvature.
* `Published5.isPinchedTowardPositive`: the metrics of a Ricci flow on a closed three-manifold are
  pinched toward positive if the sectional curvatures are at least `-1` at the time `0`.
-/

open Bundle Set Real
open scoped Manifold ContDiff
open Riemannian Riemannian.HamiltonIvey
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open RicciSurgery

section Point

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The sectional curvatures at a point are at least `ν` if and only if every `X(v)` is at most
`-2 ν`. -/
theorem forall_le_sectionalCurvatures_iff (g : RiemannianMetric 3 M) (x : M) {ν : ℝ} :
    (∀ κ ∈ sectionalCurvatures g x, ν ≤ κ) ↔
      ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → defectAt g x v ≤ -2 * ν := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  rw [forall_defectAt_iff g he hx (P := (· ≤ -2 * ν)), ← forall_le_sectionalCurvature_iff
    (isMetricOn_chartMetric g he) ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source hx)]
  exact ⟨fun h u v huv => h _ ⟨u, v, huv, rfl⟩, fun h κ ⟨u, v, huv, hκ⟩ => hκ ▸ h u v huv⟩

/-- If the sectional curvatures at a point are at least `ν`, then the scalar curvature is at least
`6 ν`. -/
theorem six_mul_le_scal (g : RiemannianMetric 3 M) (x : M) {ν : ℝ}
    (h : ∀ κ ∈ sectionalCurvatures g x, ν ≤ κ) : 6 * ν ≤ Global.scal g x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  rw [forall_le_sectionalCurvatures_iff, forall_defectAt_iff g he hx (P := (· ≤ -2 * ν))] at h
  have := scal_ge_of_defect_le (isMetricOn_chartMetric g he)
    ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source hx) h
  rw [← Global.scal_eq g he hx] at this
  linarith

/-- If the least sectional curvature at a point is `ν`, then some `X(v)` is `-2 ν`. -/
theorem exists_defectAt_eq {g : RiemannianMetric 3 M} {x : M} {ν : ℝ}
    (h : IsLeast (sectionalCurvatures g x) ν) :
    ∃ v : TangentSpace (𝓡 3) x, v ≠ 0 ∧ defectAt g x v = -2 * ν := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨w, hw, hmax⟩ := exists_forall_defect_le (isMetricOn_chartMetric g he)
    ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source hx)
  by_contra! hne
  refine (forall_defectAt_iff g he hx (P := (· ≠ -2 * ν))).1 hne w hw (le_antisymm ?_ ?_)
  · exact (forall_defectAt_iff g he hx (P := (· ≤ -2 * ν))).1
      ((forall_le_sectionalCurvatures_iff g x).1 h.2) w hw
  · set K := defect (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 3)) x))
      (chartAt (EuclideanSpace ℝ (Fin 3)) x x) w
    have := (forall_le_sectionalCurvatures_iff g x (ν := -K / 2)).2
      ((forall_defectAt_iff g he hx (P := (· ≤ -2 * (-K / 2)))).2 fun u hu =>
        (hmax u hu).trans_eq (by ring)) ν h.1
    linarith

/-- If twice the metric is pinched at the time `2 t`, then the metric has the second lower bound of
the scalar curvature at the time `t`. -/
theorem mul_le_scal_of_isPinched {g : RiemannianMetric 3 M} {t : ℝ} (ht : 0 ≤ t)
    (h : IsPinched (scaleMetric g 2) (2 * t)) {x : M} {X : ℝ} (hX : 0 < X)
    (hl : IsLeast (sectionalCurvatures g x) (-X)) :
    2 * X * (log X + log (1 + t) - 3) ≤ Global.scal g x := by
  have ht1 : 0 < 1 + 2 * t := by linarith
  have h2 : log X + log (1 + t) ≤ log ((1 + 2 * t) * X) := by
    rw [log_mul ht1.ne' hX.ne', add_comm]
    gcongr
    linarith
  rcases lt_or_ge X (1 + 2 * t)⁻¹ with h3 | h3
  · have h4 : log ((1 + 2 * t) * X) ≤ 0 :=
      log_nonpos (by positivity) ((lt_inv_mul_iff₀ ht1).1 (by rwa [mul_one])).le
    nlinarith [six_mul_le_scal g x hl.2]
  obtain ⟨v, hv, hvX⟩ := exists_defectAt_eq hl
  have h5 := (h x).2 v hv
  rw [defectAt_scaleMetric _ two_pos, Global.scal_scaleMetric two_pos, hvX,
    show (2 : ℝ)⁻¹ * (-2 * -X) = X by ring, bound] at h5
  nlinarith [h5 h3]

end Point

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The theorem of Hamilton and Ivey:** a Ricci flow on a closed three-manifold is pinched toward
positive if its sectional curvatures are at least `-1` at the time `0`. -/
theorem isPinchedTowardPositive {g : ℝ → RiemannianMetric 3 M} {T : ℝ}
    (hg : IsRicciFlowOn g (Icc 0 T)) (h0 : ∀ x, ∀ κ ∈ sectionalCurvatures (g 0) x, -1 ≤ κ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : IsPinchedTowardPositive t (g t) where
  le_scalarCurvature x := by
    have h := hg.neg_div_le_scal (by norm_num) (d := 1 / 4) (by norm_num)
      (fun y => le_trans (by norm_num) (six_mul_le_scal (g 0) y (h0 y))) ht x
    rw [scalarCurvature, sum_inv_gram_mul_ricciTensor]
    refine le_trans (le_of_eq ?_) h
    rw [div_eq_div_iff (by linarith [ht.1]) (by linarith [ht.1])]
    push_cast
    ring
  le_of_isLeast x X hX hl := by
    rw [scalarCurvature, sum_inv_gram_mul_ricciTensor]
    refine mul_le_scal_of_isPinched ht.1 ?_ hX hl
    -- the flow of twice the metric is pinched
    have hG := hg.rescale (c := 2⁻¹) (by norm_num)
    rw [preimage_const_mul_Icc₀ 0 T (by norm_num : (0 : ℝ) < 2⁻¹), zero_div, div_inv_eq_mul] at hG
    have hp : IsPinched (scaleMetric (g (2⁻¹ * 0)) 2⁻¹⁻¹) 0 := isPinched_zero fun y w hw => by
      rw [inv_inv, defectAt_scaleMetric _ two_pos, mul_zero]
      linarith [(forall_le_sectionalCurvatures_iff (g 0) y).1 (h0 y) w hw]
    simpa using IsPinched.of_isRicciFlowOn (g := fun s => scaleMetric (g (2⁻¹ * s)) 2⁻¹⁻¹) hp hG
      le_rfl (t := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Published5
