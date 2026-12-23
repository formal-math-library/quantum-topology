/-
The tip of the standard cap is not the centre of a neck.
-/
import Canon.Lemmas.Links3.RicciFlow.CapEnd
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCapFlow
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Surgery.Necks.NeckRicci

/-!
# The tip of the standard cap

At the tip of the standard cap the Ricci curvature is positive in all directions, while at the
centre of a good neck one direction is nearly flat.

* `Published3.RicciFlow.ricciTensor_cap_zero`: the Ricci tensor at the tip.
* `Published3.RicciFlow.exists_not_isNeckCentre_cap_zero`: the tip is no centre of a good neck.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian.StandardCap (capMetric capCoord isMetricOn_capCoord rate rate_pos)

/-- The Ricci tensor at the tip of the standard cap. -/
theorem ricciTensor_cap_zero (v : EuclideanSpace ℝ (Fin 3)) :
    _root_.Riemannian.ricciTensor (capMetric 3) (0 : EuclideanSpace ℝ (Fin 3)) v v =
      4 * rate 0 * ‖v‖ ^ 2 := by
  have h : _root_.Riemannian.ricciTensor (capMetric 3) (0 : EuclideanSpace ℝ (Fin 3)) v v =
      _root_.Riemannian.ricci capCoord (0 : EuclideanSpace ℝ (Fin 3)) v v := by
    rw [← chartMetric_cap 0]
    rfl
  rw [h, _root_.Riemannian.Coord.ricci_eq_sum_ric isMetricOn_capCoord (Set.mem_univ _)]
  simp only [_root_.Riemannian.StandardCap.ric_capCoord_zero, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp
  ring

/-- The tip of the standard cap is no centre of a good neck. -/
theorem exists_not_isNeckCentre_cap_zero :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ¬ IsNeckCentre (capMetric 3) ε (0 : EuclideanSpace ℝ (Fin 3)) := by
  have hr := rate_pos 0
  set B := capCoord (0 : EuclideanSpace ℝ (Fin 3)) with hB
  set R := _root_.Riemannian.Global.scal (capMetric 3) (0 : EuclideanSpace ℝ (Fin 3)) with hR
  obtain ⟨ε₀, h0, h⟩ := _root_.Riemannian.Surgery.exists_ricciTensor_lt_of_isNeckCentre.{0}
    (show 0 < 4 * rate 0 / (|R| * ‖B‖ + 1) by positivity)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨ε₀ / √2, div_pos h0 h2, fun ε hε ⟨Q, φ, hφ, y, hy, hyx⟩ => ?_⟩
  obtain ⟨v, hv⟩ := h (g := capMetric 3) (ε := √2 * ε) (y := 0) ⟨Q, φ, hφ.surgery, y, hy, hyx⟩
    ((le_div_iff₀' h2).1 hε)
  have key (v : EuclideanSpace ℝ (Fin 3)) :
      4 * rate 0 / (|R| * ‖B‖ + 1) * R * B v v ≤ 4 * rate 0 * ‖v‖ ^ 2 := by
    have h1 : R * B v v ≤ |R| * (‖B‖ * ‖v‖ * ‖v‖) := (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (B.le_opNorm₂ v v) (abs_nonneg R)))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr.le (sq_nonneg ‖v‖), mul_le_mul_of_nonneg_left h1 hr.le]
  exact absurd ((key v).trans (ricciTensor_cap_zero v).ge) hv.not_ge

end Published3.RicciFlow
