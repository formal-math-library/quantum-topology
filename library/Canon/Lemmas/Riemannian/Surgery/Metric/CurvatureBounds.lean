/-
Curvature bounds that survive surgery on a neck.
-/
import Canon.Lemmas.Riemannian.Surgery.Metric.NeckControl

/-!
# The curvature of a surgered neck

For one choice of the radii and of the closeness to the cylinder, the surgered metric has positive
sectional curvature on the inner ball; outside it every non-positive lower bound of the sectional
curvature survives, and the sum over the planes of an orthonormal frame is non-negative and does
not decrease.

* `Riemannian.IsMetricOn.exists_orthonormal_pair`: an orthonormal pair for a plane.
* `Riemannian.MetricSurgery.exists_surgery_curvature`: the three bounds.
-/

open scoped ContDiff Topology
open Filter Set

set_option maxSynthPendingDepth 5

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sectional curvature depends only on the plane: a triangular change of the pair. -/
theorem IsMetricOn.sectionalCurvature_triangular {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}
    (h : IsMetricOn g U) (hy : y ∈ U) (u v : E) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (c : ℝ) :
    sectionalCurvature g y (r • u) (s • (v + c • u)) = sectionalCurvature g y u v := by
  have hsw := h.apply_curvature_swap hy
  rw [sectionalCurvature, sectionalCurvature, hsw (r • u) (s • (v + c • u)) (r • u),
    hsw u v u v, neg_neg, neg_neg, h.apply_curvature_smul hy, h.apply_curvature_add_smul hy]
  have hden : g y (r • u) (r • u) * g y (s • (v + c • u)) (s • (v + c • u))
      - g y (r • u) (s • (v + c • u)) ^ 2 =
      (r * s) ^ 2 * (g y u u * g y v v - g y u v ^ 2) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.symm y v u]
    ring
  rw [hden, mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hr hs))]

/-- A plane has a pair that is orthonormal for `g` and has the same sectional curvature for every
metric near the point. -/
theorem IsMetricOn.exists_orthonormal_pair {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}
    (h : IsMetricOn g U) (hy : y ∈ U) {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ p q, g y p p = 1 ∧ g y q q = 1 ∧ g y p q = 0 ∧
      ∀ (g' : E → E →L[ℝ] E →L[ℝ] ℝ) (V : Set E), IsMetricOn g' V → y ∈ V →
        sectionalCurvature g' y p q = sectionalCurvature g' y u v := by
  have hu : u ≠ 0 := by simpa using huv.ne_zero 0
  have hu0 := h.pos y hy u hu
  set c := -(g y u v / g y u u) with hc
  have hw : v + c • u ≠ 0 := fun h0 => by
    obtain ⟨-, h1⟩ := LinearIndependent.pair_iff.1 huv c 1 (by rw [one_smul, add_comm]; exact h0)
    exact one_ne_zero h1
  have hw0 := h.pos y hy _ hw
  have huw : g y u (v + c • u) = 0 := by
    rw [map_add, map_smul, smul_eq_mul, hc]
    field_simp
    ring
  refine ⟨(√(g y u u))⁻¹ • u, (√(g y (v + c • u) (v + c • u)))⁻¹ • (v + c • u), ?_, ?_, ?_,
    fun g' V h' hy' => h'.sectionalCurvature_triangular hy' u v
      (inv_ne_zero (Real.sqrt_pos.2 hu0).ne') (inv_ne_zero (Real.sqrt_pos.2 hw0).ne') c⟩
  · rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hu0.le, inv_mul_cancel₀ hu0.ne']
  · rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hw0.le, inv_mul_cancel₀ hw0.ne']
  · rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, huw, mul_zero, mul_zero]

namespace MetricSurgery

open StandardCap
open Surgery (cylinder cylinder_apply)

/-- **Curvature on a surgered neck.** There are radii `a < b < c < 1` and a closeness `δ` such
that, for a metric within `δ` of the cylinder with two derivatives on `a ≤ |x|² ≤ 1`, the surgered
metric has positive curvature where `|x|² ≤ c`; where `c < |x|²` every non-positive lower bound of
the curvature survives, and where also `|x|² ≤ 1` the sum over a frame is non-negative and does not
decrease. -/
theorem exists_surgery_curvature :
    ∃ a b c δ : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < 1 ∧ 0 < δ ∧
      ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : Set E), IsMetricOn g V →
        {z : E | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ⊆ V →
        (∀ z : E, a ≤ ‖z‖ ^ 2 → ‖z‖ ^ 2 ≤ 1 → ∀ k ≤ 2,
          ‖iteratedFDeriv ℝ k (fun w => g w - cylinder w) z‖ ≤ δ) →
        (∀ x : E, ‖x‖ ^ 2 ≤ c → ∀ u v : E, LinearIndependent ℝ ![u, v] →
          0 < sectionalCurvature (surgered a b g) x u v) ∧
        (∀ x ∈ V, c < ‖x‖ ^ 2 → ∀ ν ≤ 0,
          (∀ u v : E, LinearIndependent ℝ ![u, v] → ν ≤ sectionalCurvature g x u v) →
          ∀ u v : E, LinearIndependent ℝ ![u, v] → ν ≤ sectionalCurvature (surgered a b g) x u v) ∧
        ∀ x ∈ V, c < ‖x‖ ^ 2 → ‖x‖ ^ 2 ≤ 1 → ∀ e : Fin 3 → E, (∀ i, g x (e i) (e i) = 1) →
          (∀ i j, i ≠ j → g x (e i) (e j) = 0) → Submodule.span ℝ (range e) = ⊤ →
          0 ≤ sectionalCurvature g x (e 0) (e 1) + sectionalCurvature g x (e 0) (e 2)
            + sectionalCurvature g x (e 1) (e 2) ∧
          sectionalCurvature g x (e 0) (e 1) + sectionalCurvature g x (e 0) (e 2)
              + sectionalCurvature g x (e 1) (e 2) ≤
            sectionalCurvature (surgered a b g) x (e 0) (e 1)
              + sectionalCurvature (surgered a b g) x (e 0) (e 2)
              + sectionalCurvature (surgered a b g) x (e 1) (e 2) := by
  obtain ⟨s₀, hs₀, hth⟩ := exists_bending_threshold (σ := 1 / 4) (m := 1 / 4) (by norm_num)
    (by norm_num)
  have hs2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨c, hc⟩ : ∃ c, c = radiusSq s₀ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ radiusSq_pos s₀
  have hc1 : c < 1 := hc ▸ Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hs2 hs₀])
  obtain ⟨δ₁, hδ₁, hpos⟩ := exists_sectionalCurvature_surgered_pos (E := E) (a := c / 3)
    (b := c / 2) (by positivity) (by linarith) hc1
  obtain ⟨δ₂, hδ₂, hneck⟩ := exists_neck_control (E := E) hc0 (ε := 1 / 10) (by norm_num)
  refine ⟨c / 3, c / 2, c, min δ₁ δ₂, by positivity, by linarith, by linarith, hc1,
    lt_min hδ₁ hδ₂, fun g V hg hV hclose => ?_⟩
  have ha : 0 < c / 3 := by positivity
  have hab : c / 3 < c / 2 := by linarith
  have hfirst := hpos g V hg (fun z hz => hV ⟨hz.1, hz.2.trans hc1.le⟩) fun z hz hz' k hk =>
    (hclose z hz (hz'.trans hc1.le) k hk).trans (min_le_left _ _)
  refine ⟨hfirst, ?_⟩
  set U := V ∩ ({0}ᶜ : Set E)
  have hgU : IsMetricOn g U := ⟨hg.isOpen.inter isOpen_compl_singleton,
    hg.contDiffOn.mono inter_subset_left, hg.symm, fun z hz => hg.pos z hz.1⟩
  have hsU : ContDiffOn ℝ ∞ (axial (E := E)) U := contDiffOn_axial.mono inter_subset_right
  -- what holds at a point of the bending region
  have hdata : ∀ x ∈ V, c < ‖x‖ ^ 2 → ‖x‖ ^ 2 ≤ 1 → x ∈ U ∧
      (surgered (c / 3) (c / 2) g =ᶠ[𝓝 x] Bending.bent g axial deficit) ∧
      (2 * (1 / 4) * deriv deficit (axial x) + 2 * deriv deficit (axial x) ^ 2 ≤
        min (deriv (deriv deficit) (axial x) / 8) (1 / 4 / 2) ∧
      ∀ ν, -(1 / 4) ≤ ν → -(2 * deficit (axial x) * ν) ≤
        min (deriv (deriv deficit) (axial x) / 8) (1 / 4 / 2)) ∧
      (∀ w, |ConformalChange.hessian g axial x w w| ≤ 1 / 10 * g x w w) ∧
      |fderiv ℝ axial x (ConformalChange.grad g axial x) - 1| ≤ 1 / 10 ∧
      ∀ u v, g x u u = 1 → g x v v = 1 → g x u v = 0 →
        (1 - (fderiv ℝ axial x u ^ 2 + fderiv ℝ axial x v ^ 2)) / 2 - 1 / 10 ≤
          sectionalCurvature g x u v := fun x hxV hxc hx1 => by
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc; linarith
    refine ⟨⟨hxV, hx0⟩, surgered_eventuallyEq ha hab (by linarith), hth _ ?_,
      hneck g V hg x hxV hxc.le hx1 fun k hk =>
        (hclose x (by linarith) hx1 k hk).trans (min_le_right _ _)⟩
    have h1 : Real.log c ≤ Real.log (‖x‖ ^ 2) := Real.log_le_log hc0 hxc.le
    rw [hc, radiusSq, Real.log_exp] at h1
    rw [axial, neg_le, le_div_iff₀ hs2]
    linarith
  refine ⟨fun x hxV hxc ν hν hK u v huv => ?_, fun x hxV hxc hx1 e he he' hspan => ?_⟩
  · rcases lt_or_ge 1 (‖x‖ ^ 2) with hx1 | hx1
    · rw [LocalModels.sectionalCurvature_congr (eventually_of_mem
        ((isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hx1)
        fun z (hz : 1 < ‖z‖ ^ 2) => surgered_of_one_le ha hab (by linarith) hz.le)]
      exact hK u v huv
    obtain ⟨hxU, heq, ⟨hsmall, hνs⟩, hH, hL, hKc⟩ := hdata x hxV hxc hx1
    rw [abs_le] at hL
    obtain ⟨p, q, hp, hq, hpq, hsame⟩ := hgU.exists_orthonormal_pair hxU huv
    rw [LocalModels.sectionalCurvature_congr heq, ← hsame _ U
      (ConformalChange.isMetricOn hgU (Bending.contDiffOn_exponent hsU contDiff_deficit)) hxU]
    refine le_trans (le_max_left ν (-(1 / 4)))
      (Bending.le_sectionalCurvature hgU hsU contDiff_deficit hxU (σ := 1 / 4) (m := 1 / 4)
        (deficit_nonneg _) (deriv_deficit_nonneg _) (by norm_num)
        (fun w => (hH w).trans ?_) (by linarith) hsmall
        (hνs _ (le_max_right _ _)) (fun p q hp hq hpq => ?_) hp hq hpq)
    · rcases eq_or_ne w 0 with rfl | hw
      · simp
      · nlinarith [hg.pos x hxV w hw]
    · have h1 := hKc p q hp hq hpq
      have h2 := sq_add_sq_fderiv_le hgU hxU axial hp hq hpq
      refine ⟨max_le ?_ (by linarith), fun h3 => ?_⟩
      · refine hK p q (LinearIndependent.pair_iff.2 fun r t h0 => ?_)
        have e1 := congrArg (g x p) h0
        have e2 := congrArg (g x q) h0
        simp only [map_add, map_smul, map_zero, smul_eq_mul, hp, hq, hpq, hg.symm x q p] at e1 e2
        exact ⟨by linarith, by linarith⟩
      · rcases le_total ν (-(1 / 4)) with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          linarith
  · obtain ⟨hxU, heq, ⟨hsmall, -⟩, hH, hL, hKc⟩ := hdata x hxV hxc hx1
    rw [abs_le] at hL
    have hsum := Bending.sum_sq_fderiv (s := axial) hgU hxU he he' hspan
    rw [Fin.sum_univ_three] at hsum
    have hR : 0 ≤ sectionalCurvature g x (e 0) (e 1) + sectionalCurvature g x (e 0) (e 2)
        + sectionalCurvature g x (e 1) (e 2) := by
      linarith [hKc _ _ (he 0) (he 1) (he' 0 1 (by decide)),
        hKc _ _ (he 0) (he 2) (he' 0 2 (by decide)), hKc _ _ (he 1) (he 2) (he' 1 2 (by decide))]
    refine ⟨hR, ?_⟩
    simp only [LocalModels.sectionalCurvature_congr heq]
    exact Bending.sum_sectionalCurvature_le hgU hsU contDiff_deficit hxU (σ := 1 / 4)
      (deficit_nonneg _) (deriv_deficit_nonneg _) (by norm_num)
      (fun w => (hH w).trans (by
        rcases eq_or_ne w 0 with rfl | hw
        · simp
        · nlinarith [hg.pos x hxV w hw]))
      (by linarith) (by linarith) (hsmall.trans (min_le_left _ _)) he he' hspan hR

end MetricSurgery

end Riemannian
