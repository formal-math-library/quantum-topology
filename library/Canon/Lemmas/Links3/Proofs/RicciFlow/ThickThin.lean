/-
The thick and the thin part of a three-manifold with an almost geometric metric.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.CurvatureDerivativeNorm
import Canon.Lemmas.Links3.RicciFlow.AlmostHyperbolic
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Published3.RicciFlow.ThickThin

/-!
# The thick and the thin part

The proof of geometrisation has its own conditions, with the levels `1 / (k + 1)`, that a metric on
a three-manifold is thin at a point, almost hyperbolic near a point, and has locally controlled
curvature. Each of them follows from the official one and implies it, up to a change of the
constants.

## Main results

* `Published3.Links.ThickThin.isAlmostHyperbolicOn_of_isHyperbolicNear`,
  `isHyperbolicNear_of_isAlmostHyperbolicOn`: sectional curvatures close to `-1` are bounds for
  `2 t Ric + g` at the time `t = 1/4`.
* `Published3.Links.ThickThin.isThinAt_of_isThinAt`, `isThinAt_of_one_le_diameter`: the volume ratio
  is `1 / (k + 1)`, and radii are at most one instead of less than one.
* `Published3.Links.ThickThin.hasLocalCurvatureControl_of_hasLocalControl`,
  `hasLocalControl_of_hasLocalCurvatureControl`: the curvature is bounded on a quarter of the ball
  instead of the centre.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.Links.ThickThin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

set_option maxSynthPendingDepth 3 in
/-- Bounds for the sectional curvatures in all charts and in the preferred charts are the same. -/
theorem curvatureMemOn_iff {s : Set M} {K : Set ℝ} :
    Geometrisation.CurvatureMemOn g s K ↔ Riemannian.SectionalCurvatureIn g s K := by
  refine ⟨fun h x hx => h x hx _ (chart_mem_atlas _ x) (mem_chart_source _ x),
    fun h x hx e he hxe u v huv => ?_⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hcx : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
  have hp := _root_.Riemannian.pullsBackNear_chartMetric g hc he hcx (by rwa [hl])
  have hm := _root_.Riemannian.isMetricOn_chartMetric g hc
  have h0 : (e ∘ c.symm) (c x) = e x := congrArg e hl
  obtain ⟨u', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hcx hp u
  obtain ⟨v', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hcx hp v
  rw [← h0, _root_.Riemannian.sectionalCurvature_pullback hm
    (_root_.Riemannian.isMetricOn_chartMetric g he) hcx (h0 ▸ e.map_source hxe)
    ((_root_.Riemannian.contDiffAt_transition hc he hcx (by rwa [hl])).of_le
      (WithTop.coe_le_coe.2 le_top)) hp]
  refine h x hx u' v' (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b ?_)
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

/-- **Almost hyperbolic near a point** at the level `k`: on the ball of radius `k + 1` the sectional
curvatures are `-1` up to the error `1 / (k + 1)`, which bounds the derivatives as well. -/
theorem isHyperbolicNear_iff (k : ℕ) (x : M) :
    Geometrisation.IsHyperbolicNear g k x ↔
      Riemannian.SectionalCurvatureIn g (_root_.Riemannian.ball g x (k + 1))
          (Icc (-1 - 1 / (k + 1)) (-1 + 1 / (k + 1))) ∧
        ∀ y ∈ _root_.Riemannian.ball g x (k + 1), ∀ m ∈ Icc 1 k,
          Riemannian.curvatureDerivNormSqAt g m y ≤ 1 / (k + 1) := by
  refine and_congr (curvatureMemOn_iff g) (forall₂_congr fun y _ => forall_congr' fun m => ?_)
  rw [CurvatureDerivativeNorm.globalDerivSq_eq, mem_Icc, and_imp]

variable {g}

/-- A metric that is almost hyperbolic near a point at the level `k` is so on the ball of radius
`k + 1`, as the metric of a flow at the time `1/4`, up to every error `ξ > 3 / (k + 1)`. -/
theorem isAlmostHyperbolicOn_of_isHyperbolicNear {k : ℕ} {x : M}
    (h : Geometrisation.IsHyperbolicNear g k x) {ξ : ℝ} (hξ : 3 / (k + 1) < ξ) :
    RicciFlow.IsAlmostHyperbolicOn g (1 / 4) (_root_.Riemannian.ball g x (k + 1)) ξ := by
  refine RicciFlow.isAlmostHyperbolicOn_of_sectionalCurvatureIn (ε := 1 / (k + 1)) (by norm_num)
    (fun y hy u v huv => ?_) (by rwa [mul_one_div])
  have h1 := ((isHyperbolicNear_iff g k x).1 h).1 y hy u v huv
  rw [mem_ofPred_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- A metric that is almost hyperbolic on the ball of radius `k + 1`, as the metric of a flow at the
time `1/4`, up to the error `1 / (3 (k + 1))` is almost hyperbolic near its centre at the level `k`,
if the derivatives of its curvature are small. -/
theorem isHyperbolicNear_of_isAlmostHyperbolicOn {k : ℕ} {x : M}
    (h : RicciFlow.IsAlmostHyperbolicOn g (1 / 4) (_root_.Riemannian.ball g x (k + 1))
      (1 / (3 * (k + 1))))
    (hm : ∀ y ∈ _root_.Riemannian.ball g x (k + 1), ∀ m ∈ Icc 1 k,
      Riemannian.curvatureDerivNormSqAt g m y ≤ 1 / (k + 1)) :
    Geometrisation.IsHyperbolicNear g k x := by
  refine (isHyperbolicNear_iff g k x).2 ⟨fun y hy u v huv => ?_, hm⟩
  have h1 := h.sectionalCurvatureIn y hy u v huv
  rw [mem_ofPred_eq, show 3 * (1 / (3 * (k + 1 : ℝ))) = 1 / (k + 1) by field_simp, abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2]

variable [MeasurableSpace M] [BorelSpace M]

/-- A `w`-thin point is **thin** at every level `k` with `w ≤ 1 / (k + 1)`. -/
theorem isThinAt_of_isThinAt {w : ℝ} {x : M} (h : RicciFlow.IsThinAt g w x) {k : ℕ}
    (hw : w ≤ 1 / (k + 1)) : Geometrisation.IsThinAt g k x := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  obtain ⟨r, hr, -, hv, hs⟩ := h
  have hr3 : 0 < r ^ 3 := pow_pos hr.1 3
  refine ⟨r, ⟨hr.1, hr.2.le⟩, (curvatureMemOn_iff g).2 hs,
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hv.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  rw [div_eq_mul_one_div, mul_comm w]
  exact mul_le_mul_of_nonneg_left hw hr3.le

/-- In a manifold of diameter at least one, whose balls have finite volume, a point that is thin at
the level `k` is `w`-thin for every `w > 1 / (k + 1)`. -/
theorem isThinAt_of_one_le_diameter {k : ℕ} {x : M} (h : Geometrisation.IsThinAt g k x)
    (hfin : ∀ r, _root_.Riemannian.volumeMeasure g (_root_.Riemannian.ball g x r) ≠ ⊤)
    (hd : 1 ≤ Riemannian.diameter g univ) {w : ℝ} (hw : 1 / (k + 1) < w) :
    RicciFlow.IsThinAt g w x := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  let _ : MeasurableSpace M := borel M
  obtain ⟨r, hr, hs, hv⟩ := h
  have hr0 := hr.1
  have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hw0 := hk.trans hw
  set c := 1 / (k + 1) / w
  have hc0 : 0 < c := div_pos hk hw0
  have hc1 : c < 1 := (div_lt_one hw0).2 hw
  set q := 1 + (c - 1) / 3
  have hq0 : 0 < q := by
    simp only [q]
    linarith
  have hq1 : q < 1 := by
    simp only [q]
    linarith
  have hq : c ≤ q ^ 3 := by
    refine le_trans (le_of_eq ?_) (one_add_mul_le_pow (a := (c - 1) / 3) (by linarith) 3)
    push_cast
    ring
  have hqr : q * r ≤ r := mul_le_of_le_one_left hr.1.le hq1.le
  have hr3 : 0 < r ^ 3 := pow_pos hr.1 3
  refine ⟨q * r, ⟨mul_pos hq0 hr.1, (mul_lt_of_lt_one_left hr.1 hq1).trans_le hr.2⟩,
    le_trans (by simpa using hqr.trans hr.2) hd, ?_, fun y hy u v huv => ?_⟩
  · have h1 := measure_mono (μ := _root_.Riemannian.volumeMeasure g)
      (_root_.Riemannian.ball_subset_ball g x hqr)
    refine h1.trans ((ENNReal.le_ofReal_iff_toReal_le (hfin r) (by positivity)).2 (hv.trans ?_))
    have h2 : 1 / (k + 1) ≤ w * q ^ 3 := by
      rw [mul_comm]
      exact (div_le_iff₀ hw0).1 hq
    rw [mul_pow, ← mul_assoc, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hr3.le
  · have h1 := (curvatureMemOn_iff g).1 hs y (_root_.Riemannian.ball_subset_ball g x hqr hy) u v huv
    have h2 : -((q * r) ^ 2)⁻¹ ≤ -(r ^ 2)⁻¹ := by gcongr
    exact h2.trans h1

/-- **Locally controlled curvature** up to the level `k` gives the control for the volume ratios
`1 / (j + 1)` with `j ≤ k`, up to the order `k`, with the roots of the constants. -/
theorem hasLocalCurvatureControl_of_hasLocalControl
    (hfin : ∀ (x : M) r, _root_.Riemannian.volumeMeasure g (_root_.Riemannian.ball g x r) ≠ ⊤)
    {k : ℕ} {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (h : Geometrisation.HasLocalControl g k rbar K) {j : ℕ}
    (hj : j ≤ k) :
    RicciFlow.HasLocalCurvatureControl g (1 / (j + 1)) (rbar j) k fun m => √(K j m) := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  intro x r hr hrj hv hs m hm
  have h1 := h j hj x r hr hrj ((curvatureMemOn_iff g).2 hs) (by
    rw [ENNReal.ofReal_le_iff_le_toReal (hfin x r), one_div_mul_eq_div] at hv
    exact hv) x (_root_.Riemannian.mem_ball_self g x (by positivity)) m (by exact_mod_cast hm)
  rw [CurvatureDerivativeNorm.globalDerivSq_eq] at h1
  refine (Real.sqrt_le_sqrt h1).trans_eq ?_
  rw [Real.sqrt_mul' _ (by positivity), show 4 + 2 * m = (m + 2) * 2 by ring, pow_mul, ← inv_pow,
    Real.sqrt_sq (by positivity)]

/-- On a closed manifold the control of the curvature for the volume ratios `1 / (6³ e⁶ (j + 1))`
with `j ≤ k`, up to the order `k`, gives **locally controlled curvature** up to the level `k`. -/
theorem hasLocalControl_of_hasLocalCurvatureControl [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {k : ℕ} {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (h : ∀ j ≤ k, RicciFlow.HasLocalCurvatureControl g
      (1 / ((6 * Real.exp 2) ^ 3 * (j + 1))) (rbar j) k (K j)) :
    Geometrisation.HasLocalControl g k rbar fun j m => K j m ^ 2 * (4 / 3) ^ (4 + 2 * m) := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  let _ : MeasurableSpace M := borel M
  have := _root_.Riemannian.isFiniteMeasure_volumeMeasure g
  intro j hj x r hr hrj hs hv y hy m hm
  have h34 : (0 : ℝ) < 3 / 4 * r := by positivity
  have hsub := _root_.Riemannian.ball_subset_ball_add g hy (by positivity) h34.le
  have hsup := _root_.Riemannian.ball_subset_ball_add g ((_root_.Riemannian.mem_ball_comm g).1 hy)
    (by positivity) (b := 1 / 2 * r) (by positivity)
  rw [show r / 4 + 3 / 4 * r = r by ring] at hsub
  rw [show r / 4 + 1 / 2 * r = 3 / 4 * r by ring] at hsup
  have hvol : r ^ 3 / (j + 1) ≤ (6 * Real.exp 2) ^ 3 *
      (_root_.Riemannian.volumeMeasure g).real (_root_.Riemannian.ball g y (3 / 4 * r)) := by
    have h2 := _root_.Riemannian.volume_real_ball_le_of_sectional_ge g (p := x) (k := (r ^ 2)⁻¹)
      (R := r) (by positivity) (fun e he z hz hzb u v huv => by
        have h3 := hs _ hzb e he (e.map_target hz) u v huv
        rwa [e.right_inv hz] at h3) (t := 1 / 2) (by norm_num)
    rw [mul_assoc 2, inv_mul_cancel₀ (by positivity), mul_one, div_div_eq_mul_div, div_one,
      mul_right_comm, show (3 : ℝ) * 2 = 6 by norm_num] at h2
    exact hv.trans (h2.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsup) (by positivity)))
  have h1 := h j hj y (3 / 4 * r) h34 (by linarith) (by
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def,
      one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hvol
    have h2 : (3 / 4 * r) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ h34.le (by linarith) 3
    linarith) (fun z hz u v huv => by
    have h2 := (curvatureMemOn_iff g).1 hs z (hsub hz) u v huv
    have h3 : -((3 / 4 * r) ^ 2)⁻¹ ≤ -(r ^ 2)⁻¹ := by
      gcongr
      linarith
    exact h3.trans h2) m (by exact_mod_cast hm)
  rw [CurvatureDerivativeNorm.globalDerivSq_eq]
  refine (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h1)).1 h1 |>.trans_eq ?_
  have e : ((3 / 4 * r) ^ (m + 2))⁻¹ ^ 2 = (4 / 3) ^ (4 + 2 * m) * (r ^ (4 + 2 * m))⁻¹ := by
    rw [← inv_pow, ← pow_mul, mul_inv, mul_pow, inv_div, show (m + 2) * 2 = 4 + 2 * m by ring,
      inv_pow r]
  rw [mul_pow, e, mul_assoc]

end Published3.Links.ThickThin
