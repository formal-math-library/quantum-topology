import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polar coordinates of a disc about any point inside

Seen from a point inside a round disc the plane has polar coordinates in which the rim has radius
one. Sending the radius `n` to `2 - n` along each ray reverses the orientation.

## Main definitions

* `Canon.DiscGauge.gauge`: the radius about a point of a disc in which the rim has radius one;
* `Canon.DiscGauge.radialPoint`: the point of a given radius on the ray through a point.
-/

noncomputable section

open Set Real
open scoped ContDiff Topology

namespace Canon.DiscGauge

/-- The radial coordinate about `q` in which the circle of centre `c` and radius `R` has radius
one: the positive root of the equation that puts `q + (p - q) / n` on that circle. -/
def gauge (c q : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2) +
      √(((q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2)) ^ 2 +
        (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) *
          ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))) /
    (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2)

variable {c q : ℝ × ℝ} {R : ℝ}

theorem gap_pos (hq : q ∈ openRoundDisc c R) :
    0 < R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2 := by
  have : (q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2 < R ^ 2 := hq
  linarith

theorem continuous_gauge : Continuous (gauge c q R) := by
  unfold gauge
  fun_prop

theorem radicand_pos (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} (hp : p ≠ q) :
    0 < ((q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2)) ^ 2 +
        (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) *
          ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  refine add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (gap_pos hq) ?_)
  by_contra h
  refine hp (Prod.ext ?_ ?_) <;>
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

theorem contDiffAt_gauge (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} (hp : p ≠ q) :
    ContDiffAt ℝ ∞ (gauge c q R) p := by
  unfold gauge
  exact ((show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
    (q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2)) p by fun_prop).add
    ((show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      ((q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2)) ^ 2 +
        (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) *
          ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) p by fun_prop).sqrt
      (radicand_pos hq hp).ne')).div_const _

theorem gauge_pos (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} (hp : p ≠ q) :
    0 < gauge c q R p := by
  refine div_pos ?_ (gap_pos hq)
  set b := (q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2)
  have h := radicand_pos hq hp
  have hsq : 0 < (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) *
      ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    refine mul_pos (gap_pos hq) ?_
    by_contra h'
    refine hp (Prod.ext ?_ ?_) <;>
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  nlinarith [sq_sqrt h.le, sqrt_nonneg (b ^ 2 + (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) *
    ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))]

@[simp] theorem gauge_self : gauge c q R q = 0 := by simp [gauge]

/-- The gauge is homogeneous along the rays from `q`. -/
theorem gauge_scale {t : ℝ} (ht : 0 ≤ t) (p : ℝ × ℝ) :
    gauge c q R (q + t • (p - q)) = t * gauge c q R p := by
  have h1 : (q + t • (p - q)).1 - q.1 = t * (p.1 - q.1) := by simp
  have h2 : (q + t • (p - q)).2 - q.2 = t * (p.2 - q.2) := by simp
  unfold gauge
  rw [h1, h2, show ((q.1 - c.1) * (t * (p.1 - q.1)) + (q.2 - c.2) * (t * (p.2 - q.2))) ^ 2 +
      (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) *
        ((t * (p.1 - q.1)) ^ 2 + (t * (p.2 - q.2)) ^ 2) = t ^ 2 *
      (((q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2)) ^ 2 +
        (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) *
          ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) by ring,
    sqrt_mul (sq_nonneg t), sqrt_sq ht]
  ring

/-- The power of a point for the circle is its gauge less one times a positive factor. -/
theorem power_eq_gauge (hq : q ∈ openRoundDisc c R) (p : ℝ × ℝ) :
    0 < (R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) * (gauge c q R p + 1) -
        2 * ((q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2)) ∧
      (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 - R ^ 2 = (gauge c q R p - 1) *
        ((R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) * (gauge c q R p + 1) -
          2 * ((q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2))) := by
  have hE := gap_pos hq
  set b := (q.1 - c.1) * (p.1 - q.1) + (q.2 - c.2) * (p.2 - q.2) with hb
  set E := R ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2 with hEdef
  set s := √(b ^ 2 + E * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) with hs
  have hrad : 0 ≤ b ^ 2 + E * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
  have hsb : b ≤ s := by nlinarith [sq_sqrt hrad, sqrt_nonneg (b ^ 2 +
    E * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)), mul_nonneg hE.le (add_nonneg
      (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2)))]
  have hn : E * gauge c q R p = b + s := by
    show E * ((b + s) / E) = b + s
    field_simp
  refine ⟨by linarith, ?_⟩
  have key : E * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = s ^ 2 - b ^ 2 := by
    rw [hs, sq_sqrt hrad]; ring
  have hv : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 =
      E * gauge c q R p ^ 2 - 2 * b * gauge c q R p := by
    refine mul_left_cancel₀ hE.ne' ?_
    linear_combination key + (E * gauge c q R p - b + s) * (-1 : ℝ) * hn
  have hp : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 - R ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 + 2 * b - E := by
    rw [hb, hEdef]; ring
  rw [hp, hv]
  ring

theorem gauge_lt_one_iff (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} :
    gauge c q R p < 1 ↔ p ∈ openRoundDisc c R := by
  obtain ⟨ha, h⟩ := power_eq_gauge hq p
  show _ ↔ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < R ^ 2
  constructor <;> intro hh <;> nlinarith

theorem gauge_le_one_iff (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} :
    gauge c q R p ≤ 1 ↔ p ∈ roundDisc c R := by
  obtain ⟨ha, h⟩ := power_eq_gauge hq p
  show _ ↔ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2
  constructor <;> intro hh <;> nlinarith

theorem gauge_eq_one_iff (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} :
    gauge c q R p = 1 ↔ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = R ^ 2 := by
  obtain ⟨ha, h⟩ := power_eq_gauge hq p
  constructor <;> intro hh
  · rw [hh, sub_self, zero_mul] at h
    linarith
  · rw [hh, sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at h
    exact h.resolve_right ha.ne'

/-- The point of gauge `μ` on the ray from `q` through `p`. -/
def radialPoint (c q : ℝ × ℝ) (R μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  q + (μ / gauge c q R p) • (p - q)

theorem gauge_radialPoint (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} (hp : p ≠ q) {μ : ℝ}
    (hμ : 0 ≤ μ) : gauge c q R (radialPoint c q R μ p) = μ := by
  rw [radialPoint, gauge_scale (div_nonneg hμ (gauge_pos hq hp).le),
    div_mul_cancel₀ μ (gauge_pos hq hp).ne']

theorem radialPoint_ne (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} (hp : p ≠ q) {μ : ℝ}
    (hμ : 0 < μ) : radialPoint c q R μ p ≠ q := fun h => hμ.ne' <| by
  rw [← gauge_radialPoint hq hp hμ.le, h, gauge_self]

/-- The direction of a point, as a vector from `q` to the rim. -/
def unitVec (c q : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (gauge c q R p)⁻¹ • (p - q)

theorem radialPoint_eq_add (μ : ℝ) (p : ℝ × ℝ) :
    radialPoint c q R μ p = q + μ • unitVec c q R p := by
  simp [radialPoint, unitVec, smul_smul, div_eq_mul_inv]

/-- Sending the gauge `n` to `2 - n` along the rays reverses the orientation. -/
theorem planeCross_fderiv_reflect (hq : q ∈ openRoundDisc c R) {p : ℝ × ℝ} (hp : p ≠ q)
    (h2 : gauge c q R p < 2) :
    ∃ a : ℝ, a < 0 ∧ ∀ u w,
      Link.planeCross (fderiv ℝ (fun x => radialPoint c q R (2 - gauge c q R x) x) p u)
        (fderiv ℝ (fun x => radialPoint c q R (2 - gauge c q R x) x) p w) =
      a * Link.planeCross u w := by
  have hg := (contDiffAt_gauge hq hp).differentiableAt (by simp) |>.hasFDerivAt
  set n := gauge c q R p
  set dn := fderiv ℝ (gauge c q R) p
  have hn : 0 < n := gauge_pos hq hp
  have heuler : dn (p - q) = n := by
    have h1 : HasDerivAt (fun t : ℝ => q + t • (p - q)) (p - q) 1 := by
      simpa using ((hasDerivAt_id' (1 : ℝ)).smul_const (p - q)).const_add q
    have hg' : HasFDerivAt (gauge c q R) dn (q + (1 : ℝ) • (p - q)) := by simpa using hg
    have h2 : HasDerivAt (fun t : ℝ => gauge c q R (q + t • (p - q))) (dn (p - q)) 1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => q + t • (p - q))
        (l := gauge c q R) (l' := dn) (1 : ℝ) hg' h1
    have h3 : HasDerivAt (fun t : ℝ => gauge c q R (q + t • (p - q))) n 1 := by
      refine HasDerivAt.congr_of_eventuallyEq (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const n)
        ?_
      filter_upwards [eventually_ge_nhds (zero_lt_one' ℝ)] with t ht
      exact gauge_scale ht p
    exact h2.unique h3
  have hφ : HasDerivAt (fun m : ℝ => (2 - m) / m) (-2 / n ^ 2) n := by
    refine (((hasDerivAt_id' n).const_sub 2).fun_div (hasDerivAt_id' n) hn.ne').congr_deriv ?_
    ring
  have hsc : HasFDerivAt (fun x => (2 - gauge c q R x) / gauge c q R x) ((-2 / n ^ 2) • dn) p :=
    (hφ.comp_hasFDerivAt p hg :)
  have hD : HasFDerivAt (fun x => radialPoint c q R (2 - gauge c q R x) x) _ p :=
    (hsc.smul ((hasFDerivAt_id p).sub_const q)).const_add q
  refine ⟨-((2 - n) / n), neg_neg_of_pos (div_pos (by linarith) hn), fun u w => ?_⟩
  rw [hD.fderiv]
  have hlin : dn u * Link.planeCross (p - q) w + dn w * Link.planeCross u (p - q) =
      n * Link.planeCross u w := by
    rw [← heuler]
    have hd : ∀ z : ℝ × ℝ, dn z = z.1 * dn (1, 0) + z.2 * dn (0, 1) := fun z => by
      conv_lhs => rw [show z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hd u, hd w, hd (p - q)]
    simp only [Link.planeCross]
    ring
  have hfac : -2 / n ^ 2 * n + (2 - n) / n = -1 := by
    field_simp
    ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
  have hexp : Link.planeCross (((2 - n) / n) • u + (-2 / n ^ 2 * dn u) • (p - q))
      (((2 - n) / n) • w + (-2 / n ^ 2 * dn w) • (p - q)) =
        (2 - n) / n * (-2 / n ^ 2 * n + (2 - n) / n) * Link.planeCross u w := by
    simp only [Link.planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hlin ⊢
    linear_combination ((2 - n) / n * (-2 / n ^ 2)) * hlin
  rw [hexp, hfac]
  ring

end Canon.DiscGauge

end
