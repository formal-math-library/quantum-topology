import Canon.Lemmas.Supplements.CobordismAction.BeadBall
import Canon.Lemmas.Supplements.CobordismAction.FlatDiscs

/-!
# Turning the times of a disc times an interval with a bead

The half of a shell with a bead has minus the last coordinate as its second time, and the square of
the distance from the axis plus a quadratic function of the last coordinate as its third one.  Along
a path they become functions of the distance from the axis alone and of the last coordinate alone.
On the way the two times stay independent away from the axis, and the cuts do not meet the bead.

## Main definitions

* `Supplements.turnDisc`: the path.

## Main results

* `Supplements.isRevolution_turn`: the conditions on the times.
* `Supplements.turnDisc_spatial_of_eq_zero`: the path starts at the half of the shell.
-/

open scoped ContDiff
open HigherBord HigherFusion

noncomputable section

namespace Supplements

open AxisStrand (beadInterval beaded)

/-- The slope of a function with parameters in its first variable. -/
theorem fderiv_eq_of_hasDerivAt {l : ℕ} {F : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    {p : ℝ × (Fin (l + 1) → ℝ)} {d : ℝ} (h : HasDerivAt (fun t => F (t, p.2)) d p.1) :
    fderiv ℝ F p (1, 0) = d :=
  (((hF.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _))).unique h

/-- The multiples of the square of the distance from the axis in the last two times. -/
def turnRate : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![ramp, fun s => 1 - ramp s]

/-- The functions of the last coordinate in the last two times. -/
def turnHeight : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ :=
  ![fun p => -((1 - ramp p.2) * p.1) - ramp p.2,
    fun p => (1 - ramp p.2) * (3 * p.1 ^ 2 - 2) + ramp p.2 * (6 * p.1 - 5)]

/-- The multiples are smooth. -/
theorem contDiff_turnRate (i : Fin 2) : ContDiff ℝ ∞ (turnRate i) := by
  fin_cases i
  exacts [contDiff_ramp, contDiff_const.sub contDiff_ramp]

/-- The functions of the last coordinate are smooth. -/
theorem contDiff_turnHeight (i : Fin 2) : ContDiff ℝ ∞ (turnHeight i) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => ramp q.2 := contDiff_ramp.comp contDiff_snd
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) => -((1 - ramp p.2) * p.1) - ramp p.2 := by
    fun_prop
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) =>
      (1 - ramp p.2) * (3 * p.1 ^ 2 - 2) + ramp p.2 * (6 * p.1 - 5) := by
    fun_prop
  fin_cases i
  exacts [h₁, h₂]

/-- The slopes of the functions of the last coordinate. -/
theorem axisSlope_turnHeight (p : ℝ × ℝ × ExtSimplex 1) :
    axisSlope turnHeight 0 p = -(1 - ramp p.2.2.1) ∧
      axisSlope turnHeight 1 p = 6 * ((1 - ramp p.2.2.1) * p.2.1 + ramp p.2.2.1) := by
  constructor
  · refine fderiv_eq_of_hasDerivAt (contDiff_turnHeight 0) ?_
    have h := ((hasDerivAt_id p.2.1).const_mul (1 - ramp p.2.2.1)).neg.sub_const (ramp p.2.2.1)
    rwa [mul_one] at h
  · refine fderiv_eq_of_hasDerivAt (contDiff_turnHeight 1) ?_
    refine ((((((hasDerivAt_id p.2.1).pow 2).const_mul 3).sub_const 2).const_mul
      (1 - ramp p.2.2.1)).add ((((hasDerivAt_id p.2.1).const_mul 6).sub_const 5).const_mul
        (ramp p.2.2.1))).congr_deriv ?_
    simp
    ring

/-- The intervals around the half of the shell, which do not move. -/
def shellIntervals (i : Fin 3) : IntSimplex 1 1 :=
  (discCuts.intervals i).spatial fun _ => 0

/-! ### Points over the box -/

/-- The point with the square `ρ` of its distance from the axis and the last coordinate `t` is over
the box when the path has the weight `r`, up to the lower end of the second direction. -/
structure InTurn (r ρ t : ℝ) : Prop where
  /-- The weight is not negative. -/
  weight_nonneg : 0 ≤ r
  /-- The weight is at most one. -/
  weight_le_one : r ≤ 1
  /-- The square of the distance is not negative. -/
  radius_nonneg : 0 ≤ ρ
  /-- The upper end of the second direction. -/
  one_lt : r * ρ - (1 - r) * t - r < 1 / 4
  /-- The lower end of the last direction. -/
  lt_two : -1 / 2 < (1 - r) * (ρ + 3 * t ^ 2 - 2) + r * (6 * t - 5)
  /-- The upper end of the last direction. -/
  two_lt : (1 - r) * (ρ + 3 * t ^ 2 - 2) + r * (6 * t - 5) < 4

/-- The points of the half plane. -/
theorem inTurn_of_mem_halfPlane {p : ℝ × ℝ × ExtSimplex 1}
    (hp : p ∈ halfPlane shellIntervals turnRate turnHeight) :
    InTurn (ramp p.2.2.1) p.1 p.2.1 := by
  have h₁ := (hp.2 0).2
  have h₂ := hp.2 1
  change ramp p.2.2.1 * p.1 + (-((1 - ramp p.2.2.1) * p.2.1) - ramp p.2.2.1) < 0 + 1 / 4 at h₁
  change 0 - 1 / 2 < (1 - ramp p.2.2.1) * p.1 + ((1 - ramp p.2.2.1) * (3 * p.2.1 ^ 2 - 2) +
    ramp p.2.2.1 * (6 * p.2.1 - 5)) ∧ (1 - ramp p.2.2.1) * p.1 + ((1 - ramp p.2.2.1) *
      (3 * p.2.1 ^ 2 - 2) + ramp p.2.2.1 * (6 * p.2.1 - 5)) < 7 / 2 + 1 / 2 at h₂
  exact ⟨(ramp_mem_Icc _).1, (ramp_mem_Icc _).2, hp.1, by linarith, by linarith, by linarith⟩

namespace InTurn

variable {r ρ t : ℝ} (h : InTurn r ρ t)

include h

/-- Points with a negative last coordinate occur only at the beginning. -/
theorem lt_of_neg (ht : t < 0) : r < 1 / 4 := by
  obtain ⟨hr₀, hr₁, hρ, h₁, h₂, -⟩ := h
  by_contra! h
  have h₃ : 0 ≤ -t * (1 / 4 + r - r * ρ - (1 - r) * -t) :=
    mul_nonneg (by linarith) (by linarith)
  have h₄ : r * ρ < r + 1 / 4 := by nlinarith
  have h₅ := mul_nonneg (mul_nonneg hr₀ (neg_nonneg.2 ht.le)) hρ
  have h₆ : 3 / 2 + 3 * r < (1 - r) * ρ := by nlinarith
  nlinarith

/-- The last coordinate is bounded below. -/
theorem neg_lt : -2 / 3 < t := by
  rcases le_or_gt 0 t with ht | ht
  · linarith
  · have h₁ := h.lt_of_neg ht
    nlinarith [h.weight_nonneg, h.radius_nonneg, h.one_lt]

/-- The points are bounded. -/
theorem bounded : ρ ≤ 24 ∧ |t| ≤ 24 := by
  have h₅ := h.neg_lt
  obtain ⟨hr₀, hr₁, hρ, h₁, h₂, h₃⟩ := h
  have h₄ : t < 3 := by
    by_contra! h
    have h₅ : 13 ≤ ρ + 3 * t ^ 2 - 2 := by nlinarith
    have h₆ : 13 ≤ 6 * t - 5 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.2 hr₁), mul_le_mul_of_nonneg_left h₆ hr₀]
  refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  rcases le_or_gt (1 / 2) r with h | h
  · nlinarith
  · nlinarith [sq_nonneg t]

/-- The determinant of the last two times is positive. -/
theorem det_pos : 0 < r * (6 * ((1 - r) * t + r)) + (1 - r) ^ 2 := by
  have h₀ := h.weight_nonneg
  rcases le_or_gt 0 t with ht | ht
  · rcases h₀.eq_or_lt with hr | hr
    · rw [← hr]
      norm_num
    · have h₁ : 0 ≤ (1 - r) * t := mul_nonneg (sub_nonneg.2 h.weight_le_one) ht
      nlinarith [sq_nonneg (1 - r), mul_nonneg hr.le h₁]
  · have h₁ := h.lt_of_neg ht
    have h₂ : -(1 / 4 + r) ≤ (1 - r) * t := by nlinarith [h.radius_nonneg, h.one_lt]
    nlinarith [mul_le_mul_of_nonneg_left h₂ h₀]

/-- The first cut in the second direction misses the points. -/
theorem lt_one : -7 / 4 < r * ρ - (1 - r) * t - r := by
  obtain ⟨hr₀, hr₁, hρ, -, -, h₃⟩ := h
  by_contra! h
  have h₄ : 7 / 4 - r ≤ (1 - r) * t := by nlinarith
  have h₅ : 7 / 4 ≤ t := by
    by_contra! h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ t)]

/-- The last cut in the second direction keeps away from the axis. -/
theorem le_sq (h' : -1 / 4 ≤ r * ρ - (1 - r) * t - r) : 1 / 8 ≤ ρ := by
  have h₅ := h.neg_lt
  have h₆ := h.lt_of_neg
  obtain ⟨hr₀, hr₁, hρ, h₁, h₂, -⟩ := h
  by_contra! h
  rcases le_or_gt 0 t with ht | ht
  · have h₃ : (1 - r) * t ≤ 1 / 4 - 7 / 8 * r := by nlinarith
    have h₄ : t ≤ 1 / 4 := by
      by_contra! h
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₃ ht]
  · have h₃ := h₆ ht
    have h₄ : -(1 / 4 + r) ≤ (1 - r) * t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₄ (neg_nonneg.2 ht.le)]

/-- At the cuts in the last direction, where the last time does not depend much on the distance from
the axis, it is not stationary along the axis, and there is no bead. -/
theorem level (h' : (1 - r) * ρ ≤ 1 / 8)
    (hj : (1 - r) * (ρ + 3 * t ^ 2 - 2) + r * (6 * t - 5) ≤ 1 / 2 ∨
      3 ≤ (1 - r) * (ρ + 3 * t ^ 2 - 2) + r * (6 * t - 5)) :
    (1 - r) * t + r ≠ 0 ∧ t ∉ beadInterval := by
  obtain ⟨hr₀, hr₁, hρ, -, h₂, -⟩ := h
  refine ⟨fun h₀ => ?_, fun ⟨h₁, h₃⟩ => ?_⟩
  · have h₁ : r * t ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hr₁) (sq_nonneg t)]
    nlinarith
  · have h₄ : 8 / 5 ≤ 3 * t ^ 2 - 2 := by nlinarith
    have h₅ : 3 * t ^ 2 - 2 ≤ 11 / 4 := by nlinarith
    have h₆ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.2 hr₁)
    have h₇ := mul_le_mul_of_nonneg_left h₅ (sub_nonneg.2 hr₁)
    have h₈ := mul_nonneg (sub_nonneg.2 hr₁) hρ
    rcases hj with hj | hj <;> nlinarith

end InTurn

/-! ### The path -/

variable {len : Fin 3 → ℕ} (e : GapBead len)

/-- The times on the way give a bordism of revolution with a bead. -/
theorem isRevolution_turn :
    IsRevolution shellIntervals turnRate turnHeight (1 / 4) ((beaded e).heightWith 1) := by
  refine ⟨⟨24, fun p hp => (inTurn_of_mem_halfPlane hp).bounded⟩, fun p hp x hx j hj => ?_,
    fun p hp j hj => ?_, fun p hp j hj => ?_⟩
  · have h₁ : |x| ≤ 5 := abs_le_of_sq_le_sq
      (by linarith [(inTurn_of_mem_halfPlane hp).bounded.1]) (by norm_num)
    obtain ⟨h₂, h₃⟩ := abs_le.1 h₁
    change Fin 2 at j
    fin_cases j
    · have h : x ≤ -15 + 1 := hj.2
      linarith
    · have h : 15 - 1 ≤ x := hj.1
      linarith
  · have h := inTurn_of_mem_halfPlane hp
    have h₁ : -1 / 4 ≤ ramp p.2.2.1 * p.1 - (1 - ramp p.2.2.1) * p.2.1 - ramp p.2.2.1 := by
      change Fin 2 at j
      fin_cases j
      · have h₁ : ramp p.2.2.1 * p.1 + (-((1 - ramp p.2.2.1) * p.2.1) - ramp p.2.2.1) ≤
          -2 + 1 / 4 := hj.2
        linarith [h.lt_one]
      · have h₁ : 0 - 1 / 4 ≤ ramp p.2.2.1 * p.1 +
          (-((1 - ramp p.2.2.1) * p.2.1) - ramp p.2.2.1) := hj.1
        linarith
    refine ⟨by linarith [h.le_sq h₁], ?_⟩
    rw [(axisSlope_turnHeight p).1, (axisSlope_turnHeight p).2]
    change ramp p.2.2.1 * _ - (1 - ramp p.2.2.1) * _ ≠ 0
    linarith [h.det_pos]
  · have h := inTurn_of_mem_halfPlane hp
    rcases le_or_gt ((1 - ramp p.2.2.1) * p.1) (1 / 8) with h₁ | h₁
    · refine .inr ?_
      obtain ⟨h₄, h₅⟩ := h.level h₁ (by
        change Fin 2 at j
        fin_cases j
        · have h : (1 - ramp p.2.2.1) * p.1 + ((1 - ramp p.2.2.1) * (3 * p.2.1 ^ 2 - 2) +
            ramp p.2.2.1 * (6 * p.2.1 - 5)) ≤ 0 + 1 / 2 := hj.2
          exact .inl (by linarith)
        · have h : 7 / 2 - 1 / 2 ≤ (1 - ramp p.2.2.1) * p.1 + ((1 - ramp p.2.2.1) *
            (3 * p.2.1 ^ 2 - 2) + ramp p.2.2.1 * (6 * p.2.1 - 5)) := hj.1
          exact .inr (by linarith))
      rw [(axisSlope_turnHeight p).2]
      exact ⟨mul_ne_zero (by norm_num) h₄,
        ((beaded e).fderiv_heightWith _).trans ((beaded e).deriv_eq_zero _ h₅)⟩
    · refine .inl ⟨by nlinarith [h.weight_nonneg, h.radius_nonneg], fun h₂ => ?_⟩
      change 1 - ramp p.2.2.1 = 0 at h₂
      rw [h₂] at h₁
      linarith

/-- The path on which the last two times turn. -/
def turnDisc : FlatTuple (Cell.standard len) 1 (fun _ => 1) 1 3 :=
  revolutionTuple contDiff_turnRate contDiff_turnHeight (by norm_num) e.1.1.2 e.1.2.2
    ((beaded e).isStrandHeight 1) 1 fun _ => isRevolution_turn e

/-- The path starts at the half of the shell. -/
theorem turnDisc_spatial_of_eq_zero {f : Fin (0 + 1) →o Fin (1 + 1)} (hf : f 0 = 0) :
    ((turnDisc e).spatial f).toTuple = beadDisc e := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 0 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_zero
  refine FlatTuple.toTuple_congr rfl rfl (fun u s => ?_) (fun _ _ => rfl) (fun i t s => ?_)
    (fun _ => rfl) fun _ _ _ => Iff.rfl
  · change revolutionTime turnRate turnHeight (u, ExtSimplex.pushforward f s.1) =
      revolutionTime (BallCuts.rate 0) discCuts.height (u, s.1)
    refine funext (Fin.cases rfl fun i => ?_)
    change turnRate i _ * _ + turnHeight i _ = BallCuts.rate 0 i _ * _ + discCuts.height i _
    fin_cases i
    · change ramp (ExtSimplex.pushforward f s.1) * _ +
        (-((1 - ramp (ExtSimplex.pushforward f s.1)) * u 2) -
          ramp (ExtSimplex.pushforward f s.1)) = 0 * _ + -u 2
      rw [hσ]
      ring
    · change (1 - ramp (ExtSimplex.pushforward f s.1)) * _ +
        ((1 - ramp (ExtSimplex.pushforward f s.1)) * (3 * u 2 ^ 2 - 2) +
          ramp (ExtSimplex.pushforward f s.1) * (6 * u 2 - 5)) = 1 * _ + cubicValue 0 1 (u 2)
      rw [hσ, cubicValue]
      ring
  · fin_cases i <;> rfl

end Supplements
