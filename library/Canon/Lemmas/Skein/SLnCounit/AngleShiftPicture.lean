/-
Pictures of the legs of one vertex in the plane of the vertex.
-/
import Canon.Lemmas.Skein.SLnCounit.Spider
import Canon.RibbonGraph.Diagram

/-!
# Leg pictures

The legs of the coupon that replaces a vertex may be drawn in many ways in the plane seen along
the framing.  A leg picture consists of a rectangle and of curves in this plane, in units of the
square of the size, that start on the bottom side of the rectangle and are straight half lines
from the distance `5` on.  A picture is put to the scale of a size by a change of time and by a
profile of the coordinate along the framing.

## Main definitions

* `Skein.SLnCounit.LegPicture`, `Skein.SLnCounit.LegPicture.IsGood`: pictures of legs.
* `Skein.SLnCounit.legTime`, `Skein.SLnCounit.legRise`: the time in a picture and the coordinate
  along the framing.

## Main results

* `Skein.SLnCounit.strictMono_legTime`, `Skein.SLnCounit.legTime_of_le`: the time in a picture.
* `Skein.SLnCounit.LegPicture.IsGood.norm_leg_le`: a leg of small size stays near the vertex.
-/

open Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ}

/-- A picture of `n` legs: a rectangle given by its lower left corner and its sides, the places of
the legs along its bottom side, the starting times and the curves. -/
structure LegPicture (n : ℕ) where
  /-- The lower left corner. -/
  corner : ℝ × ℝ
  /-- The width. -/
  width : ℝ
  /-- The height. -/
  height : ℝ
  /-- The places on the bottom side, as parameters in `(0, 1)`. -/
  place : Fin n → ℝ
  /-- The starting times. -/
  start : Fin n → ℝ
  /-- The curves. -/
  curve : Fin n → ℝ → ℝ × ℝ

namespace LegPicture

/-- The point of the rectangle with the parameters `q`. -/
def box (P : LegPicture n) (q : ℝ × ℝ) : ℝ × ℝ :=
  (P.corner.1 + P.width * q.1, P.corner.2 + P.height * q.2)

/-- **The picture is good for the directions `θ`**: the legs start downwards from their places on
the bottom side, are regular, disjoint and off the rectangle, and run along the half lines in the
directions `θ` from the distance `5` on, timed by the distance. -/
structure IsGood (P : LegPicture n) (θ : Fin n → ℝ) : Prop where
  width_pos : 0 < P.width
  height_pos : 0 < P.height
  place_mem : ∀ k, P.place k ∈ Ioo (0 : ℝ) 1
  place_strictMono : StrictMono P.place
  start_le : ∀ k, |P.start k| ≤ 4
  curve_contDiff : ∀ k, ContDiff ℝ ∞ (P.curve k)
  curve_start : ∀ k, P.curve k (P.start k) = P.box (P.place k, 0)
  descends : ∀ k, (deriv (P.curve k) (P.start k)).2 < 0
  ray : ∀ k s, 5 ≤ s → P.curve k s = (s * cos (θ k), s * sin (θ k))
  regular : ∀ k s, P.start k ≤ s → deriv (P.curve k) s ≠ 0
  disjoint : ∀ k l s t, P.start k ≤ s → P.start l ≤ t → P.curve k s = P.curve l t →
    k = l ∧ s = t
  off_box : ∀ k s q, P.start k ≤ s → q ∈ unitSquare → P.curve k s = P.box q → s = P.start k
  curve_bound : ∀ k, ∀ s ∈ Icc (P.start k) 5, ‖P.curve k s‖ ≤ 5
  box_bound : ∀ q ∈ unitSquare, ‖P.box q‖ ≤ 5

/-- A leg meets the rectangle only at its place. -/
theorem IsGood.place_eq {P : LegPicture n} {θ : Fin n → ℝ} (hP : P.IsGood θ) {k : Fin n} {s : ℝ}
    {q : ℝ × ℝ} (hs : P.start k ≤ s) (hq : q ∈ unitSquare) (he : P.curve k s = P.box q) :
    s = P.start k ∧ q = (P.place k, 0) := by
  obtain rfl := hP.off_box k s q hs hq he
  rw [hP.curve_start] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  exact ⟨rfl, Prod.ext (by simpa [hP.width_pos.ne'] using h1.symm)
    (by simpa [hP.height_pos.ne'] using h2.symm)⟩

end LegPicture

/-- The size `η` is small enough for pictures of a half edge of horizontal speed `ρ`. -/
structure PictureScale (η ρ : ℝ) : Prop where
  pos : 0 < η
  speed : 4 * stepBound * η < ρ
  reach : 6 * η ≤ ρ
  le_one : η ≤ 1

/-- The speed of the half edge is positive. -/
theorem PictureScale.speed_pos {η ρ : ℝ} (h : PictureScale η ρ) : 0 < ρ :=
  lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 6) h.pos) h.reach

/-- The time in a picture of the time `u` into the edge: from the start `a` it becomes the
distance of the straight half edge in units of `η²`. -/
def legTime (η ρ a u : ℝ) : ℝ :=
  a * (1 - smoothStep 0 η u) + ρ * u / η ^ 2

variable {η ρ a : ℝ}

/-- The time at the start. -/
theorem legTime_zero (hη : 0 < η) : legTime η ρ a 0 = a := by
  simp [legTime, smoothStep_of_le hη le_rfl]

/-- From the time `η` on it is the distance. -/
theorem legTime_of_le (hη : 0 < η) {u : ℝ} (hu : η ≤ u) : legTime η ρ a u = ρ * u / η ^ 2 := by
  simp [legTime, smoothStep_of_ge hη hu]

/-- The derivative of the time. -/
theorem hasDerivAt_legTime (η ρ a u : ℝ) :
    HasDerivAt (legTime η ρ a) (ρ / η ^ 2 - a * deriv (smoothStep 0 η) u) u := by
  have hs : HasDerivAt (smoothStep 0 η) (deriv (smoothStep 0 η) u) u :=
    ((contDiff_smoothStep _ _).differentiable (by simp) u).hasDerivAt
  exact (((hs.const_sub 1).const_mul a).add
    (((hasDerivAt_id u).const_mul ρ).div_const (η ^ 2))).congr_deriv (by ring)

/-- The time runs forwards. -/
theorem deriv_legTime_pos (h : PictureScale η ρ) (ha : |a| ≤ 4) (u : ℝ) :
    0 < ρ / η ^ 2 - a * deriv (smoothStep 0 η) u := by
  have h1 := abs_le.1 (stepBound_spec.2 0 η u h.pos)
  rw [sub_zero] at h1
  have h2 : a * deriv (smoothStep 0 η) u ≤ 4 * (stepBound / η) := by
    calc a * deriv (smoothStep 0 η) u ≤ |a| * |deriv (smoothStep 0 η) u| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ 4 * (stepBound / η) :=
          mul_le_mul ha (abs_le.2 h1) (abs_nonneg _) (by norm_num)
  have h3 : 4 * (stepBound / η) < ρ / η ^ 2 := by
    rw [lt_div_iff₀ (pow_pos h.pos 2)]
    calc 4 * (stepBound / η) * η ^ 2 = 4 * stepBound * η := by
          field_simp [h.pos.ne']
      _ < ρ := h.speed
  linarith

/-- The time is strictly increasing. -/
theorem strictMono_legTime (h : PictureScale η ρ) (ha : |a| ≤ 4) :
    StrictMono (legTime η ρ a) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_legTime η ρ a u).deriv]
    exact deriv_legTime_pos h ha u

/-- The time after the start. -/
theorem le_legTime (h : PictureScale η ρ) (ha : |a| ≤ 4) {u : ℝ} (hu : 0 ≤ u) :
    a ≤ legTime η ρ a u := by
  have := (strictMono_legTime h ha).monotone hu
  rwa [legTime_zero h.pos] at this

/-- At the time `η` the distance `6` has been reached. -/
theorem six_le_legTime (h : PictureScale η ρ) {u : ℝ} (hu : η ≤ u) :
    6 ≤ legTime η ρ a u := by
  rw [legTime_of_le h.pos hu, le_div_iff₀ (pow_pos h.pos 2), pow_two]
  calc 6 * (η * η) = 6 * η * η := by ring
    _ ≤ ρ * η := mul_le_mul_of_nonneg_right h.reach h.pos.le
    _ ≤ ρ * u := mul_le_mul_of_nonneg_left hu h.speed_pos.le

/-- The coordinate along the framing, in units of the speed along the framing: for `μ = 0` the
profile of a spider, for `μ = 1` it vanishes up to the time `5` of the picture. -/
def legRise (η ρ a μ u : ℝ) : ℝ :=
  (1 - μ) * (u * smoothStep 0 η u) +
    μ * (η ^ 2 / ρ * (legTime η ρ a u * smoothStep 5 6 (legTime η ρ a u)))

/-- At the start it vanishes. -/
theorem legRise_zero (hη : 0 < η) (ha : |a| ≤ 4) (μ : ℝ) : legRise η ρ a μ 0 = 0 := by
  simp [legRise, legTime_zero hη,
    smoothStep_of_le (show (5 : ℝ) < 6 by norm_num) (show a ≤ 5 by linarith [(abs_le.1 ha).2])]

/-- From the time `η` on it is the time. -/
theorem legRise_of_le (h : PictureScale η ρ) {u : ℝ} (hu : η ≤ u) (μ : ℝ) :
    legRise η ρ a μ u = u := by
  have h0 := h.speed_pos.ne'
  have h1 := (pow_pos h.pos 2).ne'
  rw [legRise, smoothStep_of_ge h.pos hu, smoothStep_of_ge (by norm_num) (six_le_legTime h hu),
    legTime_of_le h.pos hu]
  have := h.pos.ne'
  field_simp
  ring

/-- The rise at the start is flat. -/
theorem hasDerivAt_legRise_zero (hη : 0 < η) (ha : |a| ≤ 4) (μ : ℝ) :
    HasDerivAt (legRise η ρ a μ) 0 0 := by
  have hd : HasDerivAt (smoothStep 0 η) 0 0 := by
    refine ((contDiff_smoothStep 0 η).differentiable (by simp) 0).hasDerivAt.congr_deriv ?_
    have hmin : IsLocalMin (smoothStep 0 η) 0 :=
      Filter.Eventually.of_forall fun u => by
        rw [smoothStep_of_le hη le_rfl]
        exact smoothStep_nonneg _ _ _
    exact hmin.deriv_eq_zero
  have h1 : HasDerivAt (fun u => u * smoothStep 0 η u) 0 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul hd).congr_deriv (by simp [smoothStep_of_le hη le_rfl])
  have hc : Continuous (legTime η ρ a) :=
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_legTime η ρ a u).continuousAt
  have h2 : HasDerivAt (fun u => η ^ 2 / ρ * (legTime η ρ a u *
      smoothStep 5 6 (legTime η ρ a u))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds
      (show legTime η ρ a 0 < 5 by rw [legTime_zero hη]; linarith [(abs_le.1 ha).2]))] with u hu
    simp [smoothStep_of_le (show (5 : ℝ) < 6 by norm_num) hu.le]
  exact ((h1.const_mul (1 - μ)).add (h2.const_mul μ)).congr_deriv (by ring)

/-- Up to the time `η` it is small. -/
theorem abs_legRise_le (h : PictureScale η ρ) (ha : |a| ≤ 4) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Icc 0 η) : |legRise η ρ a μ u| ≤ 2 * η := by
  have hρ := h.speed_pos
  have hη := h.pos
  have s0 := smoothStep_nonneg 0 η u
  have s1 := smoothStep_le_one 0 η u
  have h1 : |u * smoothStep 0 η u| ≤ 2 * η := by
    rw [abs_mul, abs_of_nonneg hu.1, abs_of_nonneg s0]
    nlinarith [hu.1, hu.2]
  have h2 : |η ^ 2 / ρ * (legTime η ρ a u * smoothStep 5 6 (legTime η ρ a u))| ≤ 2 * η := by
    rw [abs_mul, abs_mul, abs_of_nonneg (smoothStep_nonneg _ _ _),
      abs_of_pos (div_pos (pow_pos hη 2) hρ)]
    have hT : |legTime η ρ a u| ≤ 4 + ρ / η := by
      rw [legTime]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - smoothStep 0 η u by linarith)]
        exact (mul_le_mul_of_nonneg_left (show 1 - smoothStep 0 η u ≤ 1 by linarith)
          (abs_nonneg a)).trans (by linarith)
      · rw [abs_of_nonneg (div_nonneg (mul_nonneg hρ.le hu.1) (pow_nonneg hη.le 2))]
        calc ρ * u / η ^ 2 ≤ ρ * η / η ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hρ.le) (by positivity)
          _ = ρ / η := by field_simp
    calc η ^ 2 / ρ * (|legTime η ρ a u| * smoothStep 5 6 (legTime η ρ a u))
        ≤ η ^ 2 / ρ * ((4 + ρ / η) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hT (smoothStep_le_one _ _ _)
            (smoothStep_nonneg _ _ _) (by positivity)) (by positivity)
      _ = 4 * η ^ 2 / ρ + η := by field_simp
      _ ≤ 2 * η := by
          have : 4 * η ^ 2 / ρ ≤ η := by
            rw [div_le_iff₀ hρ]
            nlinarith [h.reach]
          linarith
  rw [legRise]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (1 - μ), abs_mul μ, abs_of_nonneg (sub_nonneg.2 hμ.2), abs_of_nonneg hμ.1]
  calc _ ≤ (1 - μ) * (2 * η) + μ * (2 * η) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hμ.2))
          (mul_le_mul_of_nonneg_left h2 hμ.1)
    _ = 2 * η := by ring

namespace LegPicture

/-- The leg `k` of a picture at the size `η`, in the coordinates of the vertex, for a half edge of
horizontal speed `ρ` and speed `z` along the framing. -/
def leg (P : LegPicture n) (η ρ z μ : ℝ) (k : Fin n) (u : ℝ) : ℝ × ℝ × ℝ :=
  (η ^ 2 * (P.curve k (legTime η ρ (P.start k) u)).1,
    η ^ 2 * (P.curve k (legTime η ρ (P.start k) u)).2,
    z * legRise η ρ (P.start k) μ u)

namespace IsGood

variable {P : LegPicture n} {θ : Fin n → ℝ} (hP : P.IsGood θ) {z μ : ℝ} {k : Fin n} {u : ℝ}
include hP

/-- A leg starts at its place. -/
theorem leg_zero (hη : 0 < η) :
    P.leg η ρ z μ k 0 =
      (η ^ 2 * (P.box (P.place k, 0)).1, η ^ 2 * (P.box (P.place k, 0)).2, 0) := by
  simp [LegPicture.leg, legTime_zero hη, hP.curve_start, legRise_zero hη (hP.start_le k)]

/-- From the time `η` on a leg is the straight half edge. -/
theorem leg_of_le (h : PictureScale η ρ) (hu : η ≤ u) :
    P.leg η ρ z μ k u = (ρ * u * cos (θ k), ρ * u * sin (θ k), z * u) := by
  have h1 := (pow_pos h.pos 2).ne'
  have h6 := six_le_legTime (a := P.start k) h hu
  rw [LegPicture.leg, legRise_of_le h hu, hP.ray k _ (by linarith), legTime_of_le h.pos hu]
  have := h.pos.ne'
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
    · simp only
      field_simp

/-- A leg is smooth. -/
theorem contDiff_leg : ContDiff ℝ ∞ (P.leg η ρ z μ k) := by
  have hs : ∀ a b : ℝ, ContDiff ℝ ∞ (smoothStep a b) := contDiff_smoothStep
  have hT : ContDiff ℝ ∞ (legTime η ρ (P.start k)) :=
    (contDiff_const.mul (contDiff_const.sub (hs 0 η))).add
      ((contDiff_const.mul contDiff_id).div_const _)
  have hc := (hP.curve_contDiff k).comp hT
  exact (contDiff_const.mul hc.fst).prodMk ((contDiff_const.mul hc.snd).prodMk
    (contDiff_const.mul ((contDiff_const.mul (contDiff_id.mul (hs 0 η))).add
      (contDiff_const.mul (contDiff_const.mul (hT.mul ((hs 5 6).comp hT)))))))

/-- Seen along the framing the velocity of a leg does not vanish. -/
theorem deriv_leg_ne_zero (h : PictureScale η ρ) (hu : 0 ≤ u) :
    (deriv (P.leg η ρ z μ k) u).1 ≠ 0 ∨ (deriv (P.leg η ρ z μ k) u).2.1 ≠ 0 := by
  set d := deriv (P.leg η ρ z μ k) u
  have hd : HasDerivAt (P.leg η ρ z μ k) d u :=
    (hP.contDiff_leg.differentiable (by simp) u).hasDerivAt
  have hc : HasDerivAt (fun u => P.curve k (legTime η ρ (P.start k) u))
      ((ρ / η ^ 2 - P.start k * deriv (smoothStep 0 η) u) •
        deriv (P.curve k) (legTime η ρ (P.start k) u)) u :=
    ((hP.curve_contDiff k).differentiable (by simp) _).hasDerivAt.scomp u
      (hasDerivAt_legTime η ρ _ u)
  have e1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u hd).unique
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hc).const_mul (η ^ 2))
  have e2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u hd).unique
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hc).const_mul (η ^ 2))
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_comp, Function.comp_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at e1 e2
  by_contra hne
  simp only [ne_eq, not_or, not_not] at hne
  have hpos := deriv_legTime_pos h (hP.start_le k) u
  have hη := (pow_pos h.pos 2).ne'
  refine hP.regular k _ (le_legTime h (hP.start_le k) hu) (Prod.ext ?_ ?_)
  · simpa [hη, hpos.ne'] using e1.symm.trans hne.1
  · simpa [hη, hpos.ne'] using e2.symm.trans hne.2

/-- The velocity of a leg at its start lies in the plane and descends. -/
theorem hasDerivAt_leg_zero (h : PictureScale η ρ) :
    ∃ x y : ℝ, y < 0 ∧ HasDerivAt (P.leg η ρ z μ k) (x, y, 0) 0 := by
  have hp := deriv_legTime_pos (η := η) h (hP.start_le k) 0
  set m := ρ / η ^ 2 - P.start k * deriv (smoothStep 0 η) 0
  have hc : HasDerivAt (fun u => P.curve k (legTime η ρ (P.start k) u))
      (m • deriv (P.curve k) (P.start k)) 0 := by
    have h0 := legTime_zero (ρ := ρ) (a := P.start k) h.pos
    have := ((hP.curve_contDiff k).differentiable (by simp) _).hasDerivAt.scomp (0 : ℝ)
      (hasDerivAt_legTime η ρ (P.start k) 0)
    rwa [h0] at this
  refine ⟨η ^ 2 * (m * (deriv (P.curve k) (P.start k)).1),
    η ^ 2 * (m * (deriv (P.curve k) (P.start k)).2), ?_, ?_⟩
  · exact mul_neg_of_pos_of_neg (pow_pos h.pos 2) (mul_neg_of_pos_of_neg hp (hP.descends k))
  · have hr := (hasDerivAt_legRise_zero (ρ := ρ) h.pos (hP.start_le k) μ).const_mul z
    have h1 : HasDerivAt (fun u => η ^ 2 * (P.curve k (legTime η ρ (P.start k) u)).1)
        (η ^ 2 * (m * (deriv (P.curve k) (P.start k)).1)) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hc).const_mul (η ^ 2)
    have h2 : HasDerivAt (fun u => η ^ 2 * (P.curve k (legTime η ρ (P.start k) u)).2)
        (η ^ 2 * (m * (deriv (P.curve k) (P.start k)).2)) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hc).const_mul (η ^ 2)
    have h3 := h1.prodMk (h2.prodMk hr)
    rw [mul_zero] at h3
    exact h3

/-- Legs are disjoint, also seen along the framing. -/
theorem leg_disjoint {η ρ ρ' z' : ℝ} (h : PictureScale η ρ) (h' : PictureScale η ρ') {l : Fin n}
    {u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (h1 : (P.leg η ρ z μ k u).1 = (P.leg η ρ' z' μ l u').1)
    (h2 : (P.leg η ρ z μ k u).2.1 = (P.leg η ρ' z' μ l u').2.1) :
    k = l ∧ (ρ = ρ' → u = u') := by
  have hη := (pow_pos h.pos 2).ne'
  obtain ⟨rfl, ht⟩ := hP.disjoint k l _ _ (le_legTime h (hP.start_le k) hu)
    (le_legTime h' (hP.start_le l) hu')
    (Prod.ext (mul_left_cancel₀ hη h1) (mul_left_cancel₀ hη h2))
  exact ⟨rfl, fun e => (strictMono_legTime h (hP.start_le k)).injective (by rw [ht, e])⟩

/-- A leg meets its rectangle only in its first point. -/
theorem leg_box (h : PictureScale η ρ) (hu : 0 ≤ u) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : P.leg η ρ z μ k u = (η ^ 2 * (P.box q).1, η ^ 2 * (P.box q).2, 0)) :
    u = 0 ∧ q.2 = 0 := by
  have hη := (pow_pos h.pos 2).ne'
  simp only [LegPicture.leg, Prod.mk.injEq] at he
  obtain ⟨e1, e2⟩ := hP.place_eq (le_legTime h (hP.start_le k) hu) hq
    (Prod.ext (mul_left_cancel₀ hη he.1) (mul_left_cancel₀ hη he.2.1))
  exact ⟨(strictMono_legTime h (hP.start_le k)).injective (e1.trans (legTime_zero h.pos).symm),
    by rw [e2]⟩

/-- A leg of small size stays near the vertex up to the time `η`. -/
theorem norm_leg_le (h : PictureScale η ρ) (hμ : μ ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc 0 η) :
    ‖P.leg η ρ z μ k u‖ ≤ (5 + ρ + 2 * |z|) * η := by
  have hη := h.pos
  have hρ := h.speed_pos
  have hz : |z * legRise η ρ (P.start k) μ u| ≤ 2 * |z| * η := by
    rw [abs_mul]
    calc |z| * |legRise η ρ (P.start k) μ u| ≤ |z| * (2 * η) :=
          mul_le_mul_of_nonneg_left (abs_legRise_le h (hP.start_le k) hμ hu) (abs_nonneg z)
      _ = _ := by ring
  set s := legTime η ρ (P.start k) u
  have hs : P.start k ≤ s := le_legTime h (hP.start_le k) hu.1
  have hplane : η ^ 2 * ‖P.curve k s‖ ≤ (5 + ρ) * η := by
    rcases le_or_gt s 5 with h5 | h5
    · calc η ^ 2 * ‖P.curve k s‖ ≤ η ^ 2 * 5 :=
            mul_le_mul_of_nonneg_left (hP.curve_bound k s ⟨hs, h5⟩) (sq_nonneg η)
        _ ≤ (5 + ρ) * η := by nlinarith [h.le_one]
    · have hsη : s ≤ ρ / η := by
        have := (strictMono_legTime h (hP.start_le k)).monotone hu.2
        rw [legTime_of_le hη le_rfl] at this
        calc s ≤ ρ * η / η ^ 2 := this
          _ = ρ / η := by field_simp
      have hnorm : ‖P.curve k s‖ ≤ s := by
        rw [hP.ray k s h5.le, Prod.norm_def, norm_eq_abs, norm_eq_abs]
        refine max_le ?_ ?_ <;> rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s)]
        · exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
        · exact mul_le_of_le_one_right (by linarith) (abs_sin_le_one _)
      calc η ^ 2 * ‖P.curve k s‖ ≤ η ^ 2 * (ρ / η) :=
            mul_le_mul_of_nonneg_left (hnorm.trans hsη) (sq_nonneg η)
        _ = ρ * η := by field_simp
        _ ≤ (5 + ρ) * η := by nlinarith
  have hab : ∀ y, |y| ≤ ‖P.curve k s‖ → |η ^ 2 * y| ≤ (5 + ρ) * η := fun y hy => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
    exact (mul_le_mul_of_nonneg_left hy (sq_nonneg η)).trans hplane
  have hzn : 0 ≤ |z| * η := mul_nonneg (abs_nonneg z) hη.le
  have hρn : 0 ≤ ρ * η := mul_nonneg hρ.le hη.le
  simp only [LegPicture.leg, Prod.norm_def, norm_eq_abs]
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith [hab (P.curve k s).1 (norm_fst_le (P.curve k s))]
  · nlinarith [hab (P.curve k s).2 (norm_snd_le (P.curve k s))]
  · nlinarith

end IsGood

end LegPicture

end Skein.SLnCounit

end
