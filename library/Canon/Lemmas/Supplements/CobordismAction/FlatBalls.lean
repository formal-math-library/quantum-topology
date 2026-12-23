import Canon.Lemmas.Supplements.CobordismAction.BeadBall
import Canon.Lemmas.Supplements.CobordismAction.FlatDiscs

/-!
# Paths between flat balls with a bead

The ball of revolution with a bead on its axis is joined to the flat ball whose first two times are
constant and which has the bead in its middle: the times change first, and then the strand.

## Main definitions

* `Supplements.ballPath`: the path of balls, with the strand unchanged.
* `Supplements.beadPath`: the path of strands in the flat ball.

## Main results

* `Supplements.π₀_beadBall`: the two balls are in one component.
-/

open scoped ContDiff Simplicial
open CategoryTheory Opposite CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

open AxisStrand (beaded)

variable {len : Fin 3 → ℕ}

/-- The times of the path of balls. -/
def ballPathTime (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : Fin 3 → ℝ :=
  ![(1 - ramp q.2) * q.1 0 + ramp q.2 * (1 / 2), (1 - ramp q.2) * -q.1 2 + ramp q.2 * (1 / 2),
    (1 - ramp q.2) * (q.1 0 ^ 2 + q.1 1 ^ 2 + 3 * q.1 2 ^ 2 - 2) +
      ramp q.2 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32)]

/-- The times are smooth. -/
theorem contDiff_ballPathTime : ContDiff ℝ ∞ ballPathTime := by
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hσ : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => ramp q.2 :=
    contDiff_ramp.comp contDiff_snd
  refine contDiff_pi.2 fun d => ?_
  have h₀ := hi 0
  have h₁ := hi 1
  have h₂ := hi 2
  fin_cases d
  · change ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) =>
      (1 - ramp q.2) * q.1 0 + ramp q.2 * (1 / 2)
    fun_prop
  · change ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) =>
      (1 - ramp q.2) * -q.1 2 + ramp q.2 * (1 / 2)
    fun_prop
  · change ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) =>
      (1 - ramp q.2) * (q.1 0 ^ 2 + q.1 1 ^ 2 + 3 * q.1 2 ^ 2 - 2) +
        ramp q.2 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32)
    fun_prop

/-- The derivative of the last time in a direction of `ℝ³`. -/
theorem fderiv_ballPathTime (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ ballPathTime q (v, 0) 2 =
      ((1 - ramp q.2) * 2 + ramp q.2 / 16) * (q.1 0 * v 0 + q.1 1 * v 1) +
        ((1 - ramp q.2) * 6 + ramp q.2 / 16) * (q.1 2 * v 2) := by
  obtain ⟨u, s⟩ := q
  have h := hasFDerivAt_pi'.1 ((contDiff_ballPathTime.differentiable (by simp)) (u, s)).hasFDerivAt
  have hu : ∀ i, HasFDerivAt (fun u : Fin 3 → ℝ => u i) (ContinuousLinearMap.proj i) u := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have hs := (h 2).comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u s)
  have hsq := ((hu 0).pow 2).add ((hu 1).pow 2)
  refine (DFunLike.congr_fun (hs.unique (((hsq.add (((hu 2).pow 2).const_mul 3)).sub_const
    2).const_mul (1 - ramp s) |>.add ((((hsq.add ((hu 2).pow 2)).mul_const 32⁻¹).const_add
      (1 / 2)).const_mul (ramp s)))) v).trans ?_
  simp
  ring

/-- The vertices of the index of a bead. -/
theorem val_beadVertex {i : Fin 3} (v : Fin (1 + 1) ↪o Fin ((morphismIndex 3 3 i).len + 1))
    (j : Fin (1 + 1)) : (v j : ℕ) = j := by
  have h₁ : (morphismIndex 3 3 i).len = 1 := by fin_cases i <;> rfl
  have h₂ : (v 0 : ℕ) < v 1 := v.strictMono one_pos
  revert j
  exact Fin.forall_fin_two.2 ⟨by rw [Fin.val_zero]; omega, by rw [Fin.val_one]; omega⟩

variable {v : ∀ i : Fin 3, Fin (1 + 1) ↪o Fin ((morphismIndex 3 3 i).len + 1)}

/-- The intervals of the path of balls. -/
def ballPathIntervals (v : ∀ i : Fin 3, Fin (1 + 1) ↪o Fin ((morphismIndex 3 3 i).len + 1))
    (i : Fin 3) : IntSimplex 1 1 :=
  .conv (fun i => ((i : ℕ) : ℝ)) ((ballCuts.intervals i).spatial fun _ => 0)
    (((coneIntervals 3 2 i).reindex (v i).toOrderHom).spatial fun _ => 0)

/-- The cuts of the ball are at opposite places. -/
theorem cut_ballCuts (i : Fin 3) (j : Fin (1 + 1)) (s : Fin 1 → ℝ) :
    ballCuts.cut i j s = (2 * ((j : ℕ) : ℝ) - 1) * ![15, 2, 7 / 2] i := by
  change ![![-15, 15], ![-2, 2], ![-(7 / 2), 7 / 2]] i j = _
  fin_cases i <;> fin_cases j <;> norm_num

section Intervals

variable {q : SpacePoint 1}

/-- The points over the box of the path. -/
theorem ballPath_of_mem_box (hq : flatTime ballPathTime q ∈ boxFamily (ballPathIntervals v)) :
    (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 + 3 * q.1 2 ^ 2 - 6) +
      ramp q.2.1 * ((q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32 - 1 / 2) < 0 := by
  have h := (hq 2).2
  change (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 + 3 * q.1 2 ^ 2 - 2) +
      ramp q.2.1 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32) <
    (1 - ramp q.2.1) * (7 / 2 + 1 / 2) +
      ramp q.2.1 * (if (v 2 (Fin.last 1) : ℕ) = 0 then 1 / 4 else 1) at h
  rw [val_beadVertex, Fin.val_last, if_neg one_ne_zero] at h
  linarith

/-- The points over the box of the path meet only the outer interval of the last direction, where
they are away from the middle. -/
theorem ballPath_of_mem_interval
    (hq : flatTime ballPathTime q ∈ boxFamily (ballPathIntervals v)) {i : Fin 3} {j}
    (ha : (ballPathIntervals v i).a j q.2 ≤ ballPathTime (q.1, q.2.1) i)
    (hb : ballPathTime (q.1, q.2.1) i ≤ (ballPathIntervals v i).b j q.2) :
    i = 2 ∧ 0 ≤ (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 + 3 * q.1 2 ^ 2 - 5) +
      ramp q.2.1 * ((q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32 - 1 / 4) := by
  have h := ballPath_of_mem_box hq
  let s : ExtSimplex 0 := ExtSimplex.map (fun _ => 0) q.2
  change (1 - ramp q.2.1) * (ballCuts.cut i j s.1 - ballWidth i) +
    ramp q.2.1 * (coneIntervals 3 2 i).a (v i j) s ≤ _ at ha
  change _ ≤ (1 - ramp q.2.1) * (ballCuts.cut i j s.1 + ballWidth i) +
    ramp q.2.1 * (coneIntervals 3 2 i).b (v i j) s at hb
  rw [cut_ballCuts] at ha hb
  obtain ⟨h₂, h₃⟩ := ramp_mem_Icc q.2.1
  have h₄ : 0 ≤ q.1 0 ^ 2 := sq_nonneg _
  have h₅ : 0 ≤ q.1 1 ^ 2 := sq_nonneg _
  have h₆ : 0 ≤ q.1 2 ^ 2 := sq_nonneg _
  have hv := val_beadVertex (v i) j
  have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
  match i with
  | 0 =>
    change (1 - ramp q.2.1) * ((2 * ((j : ℕ) : ℝ) - 1) * 15 - 1) +
      ramp q.2.1 * (if (v 0 j : ℕ) = 0 then 0 else 3 / 4) ≤
        (1 - ramp q.2.1) * q.1 0 + ramp q.2.1 * (1 / 2) at ha
    change (1 - ramp q.2.1) * q.1 0 + ramp q.2.1 * (1 / 2) ≤
      (1 - ramp q.2.1) * ((2 * ((j : ℕ) : ℝ) - 1) * 15 + 1) +
        ramp q.2.1 * (if (v 0 j : ℕ) = 0 then 1 / 4 else 1) at hb
    rw [hv] at ha hb
    generalize ramp q.2.1 = t at *
    have h₇ : q.1 0 ^ 2 < 4 ^ 2 := by
      by_contra! h₇
      nlinarith
    obtain ⟨h₈, h₉⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h₇ zero_le_four)
    exfalso
    rcases hj with hj | hj <;> norm_num [hj] at ha hb <;> nlinarith
  | 1 =>
    change (1 - ramp q.2.1) * ((2 * ((j : ℕ) : ℝ) - 1) * 2 - 1 / 4) +
      ramp q.2.1 * (if (v 1 j : ℕ) = 0 then 0 else 3 / 4) ≤
        (1 - ramp q.2.1) * -q.1 2 + ramp q.2.1 * (1 / 2) at ha
    change (1 - ramp q.2.1) * -q.1 2 + ramp q.2.1 * (1 / 2) ≤
      (1 - ramp q.2.1) * ((2 * ((j : ℕ) : ℝ) - 1) * 2 + 1 / 4) +
        ramp q.2.1 * (if (v 1 j : ℕ) = 0 then 1 / 4 else 1) at hb
    rw [hv] at ha hb
    generalize ramp q.2.1 = t at *
    have h₇ : (1 - t) * (7 / 4) + t / 4 ≤ (1 - t) * |q.1 2| := by
      have h₈ := mul_le_mul_of_nonneg_left (le_abs_self (q.1 2)) (sub_nonneg.2 h₃)
      have h₉ := mul_le_mul_of_nonneg_left (neg_le_abs (q.1 2)) (sub_nonneg.2 h₃)
      rcases hj with hj | hj <;> norm_num [hj] at ha hb <;> linarith
    have h₈ : 7 / 4 ≤ |q.1 2| := by
      by_contra! h₈
      have h₉ := mul_nonneg (sub_nonneg.2 h₃) (sub_nonneg.2 h₈.le)
      obtain rfl : t = 0 := by linarith
      linarith
    have h₉ := mul_le_mul_of_nonneg_right h₇ (abs_nonneg (q.1 2))
    have h₁₀ : |q.1 2| * |q.1 2| = q.1 2 ^ 2 := (abs_mul_abs_self _).trans (sq _).symm
    exfalso
    nlinarith
  | 2 =>
    change (1 - ramp q.2.1) * ((2 * ((j : ℕ) : ℝ) - 1) * (7 / 2) - 1 / 2) +
      ramp q.2.1 * (if (v 2 j : ℕ) = 0 then 0 else 3 / 4) ≤
        (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 + 3 * q.1 2 ^ 2 - 2) +
          ramp q.2.1 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32) at ha
    change (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 + 3 * q.1 2 ^ 2 - 2) +
        ramp q.2.1 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32) ≤
      (1 - ramp q.2.1) * ((2 * ((j : ℕ) : ℝ) - 1) * (7 / 2) + 1 / 2) +
        ramp q.2.1 * (if (v 2 j : ℕ) = 0 then 1 / 4 else 1) at hb
    rw [hv] at ha hb
    generalize ramp q.2.1 = t at *
    refine ⟨rfl, ?_⟩
    rcases hj with hj | hj <;> norm_num [hj] at ha hb
    · nlinarith
    · linarith

/-- The times of the path. -/
theorem isTimeMap_ballPath :
    IsTimeMap (ballPathIntervals v) ballPathTime (Set.univ : Set (SpacePoint 1)) where
  smooth := contDiff_ballPathTime
  isOpen := isOpen_univ
  isClosed _ _ _ := Set.mem_univ _
  bounded := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 4)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have h := ballPath_of_mem_box hq.2
    obtain ⟨h₂, h₃⟩ := ramp_mem_Icc q.2.1
    have h₄ : 0 ≤ q.1 0 ^ 2 := sq_nonneg _
    have h₅ : 0 ≤ q.1 1 ^ 2 := sq_nonneg _
    have h₆ : 0 ≤ q.1 2 ^ 2 := sq_nonneg _
    generalize ramp q.2.1 = t at *
    have h₇ : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 < 4 ^ 2 := by
      by_contra! h₇
      nlinarith
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_four]
    exact fun i => match i with
      | 0 => abs_le_of_sq_le_sq (by linarith) zero_le_four
      | 1 => abs_le_of_sq_le_sq (by linarith) zero_le_four
      | 2 => abs_le_of_sq_le_sq (by linarith) zero_le_four
  cut i j q hq ha hb w := by
    obtain ⟨rfl, h⟩ := ballPath_of_mem_interval hq.2 ha hb
    obtain ⟨h₂, h₃⟩ := ramp_mem_Icc q.2.1
    have h₄ : ((1 - ramp q.2.1) * 2 + ramp q.2.1 / 16) * (q.1 0 ^ 2 + q.1 1 ^ 2) +
        ((1 - ramp q.2.1) * 6 + ramp q.2.1 / 16) * q.1 2 ^ 2 ≠ 0 := fun h₅ => by linarith
    obtain ⟨r, hr⟩ : ∃ r, r * _ = w 2 := ⟨_, div_mul_cancel₀ (w 2) h₄⟩
    refine ⟨fun i => r * q.1 i, fun j' hj => ?_⟩
    obtain rfl : j' = 2 := by omega
    rw [fderiv_ballPathTime, ← hr]
    ring

end Intervals

/-- The path from the ball of revolution to the flat ball, with the strand unchanged. -/
def ballPath (e : GapBead len)
    (v : ∀ i : Fin 3, Fin (1 + 1) ↪o Fin ((morphismIndex 3 3 i).len + 1)) :
    FlatTuple (Cell.standard len) 1 (fun _ => 1) 1 3 :=
  have h := isTimeMap_ballPath (v := v)
  { op := toVertex len 1
    I := ballPathIntervals v
    time := ballPathTime
    place := Prod.fst
    read := Prod.fst
    coord := strandCoord e.1.1 e.1.2 (1 / 4) (fun _ _ => 0) ((beaded e).heightWith 1)
    tube := strandTube (1 / 4) fun _ _ => 0
    part _ := Set.univ
    isOpen_part _ := isOpen_univ
    disjoint := Subsingleton.pairwise
    isTimeMap := by
      rw [Set.iUnion_const]
      exact h
    isPositionMap := by
      rw [Set.iUnion_const]
      exact h.isPositionMap
    isStraightPicture := by
      rw [Set.iUnion_const]
      refine isStraightPicture_strand _ e.1.1.2 e.1.2.2 (by norm_num) (fun _ => contDiff_const)
        ((beaded e).isStrandHeight 1) (fun q hq i hi j h => ?_) fun q hq j h₁ h₂ => ?_
      · exact hi (ballPath_of_mem_interval hq.1.2 h.1 h.2).1
      · obtain ⟨-, h₃⟩ := ballPath_of_mem_interval hq.1.2 h₁ h₂
        have h₄ : ∀ x : ℝ, abs (x - 0) < 1 / 4 → x ^ 2 < (1 / 4) ^ 2 := fun x hx =>
          sq_lt_sq.2 (by rwa [sub_zero, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hx)
        have h₅ := h₄ _ hq.2.1
        have h₆ := h₄ _ hq.2.2
        obtain ⟨h₇, h₈⟩ := ramp_mem_Icc q.2.1
        have h₉ : (5 / 4) ^ 2 ≤ q.1 2 ^ 2 := by
          by_contra! h₉
          nlinarith
        refine ⟨?_, ?_⟩
        · rw [AxisStrand.fderiv_heightWith]
          refine (beaded e).deriv_eq_zero _ fun h => ?_
          nlinarith [h.1, h.2]
        · rw [fderiv_ballPathTime]
          change _ * (q.1 0 * 0 + q.1 1 * 0) + _ * (q.1 2 * 1) ≠ 0
          rw [mul_zero, mul_zero, add_zero, mul_zero, zero_add, mul_one]
          refine mul_ne_zero (by linarith) fun h => ?_
          rw [h] at h₉
          norm_num at h₉ }

/-! ### The path of strands -/

/-- A strand that rests next to a gap is far from it. -/
theorem four_le_sq_of_gapSlope_eq_zero {t : ℝ} (h : gapSlope t = 0) : 4 ≤ t ^ 2 := by
  by_contra! h'
  exact (Real.smoothTransition.pos_of_pos (sub_pos.2 h')).ne' h

/-- The functions of the coordinates along the path of strands. -/
def beadPathCoord (e : GapBead len) : Fin 3 → ℝ × (Fin 2 → ℝ) → ℝ :=
  ![fun p => 4 * (e.1.1 : ℝ) + (4 - 3 * ramp p.2) * p.1,
    fun p => 4 * (e.1.2 : ℝ) + (4 - 3 * ramp p.2) * p.1,
    fun p => (1 - ramp p.2) * (beaded e).height p.1 + ramp p.2 * (4 * e.2 + gapHeight p.1)]

/-- The functions are smooth. -/
theorem contDiff_beadPathCoord (e : GapBead len) (i : Fin 3) :
    ContDiff ℝ ∞ (beadPathCoord e i) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => ramp q.2 :=
    contDiff_ramp.comp contDiff_snd
  have h₁ : ∀ t : ℝ, ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) => t + (4 - 3 * ramp p.2) * p.1 :=
    fun t => by fun_prop
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) => (beaded e).height p.1 :=
    (beaded e).smooth.comp contDiff_fst
  have h₃ : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) => gapHeight p.1 :=
    contDiff_gapHeight.comp contDiff_fst
  fin_cases i
  exacts [h₁ _, h₁ _, ((contDiff_const.sub hσ).mul h₂).add (hσ.mul (contDiff_const.add h₃))]

/-- The slopes of the functions. -/
theorem coordinateSlope_beadPathCoord (e : GapBead len) (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    coordinateSlope (beadPathCoord e) q = ![4 - 3 * ramp q.2, 4 - 3 * ramp q.2,
      (1 - ramp q.2) * deriv (beaded e).height (q.1 2) + ramp q.2 * gapSlope (q.1 2)] := by
  have h := fun i => ((contDiff_beadPathCoord e i).differentiable (by simp)
    (q.1 i, q.2)).hasFDerivAt.comp (q.1 i) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q.1 i) q.2)
  have h₁ : ∀ i, HasDerivAt (fun t => beadPathCoord e i (t, q.2))
      (coordinateSlope (beadPathCoord e) q i) (q.1 i) := fun i => (h i).hasDerivAt
  have h₂ : ∀ t x : ℝ, HasDerivAt (fun x => t + (4 - 3 * ramp q.2) * x) (4 - 3 * ramp q.2) x :=
    fun t x => (((hasDerivAt_id x).const_mul _).const_add t).congr_deriv (mul_one _)
  funext i
  match i with
  | 0 => exact (h₁ 0).unique (h₂ _ _)
  | 1 => exact (h₁ 1).unique (h₂ _ _)
  | 2 => exact (h₁ 2).unique (.fun_add ((((beaded e).smooth.differentiable (by simp))
      (q.1 2)).hasDerivAt.const_mul (1 - ramp q.2)) (((hasDerivAt_gapHeight (q.1 2)).const_add
        (4 * ((e.2 : ℕ) : ℝ))).const_mul (ramp q.2)))

/-- Far from the gap the strands are over an interval. -/
theorem inStandard_beadPathCoord (e : GapBead len) {p : ℝ × (Fin 2 → ℝ)} (hp : 4 ≤ p.1 ^ 2) :
    InStandard (len 2) (beadPathCoord e 2 p) := by
  obtain ⟨h₁, h₂⟩ := ramp_mem_Icc p.2
  obtain ⟨h₃, h₄⟩ := abs_le.1 (abs_gapHeight_le p.1)
  change InStandard (len 2) ((1 - ramp p.2) * (4 * ((e.2 : ℕ) : ℝ) - 2 +
    4 * AxisStrand.beadStep p.1) + ramp p.2 * (4 * ((e.2 : ℕ) : ℝ) + gapHeight p.1))
  generalize ramp p.2 = t at *
  have h₅ : |2| ≤ |p.1| := sq_le_sq.1 (by linarith)
  rw [abs_two] at h₅
  rcases le_abs.1 h₅ with h₆ | h₆
  · have h₇ : 1 ≤ gapHeight p.1 := (gapHeight_of_abs_le (by norm_num)).symm.trans_le
      (monotone_gapHeight (by linarith : 1 ≤ p.1))
    rw [AxisStrand.beadStep_of_ge (by linarith)]
    refine ⟨e.2.succ, ?_, ?_⟩ <;> rw [Fin.val_succ] <;> push_cast <;> nlinarith
  · have h₇ : gapHeight p.1 ≤ -1 := (monotone_gapHeight (by linarith : p.1 ≤ -1)).trans_eq
      (gapHeight_of_abs_le (by norm_num))
    rw [AxisStrand.beadStep_of_le (by linarith)]
    refine ⟨e.2.castSucc, ?_, ?_⟩ <;> rw [Fin.val_castSucc] <;> nlinarith

/-- The path of strands in the flat ball. -/
def beadPath (e : GapBead len)
    (v : ∀ i : Fin 3, Fin (1 + 1) ↪o Fin ((morphismIndex 3 3 i).len + 1)) :
    FlatTuple (Cell.standard len) 1 (fun _ => 1) 1 3 :=
  let f : Fin (1 + 1) →o Fin (0 + 1) := OrderHom.const _ 0
  { ((flatBall e).reindex fun i => (v i).toOrderHom).spatial f with
    coord := beadPathCoord e
    tube := gapTube e.1.1 e.1.2 (beadPathCoord e)
    isStraightPicture := by
      have hslope := fun q : SpacePoint 1 => coordinateSlope_beadPathCoord e (q.1, q.2.1)
      have hσ := fun q : SpacePoint 1 => ramp_mem_Icc q.2.1
      have h₀ := fun t => (beaded e).nonneg t
      refine isStraightPicture_gap _ e.1.1.2 e.1.2.2 (contDiff_beadPathCoord e)
        (fun q _ i hi => ?_) (fun q _ => ?_) (fun q _ => ?_) (fun q _ h => ?_)
        (fun q hq i hi j h => ?_) fun q hq j h₁ h₂ => ?_
      · rw [hslope]
        have h : 0 < 4 - 3 * ramp q.2.1 := by linarith [(hσ q).2]
        fin_cases i
        exacts [h, h, absurd rfl hi]
      · have h₁ : ((e.2 : ℕ) : ℝ) + 1 ≤ len 2 := by exact_mod_cast e.2.2
        have h₂ : (0 : ℝ) ≤ ((e.2 : ℕ) : ℝ) := Nat.cast_nonneg _
        obtain ⟨h₃, h₄⟩ := abs_le.1 (abs_gapHeight_le (q.1 2))
        exact convex_Ioo (-3) (4 * (len 2 : ℝ) - 1) ((beaded e).mem (q.1 2))
          ⟨by linarith, by linarith⟩ (sub_nonneg.2 (hσ q).2) (hσ q).1 (sub_add_cancel _ _)
      · exact (add_nonneg (mul_nonneg (sub_nonneg.2 (hσ q).2) (h₀ _))
          (mul_nonneg (hσ q).1 (gapSlope_mem _).1)).trans_eq (congrFun (hslope q) 2).symm
      · have h₁ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 (hσ q).2) (h₀ _))
          (mul_nonneg (hσ q).1 (gapSlope_mem _).1)).1 ((congrFun (hslope q) 2).symm.trans h)
        rcases mul_eq_zero.1 h₁.2 with h₂ | h₂
        · have h₃ := h₁.1
          rw [h₂, sub_zero, one_mul] at h₃
          have h₄ : beadPathCoord e 2 (q.1 2, q.2.1) = (beaded e).height (q.1 2) := by
            change (1 - ramp q.2.1) * (beaded e).height (q.1 2) + ramp q.2.1 * _ = _
            rw [h₂, sub_zero, one_mul, zero_mul, add_zero]
          exact h₄ ▸ (beaded e).rest _ h₃
        · exact inStandard_beadPathCoord e (four_le_sq_of_gapSlope_eq_zero h₂)
      · exact hi (le_sum_sq_of_mem_interval (q := moveParam f q) (Fin.le_last i) h.1 h.2).1
      · have h₃ := (le_sum_sq_of_mem_interval (q := moveParam f q) (k := 2) (i := 2) (j := v 2 j)
          le_rfl h₁ h₂).2
        have h₄ (t u : ℝ) (h : abs (t + (4 - 3 * ramp q.2.1) * u - t) < 1) : u ^ 2 < 1 := by
          rw [add_sub_cancel_left, ← sq_lt_one_iff_abs_lt_one, mul_pow] at h
          exact lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg u)
            (one_le_pow₀ (by linarith [(hσ q).2]))) h
        have h₅ := h₄ _ _ hq.2.1
        have h₆ := h₄ _ _ hq.2.2
        have e₂ : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
        rw [e₂, Fin.sum_univ_three] at h₃
        change 8 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 at h₃
        have h₇ : 4 ≤ q.1 2 ^ 2 := by linarith
        have hd : ∀ w, fderiv ℝ (pullParam f (radialTime 2)) (q.1, q.2.1) (w, 0) 2 =
            (∑ i ∈ Finset.Iic 2, q.1 i * w i) / 16 := fun w =>
          (congrFun (fderiv_pullParam f (contDiff_radialTime 2) (q.1, q.2.1) w) 2).trans
            (fderiv_radialTime_self 2 _ w)
        refine ⟨inStandard_beadPathCoord e h₇, fun w _ => mul_eq_zero_of_left
          ((congrFun (hslope q) 2).trans ?_) _, (hd _).trans_ne ?_⟩
        · change (1 - ramp q.2.1) * deriv (beaded e).height (q.1 2) +
            ramp q.2.1 * gapSlope (q.1 2) = 0
          rw [gapSlope_of_four_le h₇, (beaded e).deriv_eq_zero _ fun h => by nlinarith [h.1, h.2],
            mul_zero, mul_zero, add_zero]
        · rw [e₂, Fin.sum_univ_three]
          simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
          intro h
          have : q.1 2 = 0 := by linarith
          rw [this] at h₇
          linarith }

/-! ### The ends of the paths -/

section Ends

variable {e : GapBead len} {f f' : Fin (0 + 1) →o Fin (1 + 1)}

/-- The weight at an end of a path. -/
theorem ramp_pushforward {j : Fin 2} (hf : f 0 = j) (s : ExtSimplex 0) :
    ramp (ExtSimplex.pushforward f s.1) = ((j : ℕ) : ℝ) :=
  hf ▸ ramp_vertex f s

/-- Constant intervals at an end of a path. -/
theorem spatial_const_spatial {k : ℕ} (I : IntSimplex k 0) :
    (I.spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))).spatial f = I :=
  (IntSimplex.spatial_comp _ _ _).symm.trans
    ((congrArg I.spatial (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
      (IntSimplex.spatial_id _))

/-- The path of balls starts at the ball of revolution. -/
theorem ballPath_spatial_of_eq_zero (hf : f 0 = 0) :
    ((ballPath e v).spatial f).toTuple = beadBall e := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 0 := fun s =>
    (ramp_pushforward hf s).trans Nat.cast_zero
  refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun u s => ?_) (fun u s => rfl)
    (fun i t s => ?_) (fun j => ?_) fun _ q _ => Iff.rfl
  · refine (IntSimplex.conv_spatial _ _ _ _).trans ((IntSimplex.conv_eq_left (fun j => ?_) _
      _).trans (spatial_const_spatial _))
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact (congrArg (fun j : Fin 2 => ((j : ℕ) : ℝ)) hf).trans Nat.cast_zero
  · change ballPathTime (u, ExtSimplex.pushforward f s.1) = revolutionTime _ _ (u, s.1)
    rw [ballPathTime, hσ]
    funext i
    match i with
    | 0 =>
      change (1 - 0) * u 0 + 0 * (1 / 2) = u 0
      ring
    | 1 =>
      change (1 - 0) * -u 2 + 0 * (1 / 2) = 0 * (u 0 ^ 2 + u 1 ^ 2) + -u 2
      ring
    | 2 =>
      change (1 - 0) * (u 0 ^ 2 + u 1 ^ 2 + 3 * u 2 ^ 2 - 2) + 0 * _ =
        1 * (u 0 ^ 2 + u 1 ^ 2) +
          (0 * (u 2 - 0) ^ 3 + 3 * (u 2 - 0) ^ 2 - 2 + 3 * 0 * (1 - 1) * u 2)
      ring
  · fin_cases i <;> rfl
  · exact congrArg (timeDomain _ _) (Set.ext fun q => ⟨fun _ =>
      congrArg Fin.succ (Subsingleton.elim (α := Fin 1) 0 j), fun _ => trivial⟩)

/-- The path of balls ends where the path of strands starts. -/
theorem ballPath_spatial_of_eq_one (hf : f 0 = 1) (hf' : f' 0 = 0) :
    ((ballPath e v).spatial f).toTuple = ((beadPath e v).spatial f').toTuple := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 1 := fun s =>
    (ramp_pushforward hf s).trans Nat.cast_one
  have hσ' : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f' s.1) = 0 := fun s =>
    (ramp_pushforward hf' s).trans Nat.cast_zero
  have hc : ∀ i t, ∀ s : ExtSimplex 0,
      strandCoord e.1.1 e.1.2 (1 / 4) (fun _ _ => 0) ((beaded e).heightWith 1) i
        (t, ExtSimplex.pushforward f s.1) =
          beadPathCoord e i (t, ExtSimplex.pushforward f' s.1) := fun i t s => by
    match i with
    | 0 =>
      change 4 * (e.1.1 : ℝ) + (1 / 4)⁻¹ * (t - 0) = 4 * e.1.1 + (4 - 3 * ramp _) * t
      rw [hσ']
      ring
    | 1 =>
      change 4 * (e.1.2 : ℝ) + (1 / 4)⁻¹ * (t - 0) = 4 * e.1.2 + (4 - 3 * ramp _) * t
      rw [hσ']
      ring
    | 2 =>
      change (beaded e).height t = (1 - ramp _) * (beaded e).height t + ramp _ * _
      rw [hσ', sub_zero, one_mul, zero_mul, add_zero]
  refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun u s => ?_)
    (fun u s => funext fun i => (if_pos (Fin.le_last i)).symm) hc (fun _ => rfl) fun _ q _ => ?_
  · refine (IntSimplex.conv_spatial _ _ _ _).trans ((IntSimplex.conv_eq_right (fun j => ?_) _
      _).trans ((spatial_const_spatial _).trans (spatial_const_spatial _).symm))
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact (congrArg (fun j : Fin 2 => ((j : ℕ) : ℝ)) hf).trans Nat.cast_one
  · refine Eq.trans ?_ (radialTime_two (u, _)).symm
    change ballPathTime (u, ExtSimplex.pushforward f s.1) = _
    simp only [ballPathTime, hσ, sub_self, one_mul, zero_mul, zero_add]
  · change moveParam f q ∈ strandTube (1 / 4) (fun _ _ => 0) ↔
      abs (beadPathCoord e 0 (q.1 0, ExtSimplex.pushforward f' q.2.1) - 4 * e.1.1) < 1 ∧
        abs (beadPathCoord e 1 (q.1 1, ExtSimplex.pushforward f' q.2.1) - 4 * e.1.2) < 1
    rw [← hc, ← hc, ← gapTube_strandCoord (a := e.1.1) (b := e.1.2)
      (χ := (beaded e).heightWith 1) (by norm_num)]
    rfl

/-- The path of strands ends at the flat ball. -/
theorem beadPath_spatial_of_eq_one (hf : f 0 = 1) : ((beadPath e v).spatial f).toTuple =
    (flatBall e).toTuple.reindex fun i => (v i).toOrderHom := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 1 := fun s =>
    (ramp_pushforward hf s).trans Nat.cast_one
  have hc : ∀ i t, ∀ s : ExtSimplex 0, beadPathCoord e i (t, ExtSimplex.pushforward f s.1) =
      gapCoord e.1.1 e.1.2 (fun t => 4 * e.2 + gapHeight t) i (t, s.1) := fun i t s => by
    match i with
    | 0 =>
      change 4 * (e.1.1 : ℝ) + (4 - 3 * ramp _) * t = 4 * e.1.1 + t
      rw [hσ]
      ring
    | 1 =>
      change 4 * (e.1.2 : ℝ) + (4 - 3 * ramp _) * t = 4 * e.1.2 + t
      rw [hσ]
      ring
    | 2 =>
      change (1 - ramp _) * (beaded e).height t + ramp _ * _ = _
      rw [hσ, sub_self, one_mul, zero_mul, zero_add]
      rfl
  rw [← FlatTuple.toTuple_reindex]
  refine FlatTuple.toTuple_congr rfl (funext fun i => spatial_const_spatial _) (fun u s => rfl)
    (fun u s => rfl) hc (fun _ => rfl) fun _ q _ => ?_
  change abs (beadPathCoord e 0 (q.1 0, ExtSimplex.pushforward f q.2.1) - 4 * e.1.1) < 1 ∧
    abs (beadPathCoord e 1 (q.1 1, ExtSimplex.pushforward f q.2.1) - 4 * e.1.2) < 1 ↔
      q ∈ gapTube e.1.1 e.1.2 (gapCoord e.1.1 e.1.2 fun t => 4 * e.2 + gapHeight t)
  rw [hc, hc]
  rfl

end Ends

/-- **The ball of revolution with a bead and the flat ball** are in one component. -/
theorem π₀_beadBall (e : GapBead len) :
    SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op fun _ => .mk 1)) (beadBall e) =
      SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op fun _ => .mk 1))
        ((flatBall e).toTuple.reindex fun i => (v i).toOrderHom) := by
  refine (congrArg _ (ballPath_spatial_of_eq_zero (v := v) rfl).symm).trans
    ((FlatTuple.π₀_mk_eq (K := op fun _ => .mk 1) (ballPath e v)).trans
      ((congrArg _ (ballPath_spatial_of_eq_one rfl ?_)).trans
        ((FlatTuple.π₀_mk_eq (K := op fun _ => .mk 1) (beadPath e v)).trans
          (congrArg _ (beadPath_spatial_of_eq_one rfl)))))
  rfl

end Supplements
