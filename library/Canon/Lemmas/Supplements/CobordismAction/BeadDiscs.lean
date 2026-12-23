import Canon.Lemmas.Supplements.CobordismAction.TurnedDisc

/-!
# Discs times an interval with a bead

When the third time of a disc times an interval with a bead depends on the last coordinate alone,
this coordinate can be stretched until the bead and the cuts are at the places which they have in a
standard cell, and the height of the strand can be moved to the last coordinate.  So the half of a
shell with a bead is joined to a disc with a straight strand between two standard intervals.

## Main definitions

* `Supplements.IsBeadSelection`: the intervals around the disc.
* `Supplements.stretchDisc`: the path.

## Main results

* `Supplements.π₀_beadDisc`: the two discs are in one component.
-/

open scoped ContDiff
open CategoryTheory Opposite HigherBord HigherFusion

noncomputable section

namespace Supplements

open AxisStrand (beaded)

variable {len : Fin 3 → ℕ}

/-- The selection of the intervals beyond the disc and of those at the ends of the interval `j` of
the last direction. -/
structure IsBeadSelection (j : Fin (len 2))
    (g : ∀ i, Fin (1 + 1) →o Fin (roundLength (len 2) i + 1)) : Prop where
  /-- The first and the last interval of the first direction. -/
  fst : ∀ i, g 0 i = (![0, 3] : Fin 2 → Fin 4) i
  /-- The first and the last interval of the second direction. -/
  snd : ∀ i, g 1 i = (![0, 2] : Fin 2 → Fin 3) i
  /-- The ends in the last direction. -/
  last : ∀ i, g 2 i = ![j.castSucc, j.succ] i

/-- The place on the axis of the half of the shell which corresponds to the last coordinate on the
way. -/
def stretch (j : ℕ) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  (1 - ramp p.2) * p.1 + ramp p.2 * ((p.1 + 7 - 4 * j) / 6)

/-- The corresponding place depends smoothly on the last coordinate. -/
theorem contDiff_stretch (j : ℕ) : ContDiff ℝ ∞ (stretch j) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => ramp q.2 := contDiff_ramp.comp contDiff_snd
  change ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) =>
    (1 - ramp p.2) * p.1 + ramp p.2 * ((p.1 + 7 - 4 * j) / 6)
  fun_prop

/-- The slope of the corresponding place. -/
theorem hasDerivAt_stretch (j : ℕ) (s : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun t => stretch j (t, s)) (1 - 5 / 6 * ramp s) t := by
  refine (((hasDerivAt_id t).const_mul (1 - ramp s)).add (((((hasDerivAt_id t).add_const
    7).sub_const (4 * (j : ℝ))).div_const 6).const_mul (ramp s))).congr_deriv ?_
  ring

/-- The times on the way. -/
def stretchTime (j : ℕ) (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : Fin 3 → ℝ :=
  ![(1 - ramp q.2 / 2) * q.1 0, q.1 0 ^ 2 + q.1 1 ^ 2 - 1,
    6 * stretch j (q.1 2, q.2) - 5 + ramp q.2 * (4 * j - 2)]

/-- The times are smooth. -/
theorem contDiff_stretchTime (j : ℕ) : ContDiff ℝ ∞ (stretchTime j) := by
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hσ : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => ramp q.2 :=
    contDiff_ramp.comp contDiff_snd
  refine contDiff_pi.2 fun d => ?_
  fin_cases d
  · exact (contDiff_const.sub (hσ.div_const 2)).mul (hi 0)
  · exact (((hi 0).pow 2).add ((hi 1).pow 2)).sub contDiff_const
  · exact ((contDiff_const.mul ((contDiff_stretch j).comp ((hi 2).prodMk contDiff_snd))).sub
      contDiff_const).add (hσ.mul contDiff_const)

/-- The derivative of the times in a direction of `ℝ³`. -/
theorem fderiv_stretchTime (j : ℕ) (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ (stretchTime j) q (v, 0) = ![(1 - ramp q.2 / 2) * v 0,
      2 * (q.1 0 * v 0 + q.1 1 * v 1), (6 - 5 * ramp q.2) * v 2] := by
  obtain ⟨u, s⟩ := q
  have h := hasFDerivAt_pi'.1 (((contDiff_stretchTime j).differentiable (by simp))
    (u, s)).hasFDerivAt
  have hu : ∀ i, HasFDerivAt (fun u : Fin 3 → ℝ => u i) (ContinuousLinearMap.proj i) u := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have hs := fun i => (h i).comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u s)
  funext i
  fin_cases i
  · exact DFunLike.congr_fun ((hs 0).unique ((hu 0).const_mul (1 - ramp s / 2))) v
  · refine (DFunLike.congr_fun ((hs 1).unique ((((hu 0).pow 2).add ((hu 1).pow 2)).sub_const
      1)) v).trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun ((hs 2).unique (((((hasDerivAt_stretch j s
      (u 2)).comp_hasFDerivAt u (hu 2)).const_mul 6).sub_const 5).add_const
        (ramp s * (4 * j - 2)))) v).trans ?_
    simp
    ring

/-- The intervals on the way. -/
def stretchIntervals (g : ∀ i, Fin (1 + 1) →o Fin (roundLength (len 2) i + 1)) (i : Fin 3) :
    IntSimplex 1 1 :=
  .conv (fun i => ((i : ℕ) : ℝ)) (shellIntervals i) ((roundIntervals (len 2) 1 i).reindex (g i))

section Stretch

variable {j : Fin (len 2)} {g : ∀ i, Fin (1 + 1) →o Fin (roundLength (len 2) i + 1)}
  (hg : IsBeadSelection j g) {q : SpacePoint 1}

include hg

/-- The points over the box on the way. -/
theorem stretch_of_mem_box (hq : flatTime (stretchTime j) q ∈ boxFamily (stretchIntervals g)) :
    q.1 0 ^ 2 + q.1 1 ^ 2 < 5 / 4 + 11 / 4 * ramp q.2.1 ∧ 2 / 3 < stretch j (q.1 2, q.2.1) ∧
      stretch j (q.1 2, q.2.1) < 5 / 3 := by
  obtain ⟨hσ₀, hσ₁⟩ := ramp_mem_Icc q.2.1
  have h₁ := (hq 1).2
  have h₂ := hq 2
  change q.1 0 ^ 2 + q.1 1 ^ 2 - 1 < (1 - ramp q.2.1) * (0 + 1 / 4) +
    ramp q.2.1 * (levelIntervals 1).b (g 1 1) q.2 at h₁
  change (1 - ramp q.2.1) * (0 - 1 / 2) + ramp q.2.1 * (4 * (((g 2 0 : Fin (len 2 + 1)) : ℕ) : ℝ) -
      3) < 6 * stretch j (q.1 2, q.2.1) - 5 + ramp q.2.1 * (4 * (j : ℕ) - 2) ∧
    6 * stretch j (q.1 2, q.2.1) - 5 + ramp q.2.1 * (4 * (j : ℕ) - 2) < (1 - ramp q.2.1) *
      (7 / 2 + 1 / 2) + ramp q.2.1 * (4 * (((g 2 1 : Fin (len 2 + 1)) : ℕ) : ℝ) - 1) at h₂
  rw [hg.snd] at h₁
  rw [hg.last, hg.last] at h₂
  change _ < _ + ramp q.2.1 * 3 at h₁
  change _ + ramp q.2.1 * (4 * (j : ℝ) - 3) < _ ∧
    _ < _ + ramp q.2.1 * (4 * (((j : ℕ) + 1 : ℕ) : ℝ) - 1) at h₂
  push_cast at h₂
  exact ⟨by linarith, by linarith [h₂.1], by linarith [h₂.2]⟩

/-- Of the first two directions the points over the box on the way meet only the outer interval of
the second, where they are away from the axis. -/
theorem stretch_of_mem_interval
    (hq : flatTime (stretchTime j) q ∈ boxFamily (stretchIntervals g)) {i : Fin 3} (hi : i ≠ 2) {n}
    (hn : InInterval (stretchIntervals g i) n q.2 (stretchTime j (q.1, q.2.1) i)) :
    i = 1 ∧ 3 / 4 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 := by
  obtain ⟨hσ₀, hσ₁⟩ := ramp_mem_Icc q.2.1
  have h₁ := (stretch_of_mem_box hg hq).1
  obtain ⟨h₂, h₃⟩ := hn
  change Fin 2 at n
  match i with
  | 0 =>
    have h₄ : |q.1 0| < 2 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.1 1)]) zero_le_two
    obtain ⟨h₅, h₆⟩ := abs_lt.1 h₄
    change (1 - ramp q.2.1) * ((![-15, 15] : Fin 2 → ℝ) n - 1) + ramp q.2.1 *
      (crossIntervals 1).a (g 0 n) q.2 ≤ (1 - ramp q.2.1 / 2) * q.1 0 at h₂
    change (1 - ramp q.2.1 / 2) * q.1 0 ≤ (1 - ramp q.2.1) * ((![-15, 15] : Fin 2 → ℝ) n + 1) +
      ramp q.2.1 * (crossIntervals 1).b (g 0 n) q.2 at h₃
    rw [hg.fst] at h₂ h₃
    exfalso
    fin_cases n
    · change _ ≤ _ * (-15 + 1) + _ * (-1 : ℝ) at h₃
      nlinarith
    · change _ * (15 - 1) + _ * (1 : ℝ) ≤ _ at h₂
      nlinarith
  | 1 =>
    change (1 - ramp q.2.1) * ((![-2, 0] : Fin 2 → ℝ) n - 1 / 4) + ramp q.2.1 *
      (levelIntervals 1).a (g 1 n) q.2 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 - 1 at h₂
    change q.1 0 ^ 2 + q.1 1 ^ 2 - 1 ≤ (1 - ramp q.2.1) * ((![-2, 0] : Fin 2 → ℝ) n + 1 / 4) +
      ramp q.2.1 * (levelIntervals 1).b (g 1 n) q.2 at h₃
    rw [hg.snd] at h₂ h₃
    refine ⟨rfl, ?_⟩
    fin_cases n
    · change _ ≤ _ * (-2 + 1 / 4) + _ * (-2 : ℝ) at h₃
      linarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
    · change _ * (0 - 1 / 4) + _ * (2 : ℝ) ≤ _ at h₂
      linarith
  | 2 => exact absurd rfl hi

/-- At the cuts of the last direction the height of the strand with the bead and that of the
straight strand lie in the same interval of the cell. -/
theorem stretch_level (e : GapBead len) (hj : e.2 = j)
    (hq : flatTime (stretchTime j) q ∈ boxFamily (stretchIntervals g)) {n}
    (hn : InInterval (stretchIntervals g 2) n q.2 (stretchTime j (q.1, q.2.1) 2)) :
    ∃ m : Fin (len 2 + 1), (beaded e).height (stretch j (q.1 2, q.2.1)) ∈
        Set.Icc (4 * ((m : ℕ) : ℝ) - 3) (4 * ((m : ℕ) : ℝ) - 1) ∧
      6 * stretch j (q.1 2, q.2.1) + 4 * (j : ℕ) - 7 ∈
        Set.Icc (4 * ((m : ℕ) : ℝ) - 3) (4 * ((m : ℕ) : ℝ) - 1) := by
  subst hj
  obtain ⟨hσ₀, hσ₁⟩ := ramp_mem_Icc q.2.1
  obtain ⟨-, h₁, h₂⟩ := stretch_of_mem_box hg hq
  obtain ⟨h₃, h₄⟩ := hn
  change Fin 2 at n
  change (1 - ramp q.2.1) * ((![0, 7 / 2] : Fin 2 → ℝ) n - 1 / 2) + ramp q.2.1 *
    (4 * (((g 2 n : Fin (len 2 + 1)) : ℕ) : ℝ) - 3) ≤
      6 * stretch e.2 (q.1 2, q.2.1) - 5 + ramp q.2.1 * (4 * (e.2 : ℕ) - 2) at h₃
  change 6 * stretch e.2 (q.1 2, q.2.1) - 5 + ramp q.2.1 * (4 * (e.2 : ℕ) - 2) ≤
    (1 - ramp q.2.1) * ((![0, 7 / 2] : Fin 2 → ℝ) n + 1 / 2) + ramp q.2.1 *
      (4 * (((g 2 n : Fin (len 2 + 1)) : ℕ) : ℝ) - 1) at h₄
  have h₅ : (beaded e).height (stretch e.2 (q.1 2, q.2.1)) =
    4 * ((e.2 : ℕ) : ℝ) - 2 + 4 * AxisStrand.beadStep (stretch e.2 (q.1 2, q.2.1)) := rfl
  rw [hg.last] at h₃ h₄
  rw [h₅]
  refine ⟨![e.2.castSucc, e.2.succ] n, ?_⟩
  fin_cases n
  · change _ ≤ (1 - ramp q.2.1) * (0 + 1 / 2) + ramp q.2.1 * (4 * (e.2 : ℝ) - 1) at h₄
    change _ ∈ Set.Icc (4 * (e.2 : ℝ) - 3) (4 * (e.2 : ℝ) - 1) ∧
      _ ∈ Set.Icc (4 * (e.2 : ℝ) - 3) (4 * (e.2 : ℝ) - 1)
    rw [AxisStrand.beadStep_of_le (by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · change (1 - ramp q.2.1) * (7 / 2 - 1 / 2) +
      ramp q.2.1 * (4 * (((e.2 : ℕ) + 1 : ℕ) : ℝ) - 3) ≤ _ at h₃
    change _ ∈ Set.Icc (4 * (((e.2 : ℕ) + 1 : ℕ) : ℝ) - 3) (4 * (((e.2 : ℕ) + 1 : ℕ) : ℝ) - 1) ∧
      _ ∈ Set.Icc (4 * (((e.2 : ℕ) + 1 : ℕ) : ℝ) - 3) (4 * (((e.2 : ℕ) + 1 : ℕ) : ℝ) - 1)
    push_cast at h₃ ⊢
    rw [AxisStrand.beadStep_of_ge (by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The times on the way satisfy the conditions on times. -/
theorem isTimeMap_stretch :
    IsTimeMap (stretchIntervals g) (stretchTime j) (Set.univ : Set (SpacePoint 1)) where
  smooth := contDiff_stretchTime j
  isOpen := isOpen_univ
  isClosed _ _ _ := Set.mem_univ _
  bounded := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 4 * len 2 + 20)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hσ₀, hσ₁⟩ := ramp_mem_Icc q.2.1
    obtain ⟨h₁, h₂, h₃⟩ := stretch_of_mem_box hg hq.2
    have h₆ : ((j : ℕ) : ℝ) ≤ len 2 := by exact_mod_cast j.2.le
    have h₇ : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h₉ : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 5 / 4 + 11 / 4 * ramp q.2.1 → |x| ≤ 4 * len 2 + 20 :=
      fun x y h => (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y] : x ^ 2 ≤ 2 ^ 2)
        zero_le_two).trans (by linarith)
    rw [stretch] at h₂ h₃
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i => match i with
      | 0 => h₉ _ _ h₁
      | 1 => h₉ _ _ ((add_comm _ _).trans_lt h₁)
      | 2 => abs_le.2 ⟨by nlinarith, by nlinarith⟩
  cut i n q hq ha hb w := by
    have hd := fun v => fderiv_stretchTime j (q.1, q.2.1) v
    obtain ⟨hσ₀, hσ₁⟩ := ramp_mem_Icc q.2.1
    have h₀ : 6 - 5 * ramp q.2.1 ≠ 0 := by linarith
    by_cases hi : i = 2
    · refine ⟨![0, 0, w 2 / (6 - 5 * ramp q.2.1)], fun j' hj => ?_⟩
      obtain rfl : j' = 2 := by omega
      rw [hd]
      exact mul_div_cancel₀ _ h₀
    · obtain ⟨rfl, h⟩ := stretch_of_mem_interval hg hq.2 hi ⟨ha, hb⟩
      obtain ⟨v, h₁, h₂⟩ := exists_direction (u := q.1) (by linarith) (w 1)
        (w 2 / (6 - 5 * ramp q.2.1))
      refine ⟨v, fun j' hj => ?_⟩
      rw [hd]
      match j' with
      | 0 => exact absurd hj (by decide)
      | 1 => exact h₁
      | 2 =>
        change (6 - 5 * ramp q.2.1) * v 2 = w 2
        rw [h₂]
        exact mul_div_cancel₀ _ h₀

end Stretch

section Path

variable (e : GapBead len) {g : ∀ i, Fin (1 + 1) →o Fin (roundLength (len 2) i + 1)}
  (hg : IsBeadSelection e.2 g)

/-- The functions of the coordinates on the way. -/
def stretchCoord : Fin 3 → ℝ × (Fin 2 → ℝ) → ℝ :=
  ![fun p => 4 * (e.1.1 : ℕ) + (4 + 4 * ramp p.2) * p.1,
    fun p => 4 * (e.1.2 : ℕ) + (4 + 4 * ramp p.2) * p.1,
    fun p => (1 - ramp p.2) * (beaded e).height (stretch e.2 p) +
      ramp p.2 * (6 * stretch e.2 p + 4 * (e.2 : ℕ) - 7)]

/-- The functions are smooth. -/
theorem contDiff_stretchCoord (i : Fin 3) : ContDiff ℝ ∞ (stretchCoord e i) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => ramp q.2 := contDiff_ramp.comp contDiff_snd
  have h : ∀ t : ℝ, ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) => t + (4 + 4 * ramp p.2) * p.1 :=
    fun t => by fun_prop
  have h₂ := contDiff_stretch e.2
  have h₃ := (beaded e).smooth.comp h₂
  fin_cases i
  exacts [h _, h _, ((contDiff_const.sub hσ).mul h₃).add
    (hσ.mul (((contDiff_const.mul h₂).add contDiff_const).sub contDiff_const))]

/-- The slopes of the functions. -/
theorem coordinateSlope_stretchCoord (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    coordinateSlope (stretchCoord e) q = ![4 + 4 * ramp q.2, 4 + 4 * ramp q.2,
      (1 - 5 / 6 * ramp q.2) * ((1 - ramp q.2) *
        deriv (beaded e).height (stretch e.2 (q.1 2, q.2)) + 6 * ramp q.2)] := by
  funext i
  refine fderiv_eq_of_hasDerivAt (contDiff_stretchCoord e i) ?_
  fin_cases i
  · refine (((hasDerivAt_id (q.1 0)).const_mul (4 + 4 * ramp q.2)).const_add _).congr_deriv ?_
    exact mul_one _
  · refine (((hasDerivAt_id (q.1 1)).const_mul (4 + 4 * ramp q.2)).const_add _).congr_deriv ?_
    exact mul_one _
  · have h := hasDerivAt_stretch e.2 q.2 (q.1 2)
    have h' := (((beaded e).smooth.differentiable (by simp)) (stretch e.2 (q.1 2, q.2))).hasDerivAt
    refine (((h'.comp (q.1 2) h).const_mul (1 - ramp q.2)).add ((((h.const_mul 6).add_const
      (4 * ((e.2 : ℕ) : ℝ))).sub_const 7).const_mul (ramp q.2))).congr_deriv ?_
    change _ = (1 - 5 / 6 * ramp q.2) * ((1 - ramp q.2) *
        deriv (beaded e).height (stretch e.2 (q.1 2, q.2)) + 6 * ramp q.2)
    ring

/-- The points on the strand are near the axis. -/
theorem add_sq_lt_of_mem_stretch {q : SpacePoint 1}
    (hq : q ∈ gapTube e.1.1 e.1.2 (stretchCoord e)) : q.1 0 ^ 2 + q.1 1 ^ 2 < 1 / 2 := by
  obtain ⟨h₄, h₅⟩ := ramp_mem_Icc q.2.1
  have h : ∀ t u : ℝ, |t + (4 + 4 * ramp q.2.1) * u - t| < 1 → u ^ 2 < 1 / 16 := fun t u h => by
    rw [add_sub_cancel_left, ← sq_lt_one_iff_abs_lt_one, mul_pow] at h
    nlinarith [sq_nonneg u, mul_nonneg h₄ (sq_nonneg u)]
  linarith [h _ _ hq.1, h _ _ hq.2]

/-- The path on which the last coordinate is stretched. -/
def stretchDisc : FlatTuple (Cell.standard len) 1 (fun _ => 1) 1 3 where
  op := toVertex len 1
  I := stretchIntervals g
  time := stretchTime e.2
  place := Prod.fst
  read := Prod.fst
  coord := stretchCoord e
  tube := gapTube e.1.1 e.1.2 (stretchCoord e)
  part _ := Set.univ
  isOpen_part _ := isOpen_univ
  disjoint := Subsingleton.pairwise
  isTimeMap := by
    rw [Set.iUnion_const]
    exact isTimeMap_stretch hg
  isPositionMap := by
    rw [Set.iUnion_const]
    exact (isTimeMap_stretch hg).isPositionMap
  isStraightPicture := by
    rw [Set.iUnion_const]
    have hσ := fun q : SpacePoint 1 => ramp_mem_Icc q.2.1
    have hs : ∀ q : SpacePoint 1, fderiv ℝ (stretchCoord e 2) (q.1 2, q.2.1) (1, 0) = _ := fun q =>
      congrFun (coordinateSlope_stretchCoord e (q.1, q.2.1)) 2
    have hz : ∀ q : SpacePoint 1, 0 ≤ deriv (beaded e).height (stretch e.2 (q.1 2, q.2.1)) :=
      fun q => (beaded e).nonneg _
    have hconv : ∀ q : SpacePoint 1, ∀ {S : Set ℝ}, Convex ℝ S →
        (beaded e).height (stretch e.2 (q.1 2, q.2.1)) ∈ S →
          6 * stretch e.2 (q.1 2, q.2.1) + 4 * (e.2 : ℕ) - 7 ∈ S →
            stretchCoord e 2 (q.1 2, q.2.1) ∈ S := fun q S hS h h' =>
      hS h h' (sub_nonneg.2 (hσ q).2) (hσ q).1 (sub_add_cancel _ _)
    have h₁ : ((e.2 : ℕ) : ℝ) + 1 ≤ len 2 := by exact_mod_cast e.2.2
    have h₂ : (0 : ℝ) ≤ ((e.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    refine isStraightPicture_gap _ e.1.1.2 e.1.2.2 (contDiff_stretchCoord e) (fun q _ i hi => ?_)
      (fun q hq => hconv q (convex_Ioo _ _) ((beaded e).mem _) ?_)
      (fun q _ => ?_) (fun q hq h => ?_) (fun q hq i hi n hn => ?_) fun q hq n h h' =>
        ⟨?_, fun w hw => ?_, ?_⟩
    · rw [coordinateSlope_stretchCoord]
      have h : 0 < 4 + 4 * ramp q.2.1 := by linarith [(hσ q).1]
      fin_cases i
      exacts [h, h, absurd rfl hi]
    · obtain ⟨-, h₃, h₄⟩ := stretch_of_mem_box hg hq.2
      exact ⟨by linarith, by linarith⟩
    · rw [hs]
      have h := (hσ q).1
      exact mul_nonneg (by linarith [(hσ q).2]) (add_nonneg (mul_nonneg (sub_nonneg.2 (hσ q).2)
        (hz q)) (by linarith))
    · rw [hs] at h
      have h₃ := (hσ q).1
      have h₄ := mul_nonneg (sub_nonneg.2 (hσ q).2) (hz q)
      have h₅ : (1 - ramp q.2.1) * deriv (beaded e).height (stretch e.2 (q.1 2, q.2.1)) +
        6 * ramp q.2.1 = 0 := (mul_eq_zero.1 h).resolve_left (by linarith [(hσ q).2])
      have h₆ : ramp q.2.1 = 0 := by linarith
      have h₇ : stretchCoord e 2 (q.1 2, q.2.1) =
          (beaded e).height (stretch e.2 (q.1 2, q.2.1)) := by
        change (1 - ramp q.2.1) * _ + ramp q.2.1 * _ = _
        rw [h₆]
        ring
      rw [h₆, sub_zero, one_mul, mul_zero, add_zero] at h₅
      rw [h₇]
      exact (beaded e).rest _ h₅
    · obtain ⟨-, h⟩ := stretch_of_mem_interval hg hq.1.2 hi hn
      linarith [add_sq_lt_of_mem_stretch e hq.2]
    · obtain ⟨m, h₃, h₄⟩ := stretch_level hg e rfl hq.1.2 ⟨h, h'⟩
      exact ⟨m, hconv q (convex_Icc _ _) h₃ h₄⟩
    · rw [fderiv_stretchTime] at hw
      exact mul_eq_zero_of_right _ ((mul_eq_zero.1 hw).resolve_left (by linarith [(hσ q).2]))
    · rw [fderiv_stretchTime]
      change (6 - 5 * ramp q.2.1) * 1 ≠ 0
      linarith [(hσ q).2]

/-- The selected intervals of the first two directions are beyond the disc. -/
theorem IsBeadSelection.isOuterSelection {j : Fin (len 2)}
    {g : ∀ i, Fin (1 + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsBeadSelection j g) :
    IsOuterSelection g :=
  ⟨Fin.forall_fin_two.2 ⟨.inl (hg.fst 0), .inr (hg.fst 1)⟩,
    Fin.forall_fin_two.2 ⟨.inl (hg.snd 0), .inr (hg.snd 1)⟩⟩

/-- The second path starts where the first one ends. -/
theorem stretchDisc_spatial_zero {f f' : Fin (0 + 1) →o Fin (1 + 1)} (hf : f 0 = 0)
    (hf' : f' 0 = 1) : ((stretchDisc e hg).spatial f).toTuple =
      ((turnDisc e).spatial f').toTuple := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 0 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_zero
  have hσ' : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f' s.1) = 1 := fun s => by
    rw [ramp_vertex, hf']
    exact Nat.cast_one
  have hS : ∀ t, ∀ s : ExtSimplex 0, stretch e.2 (t, ExtSimplex.pushforward f s.1) = t :=
    fun t s => by
      rw [stretch, hσ]
      ring
  have hc : ∀ i t, ∀ s : ExtSimplex 0, stretchCoord e i (t, ExtSimplex.pushforward f s.1) =
      strandCoord e.1.1 e.1.2 (1 / 4) (fun _ _ => 0) ((beaded e).heightWith 1) i
        (t, ExtSimplex.pushforward f' s.1) := fun i t s => by
    match i with
    | 0 =>
      change 4 * (e.1.1 : ℝ) + (4 + 4 * ramp (ExtSimplex.pushforward f s.1)) * t =
        4 * e.1.1 + (1 / 4)⁻¹ * (t - 0)
      rw [hσ]
      ring
    | 1 =>
      change 4 * (e.1.2 : ℝ) + (4 + 4 * ramp (ExtSimplex.pushforward f s.1)) * t =
        4 * e.1.2 + (1 / 4)⁻¹ * (t - 0)
      rw [hσ]
      ring
    | 2 =>
      change (1 - ramp (ExtSimplex.pushforward f s.1)) * (beaded e).height (stretch e.2 _) +
        ramp (ExtSimplex.pushforward f s.1) * _ = (beaded e).height t
      rw [hσ, hS]
      ring
  refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun u s => ?_) (fun _ _ => rfl)
    hc (fun β => congrArg _ (Set.eq_univ_of_forall fun _ => ?_).symm) fun _ q _ => ?_
  · refine (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_left (fun j => ?_) _ _)
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact (congrArg (fun j : Fin 2 => ((j : ℕ) : ℝ)) hf).trans Nat.cast_zero
  · change stretchTime e.2 (u, ExtSimplex.pushforward f s.1) =
      revolutionTime turnRate turnHeight (u, ExtSimplex.pushforward f' s.1)
    funext i
    match i with
    | 0 =>
      change (1 - ramp (ExtSimplex.pushforward f s.1) / 2) * u 0 = u 0
      rw [hσ]
      ring
    | 1 =>
      change u 0 ^ 2 + u 1 ^ 2 - 1 = ramp (ExtSimplex.pushforward f' s.1) * (u 0 ^ 2 + u 1 ^ 2) +
        (-((1 - ramp (ExtSimplex.pushforward f' s.1)) * u 2) -
          ramp (ExtSimplex.pushforward f' s.1))
      rw [hσ']
      ring
    | 2 =>
      change 6 * stretch e.2 (u 2, ExtSimplex.pushforward f s.1) - 5 +
          ramp (ExtSimplex.pushforward f s.1) * (4 * (e.2 : ℕ) - 2) =
        (1 - ramp (ExtSimplex.pushforward f' s.1)) * (u 0 ^ 2 + u 1 ^ 2) +
          ((1 - ramp (ExtSimplex.pushforward f' s.1)) * (3 * u 2 ^ 2 - 2) +
            ramp (ExtSimplex.pushforward f' s.1) * (6 * u 2 - 5))
      rw [hS, hσ, hσ']
      ring
  · obtain rfl := Subsingleton.elim β 0
    rfl
  · change |stretchCoord e 0 (q.1 0, ExtSimplex.pushforward f q.2.1) - 4 * e.1.1| < 1 ∧
      |stretchCoord e 1 (q.1 1, ExtSimplex.pushforward f q.2.1) - 4 * e.1.2| < 1 ↔
        q ∈ strandTube (1 / 4) fun _ _ => 0
    rw [hc, hc, ← gapTube_strandCoord (a := e.1.1) (b := e.1.2) (χ := (beaded e).heightWith 0)
      (by norm_num)]
    rfl

/-- The second path ends at the disc with half of the first coordinate as its first time. -/
theorem stretchDisc_spatial_of_eq_one {f : Fin (0 + 1) →o Fin (1 + 1)} (hf : f 0 = 1) :
    ((stretchDisc e hg).spatial f).toTuple =
      discStrand e.1.1.2 e.1.2.2 hg.isOuterSelection isInnerPlace_zero := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 1 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_one
  have hS : ∀ t, ∀ s : ExtSimplex 0,
      stretch e.2 (t, ExtSimplex.pushforward f s.1) = (t + 7 - 4 * (e.2 : ℕ)) / 6 := fun t s => by
    rw [stretch, hσ]
    ring
  have hc : ∀ i t, ∀ s : ExtSimplex 0, stretchCoord e i (t, ExtSimplex.pushforward f s.1) =
      strandCoord e.1.1 e.1.2 (1 / 8) (fun _ _ => 0) Prod.fst i (t, s.1) := fun i t s => by
    match i with
    | 0 =>
      change 4 * (e.1.1 : ℝ) + (4 + 4 * ramp (ExtSimplex.pushforward f s.1)) * t =
        4 * e.1.1 + (1 / 8)⁻¹ * (t - 0)
      rw [hσ]
      ring
    | 1 =>
      change 4 * (e.1.2 : ℝ) + (4 + 4 * ramp (ExtSimplex.pushforward f s.1)) * t =
        4 * e.1.2 + (1 / 8)⁻¹ * (t - 0)
      rw [hσ]
      ring
    | 2 =>
      change (1 - ramp (ExtSimplex.pushforward f s.1)) * _ +
        ramp (ExtSimplex.pushforward f s.1) * (6 * stretch e.2 (t, ExtSimplex.pushforward f s.1) +
          4 * (e.2 : ℕ) - 7) = t
      rw [hσ, hS]
      ring
  refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun u s => ?_) (fun _ _ => rfl)
    hc (fun _ => rfl) fun _ q _ => ?_
  · refine (IntSimplex.conv_spatial _ _ _ _).trans ((IntSimplex.conv_eq_right (fun j => ?_) _
      _).trans (congrArg (IntSimplex.reindex (g i)) (roundIntervals_spatial f i)))
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact (congrArg (fun j : Fin 2 => ((j : ℕ) : ℝ)) hf).trans Nat.cast_one
  · change stretchTime e.2 (u, ExtSimplex.pushforward f s.1) = roundTime (u, s.1)
    funext i
    match i with
    | 0 =>
      change (1 - ramp (ExtSimplex.pushforward f s.1) / 2) * u 0 = u 0 / 2
      rw [hσ]
      ring
    | 1 => rfl
    | 2 =>
      change 6 * stretch e.2 (u 2, ExtSimplex.pushforward f s.1) - 5 +
        ramp (ExtSimplex.pushforward f s.1) * (4 * (e.2 : ℕ) - 2) = u 2
      rw [hS, hσ]
      ring
  · change |stretchCoord e 0 (q.1 0, ExtSimplex.pushforward f q.2.1) - 4 * e.1.1| < 1 ∧
      |stretchCoord e 1 (q.1 1, ExtSimplex.pushforward f q.2.1) - 4 * e.1.2| < 1 ↔
        q ∈ strandTube (1 / 8) fun _ _ => 0
    rw [hc, hc, ← gapTube_strandCoord (a := e.1.1) (b := e.1.2) (χ := Prod.fst) (by norm_num)]
    rfl

end Path

/-- **The disc times an interval with a bead** is joined to the disc with half of the first
coordinate as its first time, with a strand in its middle, between two intervals of the last
direction. -/
theorem π₀_beadDisc (e : GapBead len) {g : ∀ i, Fin (1 + 1) →o Fin (roundLength (len 2) i + 1)}
    (hg : IsBeadSelection e.2 g) :
    SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op fun _ => .mk 1)) (beadDisc e) =
      SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op fun _ => .mk 1))
        (discStrand e.1.1.2 e.1.2.2 hg.isOuterSelection isInnerPlace_zero) :=
  (congrArg _ (turnDisc_spatial_of_eq_zero e rfl).symm).trans
    ((FlatTuple.π₀_mk_eq (K := op fun _ => .mk 1) (turnDisc e)).trans
      ((congrArg _ (stretchDisc_spatial_zero e hg rfl rfl).symm).trans
        ((FlatTuple.π₀_mk_eq (K := op fun _ => .mk 1) (stretchDisc e hg)).trans
          (congrArg _ (stretchDisc_spatial_of_eq_one e hg rfl)))))

end Supplements
