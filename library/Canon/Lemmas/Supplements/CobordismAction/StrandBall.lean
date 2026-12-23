import Canon.Lemmas.Supplements.CobordismAction.Revolution

/-!
# Balls, discs and saddles with a strand

The second time of the bordisms of revolution in this file is minus the last coordinate.  The third
one is a cubic function of the last coordinate, with two parameters, plus the square of the distance
from the axis.  Its parts between cuts are a ball, discs and a saddle with a strand on the axis.

## Main definitions

* `Supplements.cubicValue`: the cubic function.
* `Supplements.HasGoodCuts`: the places at which such a bordism may be cut.
* `Supplements.AxisStrand`: the strands on the axis.
* `Supplements.BallCuts`: families of cuts, with the bordisms `Supplements.BallCuts.toFlat`.

## Main results

* `Supplements.BallCuts.isRevolution`: the conditions on times.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l m : ℕ} {k k' len : Fin 3 → ℕ} {Z : Set ℝ}

/-! ### The cubic function -/

/-- The value of the cubic function with the parameters `κ` and `a`. -/
def cubicValue (κ a h : ℝ) : ℝ :=
  κ * (h - κ) ^ 3 + 3 * (h - κ) ^ 2 - 2 + 3 * κ * (1 - a) * h

/-- The slope of the cubic function with the parameters `κ` and `a`. -/
def cubicSlope (κ a h : ℝ) : ℝ :=
  3 * κ * (h - κ) ^ 2 + 6 * (h - κ) + 3 * κ * (1 - a)

/-- The cubic function is bounded below on an interval. -/
theorem neg_le_cubicValue {κ a h : ℝ} (hκ : |κ| ≤ 1) (ha : |a| ≤ 1) (hh : |h| ≤ 4) :
    -151 ≤ cubicValue κ a h := by
  have h₁ : |h - κ| ≤ 5 := (abs_sub _ _).trans (by linarith)
  have h₂ : |κ * (h - κ) ^ 3| ≤ 1 * 5 ^ 3 := by
    rw [abs_mul, abs_pow]
    gcongr
  have h₃ : |1 - a| ≤ 2 := (abs_sub _ _).trans (by
    rw [abs_one]
    linarith)
  have h₄ : |3 * κ * (1 - a) * h| ≤ 3 * 1 * 2 * 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (three_pos (α := ℝ))]
    gcongr
  rw [cubicValue]
  nlinarith [sq_nonneg (h - κ), (abs_le.1 h₂).1, (abs_le.1 h₄).1]

section Smooth

variable {κ a : (Fin (l + 1) → ℝ) → ℝ} (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a)

include hκ ha

/-- The cubic function depends smoothly on its parameters. -/
theorem contDiff_cubicValue :
    ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) => cubicValue (κ p.2) (a p.2) p.1 := by
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) => κ p.2 := hκ.comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) => a p.2 := ha.comp contDiff_snd
  exact ((((h₁.mul ((contDiff_fst.sub h₁).pow 3)).add (contDiff_const.mul
    ((contDiff_fst.sub h₁).pow 2))).sub contDiff_const).add
      (((contDiff_const.mul h₁).mul (contDiff_const.sub h₂)).mul contDiff_fst))

/-- The derivative of the cubic function. -/
theorem fderiv_cubicValue (p : ℝ × (Fin (l + 1) → ℝ)) :
    fderiv ℝ (fun p : ℝ × (Fin (l + 1) → ℝ) => cubicValue (κ p.2) (a p.2) p.1) p (1, 0) =
      cubicSlope (κ p.2) (a p.2) p.1 := by
  have h₁ := (contDiff_cubicValue hκ ha).differentiable (by simp) p
  have h₂ : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × (Fin (l + 1) → ℝ))) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have h₄ := h₁.hasFDerivAt.comp_hasDerivAt p.1 h₂
  have h₃ : HasDerivAt (fun t : ℝ => cubicValue (κ p.2) (a p.2) t) _ p.1 :=
    (((((((hasDerivAt_id p.1).sub_const (κ p.2)).pow 3).const_mul (κ p.2)).add
      ((((hasDerivAt_id p.1).sub_const (κ p.2)).pow 2).const_mul 3)).sub_const 2).add
        ((hasDerivAt_id p.1).const_mul (3 * κ p.2 * (1 - a p.2))))
  refine (h₄.unique h₃).trans ?_
  simp [cubicSlope]
  ring

end Smooth

/-! ### Good cuts -/

/-- The closed intervals of half width `w` around given places, which may depend on parameters. -/
def centredIntervals {n : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin (n + 1) → (Fin (l + 1) → ℝ) → ℝ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hm : ∀ s, Monotone fun j => c j s) : IntSimplex n l where
  a j s := c j s.1 - w
  b j s := c j s.1 + w
  smooth_a j := ⟨fun s => c j s - w, (hc j).sub contDiff_const, fun _ => rfl⟩
  smooth_b j := ⟨fun s => c j s + w, (hc j).add contDiff_const, fun _ => rfl⟩
  lt _ _ := by linarith
  a_mono _ _ h s := sub_le_sub_right (hm s.1 h) w
  b_mono _ _ h s := by linarith [hm s.1 h]

/-- The half widths of the intervals in the three directions. -/
def ballWidth : Fin 3 → ℝ := ![1, 1 / 4, 1 / 2]

/-- The half widths are positive. -/
theorem ballWidth_pos (i : Fin 3) : 0 < ballWidth i := by
  fin_cases i <;> norm_num [ballWidth]

/-- A bordism of revolution with the cubic function for the parameters `κ` and `a` may be cut at the
places `c`, when the strand is at rest outside `Z`: the first direction is cut far outside, at a cut
in the second direction the bordism is empty or keeps away from the axis, and at a cut in the last
direction the cubic function is not stationary near the axis, where the strand is at rest. -/
structure HasGoodCuts (c : ∀ i : Fin 3, Fin (k i + 1) → ℝ) (κ a : ℝ) (Z : Set ℝ) : Prop where
  /-- The first parameter is bounded. -/
  abs_fst_le : |κ| ≤ 1
  /-- The second parameter is bounded. -/
  abs_snd_le : |a| ≤ 1
  /-- The cuts in the first direction are far outside. -/
  outer : ∀ j, 15 ≤ |c 0 j|
  /-- The second direction is bounded. -/
  bound_one : ∀ j, |c 1 j| ≤ 3
  /-- The last direction is bounded. -/
  bound_two : ∀ j, c 2 j ≤ 7 / 2
  /-- At a cut in the second direction the bordism is empty or keeps away from the axis. -/
  wall : ∀ j h, |-h - c 1 j| ≤ 1 / 4 → c 2 (Fin.last _) + 1 / 2 ≤ cubicValue κ a h ∨
    cubicValue κ a h + 1 / 8 ≤ c 2 0 - 1 / 2
  /-- At a cut in the last direction the cubic function is not stationary near the axis. -/
  level : ∀ j h t, 0 ≤ t → t < 1 / 8 → c 1 0 - 1 / 4 < -h → -h < c 1 (Fin.last _) + 1 / 4 →
    |t + cubicValue κ a h - c 2 j| ≤ 1 / 2 → cubicSlope κ a h ≠ 0 ∧ h ∉ Z

/-- Selected good cuts are good. -/
theorem HasGoodCuts.reindex {c : ∀ i : Fin 3, Fin (k i + 1) → ℝ} {κ a : ℝ}
    (h : HasGoodCuts c κ a Z) (hc : ∀ i, Monotone (c i))
    (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    HasGoodCuts (fun i j => c i (e i j)) κ a Z where
  abs_fst_le := h.abs_fst_le
  abs_snd_le := h.abs_snd_le
  outer j := h.outer (e 0 j)
  bound_one j := h.bound_one (e 1 j)
  bound_two j := h.bound_two (e 2 j)
  wall j x hx := by
    have h₁ := hc 2 (Fin.le_last (e 2 (Fin.last _)))
    have h₂ := hc 2 (Fin.zero_le (e 2 0))
    exact (h.wall (e 1 j) x hx).imp (fun h => by linarith) fun h => by linarith
  level j x t h₀ h₁ h₂ h₃ := by
    have h₄ := hc 1 (Fin.le_last (e 1 (Fin.last _)))
    have h₅ := hc 1 (Fin.zero_le (e 1 0))
    exact h.level (e 2 j) x t h₀ h₁ (by linarith) (by linarith)

/-- A time lies in an interval when it is close to its middle. -/
theorem inInterval_centredIntervals {n : ℕ} {w : ℝ} {hw : 0 < w}
    {c : Fin (n + 1) → (Fin (l + 1) → ℝ) → ℝ} {hc : ∀ j, ContDiff ℝ ∞ (c j)}
    {hm : ∀ s, Monotone fun j => c j s} {j : Fin (n + 1)} {s : ExtSimplex l} {t : ℝ} :
    InInterval (centredIntervals hw hc hm) j s t ↔ |t - c j s.1| ≤ w := by
  have h₁ : (centredIntervals hw hc hm).a j s = c j s.1 - w := rfl
  have h₂ : (centredIntervals hw hc hm).b j s = c j s.1 + w := rfl
  rw [abs_le, InInterval, h₁, h₂]
  exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- A family of cuts, with the parameters of the cubic function. -/
structure BallCuts (k : Fin 3 → ℕ) (l : ℕ) where
  /-- The places of the cuts. -/
  cut : ∀ i : Fin 3, Fin (k i + 1) → (Fin (l + 1) → ℝ) → ℝ
  /-- The first parameter of the cubic function. -/
  fst : (Fin (l + 1) → ℝ) → ℝ
  /-- The second parameter of the cubic function. -/
  snd : (Fin (l + 1) → ℝ) → ℝ
  /-- The places are ordered. -/
  monotone : ∀ s i, Monotone fun j => cut i j s
  /-- The places move smoothly. -/
  smooth_cut : ∀ i j, ContDiff ℝ ∞ (cut i j)
  /-- The first parameter moves smoothly. -/
  smooth_fst : ContDiff ℝ ∞ fst
  /-- The second parameter moves smoothly. -/
  smooth_snd : ContDiff ℝ ∞ snd

namespace BallCuts

variable (X : BallCuts k l)

/-- The cuts are good for strands at rest outside `Z`. -/
def IsGood (Z : Set ℝ) : Prop :=
  ∀ s, HasGoodCuts (fun i j => X.cut i j s) (X.fst s) (X.snd s) Z

/-- The intervals around the cuts. -/
def intervals (i : Fin 3) : IntSimplex (k i) l :=
  centredIntervals (ballWidth_pos i) (X.smooth_cut i) fun s => X.monotone s i

/-- The multiples of the square of the distance from the axis in the last two times. -/
def rate (l : ℕ) : Fin 2 → (Fin (l + 1) → ℝ) → ℝ := ![fun _ => 0, fun _ => 1]

/-- The multiples of the square of the distance are constant. -/
theorem contDiff_rate (i : Fin 2) : ContDiff ℝ ∞ (rate l i) := by
  fin_cases i <;> exact contDiff_const

/-- The functions of the last coordinate in the last two times. -/
def height : Fin 2 → ℝ × (Fin (l + 1) → ℝ) → ℝ :=
  ![fun p => -p.1, fun p => cubicValue (X.fst p.2) (X.snd p.2) p.1]

/-- The functions of the last coordinate are smooth. -/
theorem contDiff_height (i : Fin 2) : ContDiff ℝ ∞ (X.height i) := by
  fin_cases i
  exacts [contDiff_fst.neg, contDiff_cubicValue X.smooth_fst X.smooth_snd]

/-- A point of the half plane has its times between the outer cuts. -/
theorem of_mem_halfPlane {p : ℝ × ℝ × ExtSimplex l}
    (hp : p ∈ halfPlane X.intervals (rate l) X.height) :
    0 ≤ p.1 ∧ (X.cut 1 0 p.2.2.1 - 1 / 4 < -p.2.1 ∧
        -p.2.1 < X.cut 1 (Fin.last _) p.2.2.1 + 1 / 4) ∧
      X.cut 2 0 p.2.2.1 - 1 / 2 < p.1 + cubicValue (X.fst p.2.2.1) (X.snd p.2.2.1) p.2.1 ∧
      p.1 + cubicValue (X.fst p.2.2.1) (X.snd p.2.2.1) p.2.1 <
        X.cut 2 (Fin.last _) p.2.2.1 + 1 / 2 := by
  have h₁ : X.cut 1 0 p.2.2.1 - 1 / 4 < 0 * p.1 + -p.2.1 ∧
    0 * p.1 + -p.2.1 < X.cut 1 (Fin.last _) p.2.2.1 + 1 / 4 := hp.2 0
  have h₂ : X.cut 2 0 p.2.2.1 - 1 / 2 <
      1 * p.1 + cubicValue (X.fst p.2.2.1) (X.snd p.2.2.1) p.2.1 ∧
    1 * p.1 + cubicValue (X.fst p.2.2.1) (X.snd p.2.2.1) p.2.1 <
      X.cut 2 (Fin.last _) p.2.2.1 + 1 / 2 := hp.2 1
  rw [zero_mul, zero_add] at h₁
  rw [one_mul] at h₂
  exact ⟨hp.1, h₁, h₂⟩

/-- Good cuts satisfy the conditions on bordisms of revolution. -/
theorem isRevolution {X : BallCuts k l} (hX : X.IsGood Z) {χ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    (hχ : ∀ p : ℝ × (Fin (l + 1) → ℝ), p.1 ∉ Z → fderiv ℝ χ p (1, 0) = 0) :
    IsRevolution X.intervals (rate l) X.height (1 / 4) χ := by
  have hle : ∀ p ∈ halfPlane X.intervals (rate l) X.height, |p.2.1| ≤ 4 ∧ p.1 ≤ 13 ^ 2 :=
    fun p hp => by
      obtain ⟨-, h₁, h₂⟩ := X.of_mem_halfPlane hp
      have h := hX p.2.2.1
      have h₃ := (abs_le.1 (h.bound_one 0)).1
      have h₄ := (abs_le.1 (h.bound_one (Fin.last _))).2
      have h₅ : |p.2.1| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
      have h₆ := neg_le_cubicValue h.abs_fst_le h.abs_snd_le h₅
      exact ⟨h₅, by linarith [h.bound_two (Fin.last _)]⟩
  refine ⟨⟨13 ^ 2, fun p hp => ?_⟩, fun p hp x hx j hj => ?_, fun p hp j hj => ?_,
    fun p hp j hj => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hle p hp
    exact ⟨h₂, h₁.trans (by norm_num)⟩
  · have h₁ : |x| ≤ 13 := abs_le_of_sq_le_sq (hx.trans (hle p hp).2) (by norm_num)
    have h₂ : |x - X.cut 0 j p.2.2.1| ≤ 1 := inInterval_centredIntervals.1 hj
    have h₃ := (hX p.2.2.1).outer j
    linarith [abs_sub_abs_le_abs_sub (X.cut 0 j p.2.2.1) x, abs_sub_comm x (X.cut 0 j p.2.2.1)]
  · obtain ⟨h₀, h₁, h₂⟩ := X.of_mem_halfPlane hp
    have h₃ : |0 * p.1 + -p.2.1 - X.cut 1 j p.2.2.1| ≤ 1 / 4 := inInterval_centredIntervals.1 hj
    rw [zero_mul, zero_add] at h₃
    refine ⟨?_, ?_⟩
    · rcases (hX p.2.2.1).wall j p.2.1 h₃ with h₄ | h₄ <;> linarith
    · have h₅ : axisSlope X.height 0 p = -1 := by
        have h₆ : HasFDerivAt (fun p : ℝ × (Fin (l + 1) → ℝ) => -p.1) _ (p.2.1, p.2.2.1) :=
          (hasFDerivAt_fst (𝕜 := ℝ)).neg
        exact (DFunLike.congr_fun h₆.fderiv (1, 0)).trans (by simp)
      rw [h₅]
      simp [rate]
  · obtain ⟨h₀, h₁, h₂⟩ := X.of_mem_halfPlane hp
    have h₃ : |1 * p.1 + cubicValue (X.fst p.2.2.1) (X.snd p.2.2.1) p.2.1 - X.cut 2 j p.2.2.1| ≤
      1 / 2 := inInterval_centredIntervals.1 hj
    rw [one_mul] at h₃
    rcases lt_or_ge p.1 (1 / 8) with h₄ | h₄
    · obtain ⟨h₅, h₆⟩ := (hX p.2.2.1).level j p.2.1 p.1 h₀ h₄ h₁.1 h₁.2 h₃
      exact .inr ⟨(fderiv_cubicValue X.smooth_fst X.smooth_snd (p.2.1, p.2.2.1)).trans_ne h₅,
        hχ _ h₆⟩
    · exact .inl ⟨by linarith, one_ne_zero⟩

/-- Selected cuts. -/
def reindex (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) : BallCuts k' l where
  cut i j := X.cut i (e i j)
  fst := X.fst
  snd := X.snd
  monotone s i := (X.monotone s i).comp (e i).monotone
  smooth_cut i j := X.smooth_cut i (e i j)
  smooth_fst := X.smooth_fst
  smooth_snd := X.smooth_snd

/-- Selected good cuts are good. -/
theorem IsGood.reindex {X : BallCuts k l} (h : X.IsGood Z)
    (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) : (X.reindex e).IsGood Z :=
  fun s => (h s).reindex (X.monotone s) e

end BallCuts

/-! ### Strands on the axis -/

/-- A strand through a gap of a standard cell, with a height that is at rest outside `Z`. -/
structure AxisStrand (len : Fin 3 → ℕ) (Z : Set ℝ) where
  /-- The gap in the first direction. -/
  fst : ℕ
  /-- The gap in the second direction. -/
  snd : ℕ
  /-- The gap in the first direction is one of the cell. -/
  fst_lt : fst < len 0
  /-- The gap in the second direction is one of the cell. -/
  snd_lt : snd < len 1
  /-- The height. -/
  height : ℝ → ℝ
  /-- The height is smooth. -/
  smooth : ContDiff ℝ ∞ height
  /-- The height does not decrease. -/
  nonneg : ∀ t, 0 ≤ deriv height t
  /-- The height is inside the cell. -/
  mem : ∀ t, -3 < height t ∧ height t < 4 * (len 2 : ℝ) - 1
  /-- The height rests only over the intervals of the cell. -/
  rest : ∀ t, deriv height t = 0 → InStandard (len 2) (height t)
  /-- The height is at rest outside `Z`. -/
  deriv_eq_zero : ∀ t ∉ Z, deriv height t = 0

namespace AxisStrand

variable (S : AxisStrand len Z)

/-- The height with parameters. -/
def heightWith (l : ℕ) (p : ℝ × (Fin (l + 1) → ℝ)) : ℝ := S.height p.1

/-- The slope of the height. -/
theorem fderiv_heightWith (p : ℝ × (Fin (l + 1) → ℝ)) :
    fderiv ℝ (S.heightWith l) p (1, 0) = deriv S.height p.1 := by
  have h : HasFDerivAt (S.heightWith l) _ p :=
    ((S.smooth.differentiable (by simp)) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  rw [h.fderiv]
  simp

/-- The height is one of a strand of the standard cell. -/
theorem isStrandHeight (l : ℕ) : IsStrandHeight (len 2) (S.heightWith l) where
  smooth := S.smooth.comp contDiff_fst
  nonneg p := by
    rw [S.fderiv_heightWith]
    exact S.nonneg _
  mem p := S.mem _
  rest p h := S.rest _ ((S.fderiv_heightWith p).symm.trans h)

end AxisStrand

namespace BallCuts

variable (X : BallCuts k l) (S : AxisStrand len Z)

/-- The bordism between the outer cuts with the label `c`, with the strand on its axis, as a flat
bordism. -/
def toFlat (c : Fin (m + 1)) (h : c ≠ 0 → X.IsGood Z) : FlatTuple (Cell.standard len) m k l 3 :=
  revolutionTuple contDiff_rate X.contDiff_height (by norm_num) S.fst_lt S.snd_lt
    (S.isStrandHeight l) c fun hc => isRevolution (h hc) fun p hp =>
      (S.fderiv_heightWith p).trans (S.deriv_eq_zero _ hp)

end BallCuts

end Supplements
