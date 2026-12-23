/-
The loop of the oriented smoothing of the curl, run in the direction of the curl.
-/
import Canon.Lemmas.Skein.Curl.Crossing
import Canon.Lemmas.Skein.Kink.Infty
import Canon.Skein.Kauffman
import Canon.Lemmas.Analysis.SmoothTransitionSlope

/-!
# The loop of the oriented smoothing of the curl, run in the direction of the curl

The oriented smoothing of the curl at its crossing is the bump together with a loop around the
unit square below the crossing.  This loop follows the cells `2`, `3`, `4` of the walk of the
curl and a fourth right-turn cell at the crossing, clockwise seen from above.  The loops
`Skein.Curl.squareLoop α β γ` mix, in the plane of the grid and about the centre of the square,

* the band along this periodic walk (weight `α`),
* its core, thickened radially (weight `β`),
* a round band of radius `3 / 16` in grid units, run clockwise (weight `γ`).

In one cell of the walk these are the images of one model in the positive quadrant, so that the
loops of different cells lie in different quadrants.

## Main statements

* `Skein.Curl.loopCell`, `Skein.Curl.isWalk_loopCell`: the periodic walk.
* `Skein.Curl.squareLoopPlane_eq`: the loops in one cell.
* `Skein.Curl.squareLoop_first`, `Skein.Curl.squareLoop_last`: the band along the walk, and the
  standard circle of the oriented chart `Skein.Curl.circleChart` of the small cube.
-/

open Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace Skein.Curl

/-! ### The periodic walk -/

/-- The four right-turn cells around the unit square below the crossing of the curl, repeated
with period `4`: the cell `j` heads in the direction of `2 - j` quarter turns. -/
def loopCell (j : ℤ) : Cell :=
  ⟨if (2 - j) % 4 = 0 ∨ (2 - j) % 4 = 3 then 0 else -1,
    if (2 - j) % 4 = 0 ∨ (2 - j) % 4 = 1 then 0 else -1, 2 - j, Turn.right⟩

/-- The grid points of the cells are the corners of the unit square about `(-1/2, -1/2)`. -/
theorem loopCell_corner (j : ℤ) :
    ((loopCell j).gx : ℝ) + 1 / 2 = (quarter (2 - j) (1 / 2, 1 / 2)).1 ∧
      ((loopCell j).gy : ℝ) + 1 / 2 = (quarter (2 - j) (1 / 2, 1 / 2)).2 := by
  have h0 := Int.emod_nonneg (2 - j) (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos (2 - j) (by norm_num : (0 : ℤ) < 4)
  simp only [loopCell, quarter, dirX, dirY]
  rcases (by omega : (2 - j) % 4 = 0 ∨ (2 - j) % 4 = 1 ∨ (2 - j) % 4 = 2 ∨ (2 - j) % 4 = 3)
    with h | h | h | h <;> simp [h] <;> norm_num

/-- The cells form a walk. -/
theorem isWalk_loopCell : IsWalk loopCell := by
  intro j
  obtain ⟨hx, hy⟩ := loopCell_corner j
  obtain ⟨hx', hy'⟩ := loopCell_corner (j + 1)
  refine ⟨show 2 - (j + 1) = 2 - j + -1 by ring, ?_, ?_⟩
  · show ((loopCell (j + 1)).gx : ℝ) = (loopCell j).gx + dirX (2 - (j + 1))
    have e : (2 - j : ℤ) = 1 + (2 - (j + 1)) := by ring
    rw [e, quarter_add] at hx
    simp only [quarter, dir_one.1, dir_one.2] at hx hx' ⊢
    linarith
  · show ((loopCell (j + 1)).gy : ℝ) = (loopCell j).gy + dirY (2 - (j + 1))
    have e : (2 - j : ℤ) = 1 + (2 - (j + 1)) := by ring
    rw [e, quarter_add] at hy
    simp only [quarter, dir_one.1, dir_one.2] at hy hy' ⊢
    linarith

/-- A point of the plane placed in a cell of the walk, seen from the centre of the square. -/
theorem loopCell_place (j : ℤ) (p : ℝ × ℝ) :
    ((loopCell j).place p).1 + 1 / 2 = (quarter (2 - j) (p + (1 / 2, 1 / 2))).1 ∧
      ((loopCell j).place p).2 + 1 / 2 = (quarter (2 - j) (p + (1 / 2, 1 / 2))).2 := by
  obtain ⟨hx, hy⟩ := loopCell_corner j
  have hn : (loopCell j).n = 2 - j := rfl
  simp only [Cell.place, quarter, hn, Prod.fst_add, Prod.snd_add] at hx hy ⊢
  constructor <;> linarith

/-! ### The loops -/

/-- The direction of the round loop at the parameter `Λ` along the walk, clockwise. -/
def loopDir (Λ : ℝ) : ℝ × ℝ :=
  (Real.cos (Real.pi / 4 + (2 - Λ) * (Real.pi / 2)),
    Real.sin (Real.pi / 4 + (2 - Λ) * (Real.pi / 2)))

/-- The loop with the weights `α`, `β`, `γ` in the plane of the grid, seen from the centre of the
square, at the parameters `(Λ, s)` along and across it. -/
def squareLoopPlane (α β γ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  α • (chain loopCell q + (1 / 2, 1 / 2)) +
    (β * (1 + q.2 / 3)) • (chain loopCell (q.1, 0) + (1 / 2, 1 / 2)) +
      (γ * (3 / 16) * (1 + q.2 / 3)) • loopDir q.1

/-- The loop with the weights `α`, `β`, `γ` in the standard ball, with period `1`. -/
def squareLoop (α β γ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((squareLoopPlane α β γ (4 * q.1 + 5 / 2, q.2)).1 - 1 / 2) / 2,
    ((squareLoopPlane α β γ (4 * q.1 + 5 / 2, q.2)).2 - 1 / 2) / 2, 0]

/-- The model of the loops in one cell, in the positive quadrant. -/
def squareModel (α β γ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  α • (cellMap (1 / 16) Turn.right q + (1 / 2, 1 / 2)) +
    (β * (1 + q.2 / 3)) • (cellMap (1 / 16) Turn.right (q.1, 0) + (1 / 2, 1 / 2)) +
      (γ * (3 / 16) * (1 + q.2 / 3)) •
        (Real.cos (Real.pi / 4 - q.1 * (Real.pi / 2)), Real.sin (Real.pi / 4 - q.1 * (Real.pi / 2)))

/-- A quarter turn is linear. -/
theorem quarter_add_smul (n : ℤ) (a b c : ℝ) (p q r : ℝ × ℝ) :
    quarter n (a • p + b • q + c • r) = a • quarter n p + b • quarter n q + c • quarter n r := by
  simp only [quarter, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.smul_mk, Prod.mk_add_mk]
  exact Prod.ext (by ring) (by ring)

/-- Near a cell the loops are the turned model. -/
theorem squareLoopPlane_eq (α β γ : ℝ) (j : ℤ) {Λ s : ℝ} (hΛ : |Λ - j| < 3 / 4)
    (hs : |s| ≤ 3 / 2) :
    squareLoopPlane α β γ (Λ, s) = quarter (2 - j) (squareModel α β γ (Λ - j, s)) := by
  have key : ∀ σ : ℝ, |σ| ≤ 3 / 2 → chain loopCell (Λ, σ) + (1 / 2, 1 / 2) =
      quarter (2 - j) (cellMap (1 / 16) Turn.right (Λ - j, σ) + (1 / 2, 1 / 2)) := fun σ hσ => by
    rw [chain_eq_cellBand isWalk_loopCell j (q := (Λ, σ)) hΛ, cellBand_apply _ j hσ]
    exact Prod.ext (loopCell_place j _).1 (loopCell_place j _).2
  have hdir : loopDir Λ = quarter (2 - j)
      (Real.cos (Real.pi / 4 - (Λ - j) * (Real.pi / 2)),
        Real.sin (Real.pi / 4 - (Λ - j) * (Real.pi / 2))) := by
    simp only [loopDir, quarter, dirX_eq_cos, dirY_eq_sin]
    rw [← Real.cos_add, ← Real.sin_add]
    push_cast
    ring_nf
  rw [squareModel, quarter_add_smul, ← key s hs, ← key 0 (by norm_num), ← hdir]
  rfl

/-- The walk repeats itself after four cells. -/
theorem squareLoopPlane_add_four (α β γ : ℝ) (Λ s : ℝ) :
    squareLoopPlane α β γ (Λ + 4, s) = squareLoopPlane α β γ (Λ, s) := by
  have hc : ∀ σ : ℝ, chain loopCell (Λ + 4, σ) = chain loopCell (Λ, σ) := fun σ => by
    have e : round (Λ + 4) = round Λ + 4 := by
      rw [show (4 : ℝ) = ((4 : ℤ) : ℝ) by norm_num, round_add_intCast]
    unfold chain cellBand
    simp only [e]
    have hn : ∀ j : ℤ, (2 - (j + 4)) % 4 = (2 - j) % 4 := fun j => by omega
    have hq : quarter (2 - (round Λ + 4)) = quarter (2 - round Λ) := quarter_congr (hn _)
    simp only [Cell.place, loopCell, hn, hq]
    push_cast
    ring_nf
  have hd : loopDir (Λ + 4) = loopDir Λ := by
    simp only [loopDir]
    rw [show Real.pi / 4 + (2 - (Λ + 4)) * (Real.pi / 2) =
      Real.pi / 4 + (2 - Λ) * (Real.pi / 2) - 2 * Real.pi by ring, Real.cos_sub_two_pi,
      Real.sin_sub_two_pi]
  simp only [squareLoopPlane, hc, hd]

/-- The loops have period `1`. -/
theorem squareLoop_add_one (α β γ : ℝ) (τ s : ℝ) :
    squareLoop α β γ (τ + 1, s) = squareLoop α β γ (τ, s) := by
  simp only [squareLoop]
  rw [show 4 * (τ + 1) + 5 / 2 = 4 * τ + 5 / 2 + 4 by ring, squareLoopPlane_add_four]

/-- The loops depend smoothly on smooth weights and the parameters. -/
theorem contDiff_squareLoop {α β γ : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => squareLoop (α p.1) (β p.1) (γ p.1) p.2 := by
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 4 * p.2.1 + 5 / 2 :=
    (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add contDiff_const
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hc := contDiff_chain isWalk_loopCell
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => chain loopCell (4 * p.2.1 + 5 / 2, p.2.2) :=
    hc.comp (hq.prodMk hs)
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => chain loopCell (4 * p.2.1 + 5 / 2, 0) :=
    hc.comp (hq.prodMk contDiff_const)
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => loopDir (4 * p.2.1 + 5 / 2) := by
    unfold loopDir
    fun_prop
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => α p.1 := hα.comp contDiff_fst
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => β p.1 * (1 + p.2.2 / 3) :=
    (hβ.comp contDiff_fst).mul (contDiff_const.add (hs.div_const 3))
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => γ p.1 * (3 / 16) * (1 + p.2.2 / 3) :=
    ((hγ.comp contDiff_fst).mul contDiff_const).mul (contDiff_const.add (hs.div_const 3))
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      squareLoopPlane (α p.1) (β p.1) (γ p.1) (4 * p.2.1 + 5 / 2, p.2.2) :=
    ((ha.smul (hA.add contDiff_const)).add (hb.smul (hB.add contDiff_const))).add (hg.smul hd)
  exact contDiff_vec3 ((hP.fst.sub contDiff_const).div_const 2)
    ((hP.snd.sub contDiff_const).div_const 2) contDiff_const

/-! ### The model in the quadrant -/

/-- The slope of the rounded corner is at most `1` in absolute value. -/
theorem abs_deriv_corner_le {l : ℝ} (hl : 0 < l) (U : ℝ) : |deriv (corner l) U| ≤ 1 := by
  have h1 : HasDerivAt (fun V : ℝ => V / l) (1 / l) U := (hasDerivAt_id U).div_const l
  have h2 : HasDerivAt (corner l)
      (l * (U / l * (1 - deriv Real.smoothTransition (2 - U / l * (U / l))) / smoothAbs (U / l) *
        (1 / l))) U :=
    (HasDerivAt.comp (h₂ := smoothAbs) (h := fun V : ℝ => V / l) U
      (Kink.hasDerivAt_smoothAbs (U / l)) h1).const_mul l
  rw [h2.deriv]
  generalize U / l = u
  have h0 := Real.deriv_smoothTransition_nonneg (2 - u * u)
  have h3 := Real.deriv_smoothTransition_le_two (2 - u * u)
  have hp := smoothAbs_pos u
  rw [show l * (u * (1 - deriv Real.smoothTransition (2 - u * u)) / smoothAbs u * (1 / l)) =
    u * (1 - deriv Real.smoothTransition (2 - u * u)) / smoothAbs u by field_simp,
    abs_div, abs_of_pos hp, div_le_one hp, abs_mul]
  calc |u| * |1 - deriv Real.smoothTransition (2 - u * u)| ≤ |u| * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    _ ≤ smoothAbs u := (mul_one |u|).le.trans (abs_le_smoothAbs u)

/-- The core of the right-turn cell. -/
theorem cellMap_right_zero (τ : ℝ) : cellMap (1 / 16) Turn.right (τ, 0) =
    ((τ - corner (1 / 16) τ) / 2, -((τ + corner (1 / 16) τ) / 2)) := by
  simp [cellMap_right, mirror_apply, leftCell_eq, diag]

/-- Between its doors the sum of the coordinates of the right-turn cell is negative. -/
theorem cellMap_right_sum_neg (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    (cellMap (1 / 16) Turn.right (τ, s)).1 + (cellMap (1 / 16) Turn.right (τ, s)).2 < 0 := by
  have h : |((cellMap (1 / 16) Turn.right (τ, s)).1 + (cellMap (1 / 16) Turn.right (τ, s)).2) +
      corner (1 / 16) ((cellMap (1 / 16) Turn.right (τ, s)).2 -
        (cellMap (1 / 16) Turn.right (τ, s)).1)| ≤ 1 / 16 / 2 :=
    (mem_cellSet_iff (by norm_num) Turn.right _).2 ⟨τ, s, hs, rfl⟩
  have h1 := (abs_le.1 h).2
  have h2 := le_corner (l := 1 / 16) (by norm_num) ((cellMap (1 / 16) Turn.right (τ, s)).2 -
        (cellMap (1 / 16) Turn.right (τ, s)).1)
  linarith

/-- The weights of a loop: nonnegative, of sum `1`, and the first and the last not both nonzero. -/
structure IsLoopWeight (α β γ : ℝ) : Prop where
  fst_nonneg : 0 ≤ α
  snd_nonneg : 0 ≤ β
  thd_nonneg : 0 ≤ γ
  sum : α + β + γ = 1
  apart : α = 0 ∨ γ = 0

/-- The parameters at which a loop is an embedded band: its core, or the two ends of the
family. -/
def IsLoopWidth (α β γ s : ℝ) : Prop :=
  |s| ≤ 1 ∧ (s = 0 ∨ (α = 1 ∧ β = 0 ∧ γ = 0) ∨ (α = 0 ∧ β = 0 ∧ γ = 1))

variable {α β γ : ℝ}

/-- Strictly between the doors the model lies in the open quadrant; at the entry door it lies on
the positive second axis. -/
theorem squareModel_quadrant (hw : IsLoopWeight α β γ) {τ s : ℝ}
    (hτ : τ ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) (hs : |s| ≤ 1) :
    0 ≤ (squareModel α β γ (τ, s)).1 ∧ 0 < (squareModel α β γ (τ, s)).2 := by
  obtain ⟨hα, hβ, hγ, hsum, -⟩ := hw
  have hs' := abs_le.1 hs
  have hr : 0 < 1 + s / 3 := by linarith
  have hcell : ∀ σ : ℝ, |σ| ≤ 1 → 0 ≤ (cellMap (1 / 16) Turn.right (τ, σ)).1 + 1 / 2 ∧
      0 < (cellMap (1 / 16) Turn.right (τ, σ)).2 + 1 / 2 := by
    intro σ hσ
    rcases hτ.1.eq_or_lt with h | h
    · rw [cellMap_entry (by norm_num) _ (q := (τ, σ)) (by rw [← h]; norm_num)
        (hσ.trans (by norm_num))]
      refine ⟨by linarith, ?_⟩
      have := (abs_le.1 hσ).1
      linarith
    · obtain ⟨h1, h2⟩ := cellMap_mem_square (l := 1 / 16) (by norm_num) le_rfl Turn.right
        (τ := τ) (abs_lt.2 ⟨h, hτ.2⟩) hσ
      exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h2).1]⟩
  have hp := Real.pi_pos
  have hc : 0 ≤ Real.cos (Real.pi / 4 - τ * (Real.pi / 2)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
  have hsn : 0 < Real.sin (Real.pi / 4 - τ * (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hτ.2]) (by nlinarith [hτ.1])
  obtain ⟨a1, a2⟩ := hcell s hs
  obtain ⟨b1, b2⟩ := hcell 0 (by simp)
  simp only [squareModel, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by positivity, ?_⟩
  rcases (by
    by_contra hcon
    push Not at hcon
    linarith [hcon.1, hcon.2.1, hcon.2.2] : 0 < α ∨ 0 < β ∨ 0 < γ) with h | h | h
  · have := mul_pos h a2
    positivity
  · have := mul_pos (mul_pos h hr) b2
    positivity
  · have := mul_pos (mul_pos (mul_pos h (by norm_num : (0 : ℝ) < 3 / 16)) hr) hsn
    positivity

/-- The model stays in the open triangle below the diagonal. -/
theorem squareModel_sum_lt (hw : IsLoopWeight α β γ) {τ s : ℝ} (hs : IsLoopWidth α β γ s) :
    (squareModel α β γ (τ, s)).1 + (squareModel α β γ (τ, s)).2 < 1 := by
  obtain ⟨hα, hβ, hγ, hsum, -⟩ := hw
  have hs' := abs_le.1 hs.1
  have h1 := cellMap_right_sum_neg τ hs.1
  have h0 := cellMap_right_sum_neg τ (s := 0) (by simp)
  have h2 := Real.cos_le_one (Real.pi / 4 - τ * (Real.pi / 2))
  have h3 := Real.sin_le_one (Real.pi / 4 - τ * (Real.pi / 2))
  have hr : 0 < 1 + s / 3 := by linarith
  simp only [squareModel, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases hs.2 with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases (by
      by_contra hcon
      push Not at hcon
      linarith [hcon.1, hcon.2.1, hcon.2.2] : 0 < α ∨ 0 < β ∨ 0 < γ) with h | h | h <;>
      nlinarith
  · linarith
  · nlinarith

/-- The cosine minus the sine of the round loop in the model. -/
theorem cos_sub_sin_eq (τ : ℝ) :
    Real.cos (Real.pi / 4 - τ * (Real.pi / 2)) - Real.sin (Real.pi / 4 - τ * (Real.pi / 2)) =
      Real.sqrt 2 * Real.sin (τ * (Real.pi / 2)) := by
  rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- The model is injective. -/
theorem squareModel_injective (hw : IsLoopWeight α β γ) {τ s τ' s' : ℝ}
    (hτ : τ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hτ' : τ' ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hs : IsLoopWidth α β γ s) (hs' : IsLoopWidth α β γ s')
    (h : squareModel α β γ (τ, s) = squareModel α β γ (τ', s')) : τ = τ' ∧ s = s' := by
  by_cases hcell : α = 1 ∧ β = 0 ∧ γ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hcell
    simp only [squareModel, one_smul, zero_mul, zero_smul, add_zero] at h
    exact cellMap_injective (by norm_num) _ hs.1 hs'.1 (add_right_cancel h)
  -- otherwise the parameter across the band is read off first
  have hss : s = s' := by
    rcases hs.2 with e | e | e
    · rcases hs'.2 with e' | e' | e'
      · rw [e, e']
      · exact absurd e' hcell
      · obtain ⟨rfl, rfl, rfl⟩ := e'
        simp only [squareModel, zero_mul, zero_smul, zero_add, one_mul] at h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        have := Real.cos_sq_add_sin_sq (Real.pi / 4 - τ * (Real.pi / 2))
        have := Real.cos_sq_add_sin_sq (Real.pi / 4 - τ' * (Real.pi / 2))
        have h3 : (3 / 16 * (1 + s / 3)) ^ 2 = (3 / 16 * (1 + s' / 3)) ^ 2 := by
          linear_combination
            (3 / 16 * (1 + s / 3) * Real.cos (Real.pi / 4 - τ * (Real.pi / 2)) +
              3 / 16 * (1 + s' / 3) * Real.cos (Real.pi / 4 - τ' * (Real.pi / 2))) * h1 +
            (3 / 16 * (1 + s / 3) * Real.sin (Real.pi / 4 - τ * (Real.pi / 2)) +
              3 / 16 * (1 + s' / 3) * Real.sin (Real.pi / 4 - τ' * (Real.pi / 2))) * h2 -
            (3 / 16 * (1 + s / 3)) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi / 4 - τ * (Real.pi / 2)) +
            (3 / 16 * (1 + s' / 3)) ^ 2 *
              Real.cos_sq_add_sin_sq (Real.pi / 4 - τ' * (Real.pi / 2))
        have := abs_le.1 hs.1
        have := abs_le.1 hs'.1
        nlinarith
    · exact absurd e hcell
    · obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [squareModel, zero_mul, zero_smul, zero_add, one_mul] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have h3 : (3 / 16 * (1 + s / 3)) ^ 2 = (3 / 16 * (1 + s' / 3)) ^ 2 := by
        linear_combination
          (3 / 16 * (1 + s / 3) * Real.cos (Real.pi / 4 - τ * (Real.pi / 2)) +
            3 / 16 * (1 + s' / 3) * Real.cos (Real.pi / 4 - τ' * (Real.pi / 2))) * h1 +
          (3 / 16 * (1 + s / 3) * Real.sin (Real.pi / 4 - τ * (Real.pi / 2)) +
            3 / 16 * (1 + s' / 3) * Real.sin (Real.pi / 4 - τ' * (Real.pi / 2))) * h2 -
          (3 / 16 * (1 + s / 3)) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi / 4 - τ * (Real.pi / 2)) +
          (3 / 16 * (1 + s' / 3)) ^ 2 *
            Real.cos_sq_add_sin_sq (Real.pi / 4 - τ' * (Real.pi / 2))
      have := abs_le.1 hs.1
      have := abs_le.1 hs'.1
      nlinarith
  subst hss
  refine ⟨?_, rfl⟩
  obtain ⟨hα, hβ, hγ, hsum, -⟩ := hw
  have hp := Real.pi_pos
  have hr : 0 < 1 + s / 3 := by linarith [(abs_le.1 hs.1).1]
  -- the difference of the two coordinates increases along the band
  have key : StrictMonoOn (fun t : ℝ => (α + β * (1 + s / 3)) * t +
      γ * (3 / 16) * (1 + s / 3) * (Real.sqrt 2 * Real.sin (t * (Real.pi / 2))))
      (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    have hsin : Real.sin (x * (Real.pi / 2)) < Real.sin (y * (Real.pi / 2)) :=
      Real.strictMonoOn_sin ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
        ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ (by nlinarith)
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    dsimp only
    rcases hγ.eq_or_lt with hg | hg
    · have hpos : 0 < α + β * (1 + s / 3) := by
        rcases hα.eq_or_lt with ha | ha
        · have : β = 1 := by linarith
          nlinarith
        · positivity
      rw [← hg]
      nlinarith
    · have hk : 0 < γ * (3 / 16) * (1 + s / 3) := by positivity
      have h3 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsin h2) hk
      have h4 : (α + β * (1 + s / 3)) * x ≤ (α + β * (1 + s / 3)) * y :=
        mul_le_mul_of_nonneg_left hxy.le (by positivity)
      linarith
  refine key.injOn hτ hτ' ?_
  have hval : ∀ t : ℝ, (squareModel α β γ (t, s)).1 - (squareModel α β γ (t, s)).2 =
      (α + β * (1 + s / 3)) * t +
        γ * (3 / 16) * (1 + s / 3) * (Real.sqrt 2 * Real.sin (t * (Real.pi / 2))) := by
    intro t
    rw [← cos_sub_sin_eq]
    have e : α = 0 ∨ s = 0 := by
      rcases hs.2 with e | e | e
      · exact Or.inr e
      · exact absurd e hcell
      · exact Or.inl e.1
    simp only [squareModel, cellMap_right_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rcases e with rfl | rfl
    · ring
    · simp only [cellMap_right_zero]
      ring
  rw [← hval, ← hval, h]

/-- The velocity of the core of the right-turn cell points to the right of every direction of
the quadrant of the round loop. -/
theorem core_cross_dir_pos {τ : ℝ} (hτ : τ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    0 < (1 - deriv (corner (1 / 16)) τ) / 2 * Real.sin (Real.pi / 4 - τ * (Real.pi / 2)) +
      (1 + deriv (corner (1 / 16)) τ) / 2 * Real.cos (Real.pi / 4 - τ * (Real.pi / 2)) := by
  have hp := Real.pi_pos
  set φ := Real.pi / 4 - τ * (Real.pi / 2) with hφ
  have hφ0 : 0 ≤ φ := by rw [hφ]; nlinarith [hτ.2]
  have hφ1 : φ ≤ Real.pi / 2 := by rw [hφ]; nlinarith [hτ.1]
  rcases lt_or_ge τ (-(3 / 32)) with h | h
  · rw [deriv_corner_of_lt (by norm_num) (by linarith)]
    have : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi (by rw [hφ]; nlinarith) (by linarith)
    linarith
  rcases lt_or_ge (3 / 32) τ with h' | h'
  · rw [deriv_corner_of_gt (by norm_num) (by linarith)]
    have : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by rw [hφ]; nlinarith⟩
    linarith
  have hd := abs_le.1 (abs_deriv_corner_le (l := 1 / 16) (by norm_num) τ)
  have hc : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by rw [hφ]; nlinarith⟩
  have hs : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [hφ]; nlinarith) (by linarith)
  rcases hd.1.eq_or_lt with e | e
  · rw [← e]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hd.2) hs.le]

/-- The velocity of the core of the right-turn cell points to the right of the radius. -/
theorem core_cross_radius_pos (τ : ℝ) :
    0 < (1 - corner (1 / 16) τ + deriv (corner (1 / 16)) τ * τ) / 2 := by
  rcases lt_or_ge τ (-(3 / 32)) with h | h
  · rw [deriv_corner_of_lt (by norm_num) (by linarith),
      corner_eq_abs (by norm_num) (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
    linarith
  rcases lt_or_ge (3 / 32) τ with h' | h'
  · rw [deriv_corner_of_gt (by norm_num) (by linarith),
      corner_eq_abs (by norm_num) (by rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by linarith)]
    linarith
  have h1 := corner_le (l := 1 / 16) (by norm_num) τ
  have h3 : |τ| ≤ 3 / 32 := abs_le.2 ⟨h, h'⟩
  have h4 : |deriv (corner (1 / 16)) τ * τ| ≤ 1 * (3 / 32) := by
    rw [abs_mul]
    exact mul_le_mul (abs_deriv_corner_le (by norm_num) τ) h3 (abs_nonneg _) (by norm_num)
  have := (abs_le.1 h4).1
  linarith

/-- The model is an immersion at the parameters of an embedded band. -/
theorem injective_fderiv_squareModel (hw : IsLoopWeight α β γ) {τ s : ℝ}
    (hτ : τ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hs : IsLoopWidth α β γ s) :
    Function.Injective (fderiv ℝ (squareModel α β γ) (τ, s)) := by
  have hdiff : Differentiable ℝ (squareModel α β γ) := by
    have hc := (contDiff_cellMap (1 / 16) Turn.right).differentiable (n := ∞) (by simp)
    unfold squareModel
    fun_prop
  set φ := Real.pi / 4 - τ * (Real.pi / 2) with hφ
  have hu : HasDerivAt (fun t : ℝ => Real.pi / 4 - t * (Real.pi / 2)) (-(Real.pi / 2)) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (Real.pi / 2)).const_sub (Real.pi / 4)
  have hE : HasDerivAt (fun t : ℝ => (Real.cos (Real.pi / 4 - t * (Real.pi / 2)),
      Real.sin (Real.pi / 4 - t * (Real.pi / 2))))
      (-Real.sin φ * -(Real.pi / 2), Real.cos φ * -(Real.pi / 2)) τ :=
    hu.cos.prodMk hu.sin
  have hh : HasDerivAt (fun t : ℝ => 1 + t / 3) (1 / 3) s :=
    ((hasDerivAt_id s).div_const 3).const_add 1
  have hA : HasDerivAt (fun t : ℝ => squareModel α β γ (t, s)) _ τ :=
    ((((hasDerivAt_rightCell_fst (l := 1 / 16) (by norm_num) τ s).add_const _).const_smul α).add
      (((hasDerivAt_rightCell_fst (l := 1 / 16) (by norm_num) τ 0).add_const _).const_smul
        (β * (1 + s / 3)))).add (hE.const_smul (γ * (3 / 16) * (1 + s / 3)))
  have hB : HasDerivAt (fun t : ℝ => squareModel α β γ (τ, t)) _ s :=
    ((((hasDerivAt_rightCell_snd (1 / 16) τ s).add_const _).const_smul α).add
      ((hh.const_mul β).smul_const (cellMap (1 / 16) Turn.right (τ, 0) + (1 / 2, 1 / 2)))).add
        ((hh.const_mul (γ * (3 / 16))).smul_const (Real.cos φ, Real.sin φ))
  refine injective_fderiv_of_partials (hdiff _) hA hB (ne_of_gt ?_)
  simp only [cellMap_right_zero, mirror_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  have hp := Real.pi_pos
  have h1 := Real.cos_sq_add_sin_sq φ
  obtain ⟨hα, hβ, hγ, hsum, hap⟩ := hw
  rcases hs.2 with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hd0 : diag (1 / 16) (τ, -0) = τ := by simp [diag]
    simp only [hd0]
    have c1 := core_cross_dir_pos hτ
    have c2 := core_cross_radius_pos τ
    rw [← hφ] at c1
    have c3 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
      ⟨by rw [hφ]; nlinarith [hτ.2], by rw [hφ]; nlinarith [hτ.1]⟩
    have c4 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi
      (by rw [hφ]; nlinarith [hτ.2]) (by rw [hφ]; nlinarith [hτ.1])
    -- the radius has both coordinates nonnegative
    have c5 : 0 ≤ (1 + τ - corner (1 / 16) τ) / 2 ∧ 0 ≤ (1 - τ - corner (1 / 16) τ) / 2 := by
      have h := cellMap_mem_closedSquare Turn.right (abs_le.2 hτ) (s := 0) (by simp)
      rw [cellMap_right_zero] at h
      exact ⟨by linarith [(abs_le.1 h.1).1], by linarith [(abs_le.1 h.2).1]⟩
    set D := deriv (corner (1 / 16)) τ
    set C := corner (1 / 16) τ
    rcases hap with rfl | rfl
    · have t1 : 0 ≤ β * β * ((1 - C + D * τ) / 2) := by positivity
      have t2 : 0 ≤ β * γ * ((1 - D) / 2 * Real.sin φ + (1 + D) / 2 * Real.cos φ) := by positivity
      have t3 : 0 ≤ β * γ * ((1 + τ - C) / 2 * Real.cos φ + (1 - τ - C) / 2 * Real.sin φ) *
          Real.pi := by
        have := mul_nonneg c5.1 c3
        have := mul_nonneg c5.2 c4
        positivity
      have t4 : 0 ≤ γ * γ * Real.pi := by positivity
      rcases hγ.eq_or_lt with hg | hg
      · have hb : β = 1 := by linarith
        subst hb
        rw [← hg]
        nlinarith
      · have t5 : 0 < γ * γ * Real.pi := by positivity
        nlinarith
    · have t1 : 0 ≤ α * (α + β) := by positivity
      have t2 : 0 ≤ (α + β) * β * ((1 - C + D * τ) / 2) := by positivity
      rcases hα.eq_or_lt with ha | ha
      · have hb : β = 1 := by linarith
        subst hb
        rw [← ha]
        nlinarith
      · have t3 : 0 < α * (α + β) := by positivity
        nlinarith
  · have hD := deriv_diag_pos (s := -s) (by rw [abs_neg]; exact hs.1)
      (neg_le_deriv_shear (τ / (1 / 16))) (deriv_shear_nonpos (τ / (1 / 16)))
    nlinarith
  · have hr : 0 < 1 + s / 3 := by linarith [(abs_le.1 hs.1).1]
    nlinarith [mul_pos hr hp]

/-! ### The loops in space -/

/-- Two quarter turns of points of the quadrant, open on the first axis, agree only for the same
number of turns up to four. -/
theorem quarter_quadrant_eq {m m' : ℤ} {p p' : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 < p.2)
    (hp' : 0 ≤ p'.1 ∧ 0 < p'.2) (h : quarter m p = quarter m' p') : m % 4 = m' % 4 ∧ p = p' := by
  have h' : p = quarter (-m + m') p' := by rw [quarter_add, ← h, quarter_neg_quarter]
  have hx := congrArg Prod.fst h'
  have hy := congrArg Prod.snd h'
  rcases (by omega : (-m + m') % 4 = 0 ∨ (-m + m') % 4 = 1 ∨ (-m + m') % 4 = 2 ∨
    (-m + m') % 4 = 3) with e | e | e | e
  · refine ⟨by omega, ?_⟩
    rw [h', quarter_congr (n' := 0) (by omega), quarter_zero]
  all_goals
    exfalso
    simp [quarter, dirX, dirY, e] at hx hy
    linarith [hp.1, hp.2, hp'.1, hp'.2]

/-- The loops are injective modulo their period at the parameters of an embedded band. -/
theorem squareLoop_eq_imp (hw : IsLoopWeight α β γ) {τ s τ' s' : ℝ} (hs : IsLoopWidth α β γ s)
    (hs' : IsLoopWidth α β γ s') (h : squareLoop α β γ (τ, s) = squareLoop α β γ (τ', s')) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  have hP : squareLoopPlane α β γ (4 * τ + 5 / 2, s) =
      squareLoopPlane α β γ (4 * τ' + 5 / 2, s') := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    simp [squareLoop] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  set Λ := 4 * τ + 5 / 2 with hΛ
  set Λ' := 4 * τ' + 5 / 2 with hΛ'
  have hr := sub_round_mem Λ
  have hr' := sub_round_mem Λ'
  rw [squareLoopPlane_eq α β γ (round Λ) (by rw [abs_lt]; constructor <;> linarith)
      (hs.1.trans (by norm_num)),
    squareLoopPlane_eq α β γ (round Λ') (by rw [abs_lt]; constructor <;> linarith)
      (hs'.1.trans (by norm_num))] at hP
  obtain ⟨hm, hpp⟩ := quarter_quadrant_eq (squareModel_quadrant hw hr hs.1)
    (squareModel_quadrant hw hr' hs'.1) hP
  obtain ⟨e1, e2⟩ := squareModel_injective hw ⟨hr.1, hr.2.le⟩ ⟨hr'.1, hr'.2.le⟩ hs hs' hpp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, round Λ' = round Λ + 4 * k :=
    ⟨(round Λ' - round Λ) / 4, by omega⟩
  refine ⟨e2, k, ?_⟩
  rw [hk] at e1
  push_cast at e1
  linarith

/-- The loops lie in the open diamond below the crossing, in the plane `z = 0`. -/
theorem squareLoop_diamond (hw : IsLoopWeight α β γ) (τ : ℝ) {s : ℝ} (hs : IsLoopWidth α β γ s) :
    |squareLoop α β γ (τ, s) 0 + 1 / 4| + |squareLoop α β γ (τ, s) 1 + 1 / 4| < 1 / 2 ∧
      squareLoop α β γ (τ, s) 2 = 0 := by
  refine ⟨?_, by simp [squareLoop]⟩
  set Λ := 4 * τ + 5 / 2 with hΛ
  have hr := sub_round_mem Λ
  obtain ⟨ha, hb⟩ := squareModel_quadrant hw hr hs.1
  have hab := squareModel_sum_lt hw (τ := Λ - round Λ) hs
  have e0 : squareLoop α β γ (τ, s) 0 + 1 / 4 = (squareLoopPlane α β γ (Λ, s)).1 / 2 := by
    simp [squareLoop, hΛ]
    ring
  have e1 : squareLoop α β γ (τ, s) 1 + 1 / 4 = (squareLoopPlane α β γ (Λ, s)).2 / 2 := by
    simp [squareLoop, hΛ]
    ring
  rw [e0, e1, squareLoopPlane_eq α β γ (round Λ) (by rw [abs_lt]; constructor <;> linarith)
    (hs.1.trans (by norm_num))]
  simp only [quarter]
  rcases dir_cases (2 - round Λ) with ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ <;>
    simp only [ex, ey, one_mul, zero_mul, neg_mul, sub_zero, zero_sub, add_zero,
      zero_add, sub_neg_eq_add, abs_div, abs_neg, abs_two, abs_of_nonneg ha, abs_of_pos hb] <;>
    linarith

/-- The loops are immersed at the parameters of an embedded band. -/
theorem injective_fderiv_squareLoop (hw : IsLoopWeight α β γ) (τ : ℝ) {s : ℝ}
    (hs : IsLoopWidth α β γ s) : Function.Injective (fderiv ℝ (squareLoop α β γ) (τ, s)) := by
  set j := round (4 * τ + 5 / 2) with hj
  have hr := sub_round_mem (4 * τ + 5 / 2)
  rw [← hj] at hr
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((4 * q.1 + 5 / 2 - j, q.2) : ℝ × ℝ) := by fun_prop
  have hev : squareLoop α β γ =ᶠ[𝓝 (τ, s)] fun q =>
      !₂[((quarter (2 - j) (squareModel α β γ (4 * q.1 + 5 / 2 - j, q.2))).1 - 1 / 2) / 2,
        ((quarter (2 - j) (squareModel α β γ (4 * q.1 + 5 / 2 - j, q.2))).2 - 1 / 2) / 2, 0] := by
    have hc : Continuous fun q : ℝ × ℝ => 4 * q.1 + 5 / 2 - j := by fun_prop
    have ho : IsOpen {q : ℝ × ℝ | |4 * q.1 + 5 / 2 - j| < 3 / 4 ∧ |q.2| < 3 / 2} :=
      (isOpen_lt hc.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
    filter_upwards [ho.mem_nhds (x := (τ, s)) ⟨by dsimp only; rw [abs_lt]; constructor <;> linarith,
      lt_of_le_of_lt hs.1 (by norm_num)⟩] with q hq
    simp only [squareLoop, squareLoopPlane_eq α β γ j hq.1 hq.2.le]
  rw [hev.fderiv_eq]
  -- the plane part of the derivative is injective
  have hM : ContDiff ℝ ∞ (squareModel α β γ) := by
    have := contDiff_cellMap (1 / 16) Turn.right
    unfold squareModel
    fun_prop
  set T : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun p =>
    quarter (-(2 - j)) (2 * p 0 + 1 / 2, 2 * p 1 + 1 / 2) with hT
  have hTd : ContDiff ℝ ∞ T := by
    simp only [hT, quarter]
    fun_prop
  have hcd : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      !₂[((quarter (2 - j) (squareModel α β γ (4 * q.1 + 5 / 2 - j, q.2))).1 - 1 / 2) / 2,
        ((quarter (2 - j) (squareModel α β γ (4 * q.1 + 5 / 2 - j, q.2))).2 - 1 / 2) / 2, 0] := by
    have h2 := hM.comp hin
    refine contDiff_vec3 ?_ ?_ contDiff_const <;> simp only [quarter]
    · exact ((((contDiff_const.mul h2.fst).sub (contDiff_const.mul h2.snd)).sub
        contDiff_const).div_const 2)
    · exact ((((contDiff_const.mul h2.fst).add (contDiff_const.mul h2.snd)).sub
        contDiff_const).div_const 2)
  refine injective_fderiv_of_comp (P := T) (hTd.differentiable (by simp) _)
    (hcd.differentiable (by simp) _) ?_
  have hcomp : (T ∘ fun q : ℝ × ℝ =>
      !₂[((quarter (2 - j) (squareModel α β γ (4 * q.1 + 5 / 2 - j, q.2))).1 - 1 / 2) / 2,
        ((quarter (2 - j) (squareModel α β γ (4 * q.1 + 5 / 2 - j, q.2))).2 - 1 / 2) / 2, 0]) =
      squareModel α β γ ∘ fun q : ℝ × ℝ => ((4 * q.1 + 5 / 2 - j, q.2) : ℝ × ℝ) := by
    funext q
    have e : ∀ p : ℝ × ℝ,
        ((2 * ((p.1 - 1 / 2) / 2) + 1 / 2, 2 * ((p.2 - 1 / 2) / 2) + 1 / 2) : ℝ × ℝ) = p :=
      fun p => Prod.ext (by ring) (by ring)
    simp only [Function.comp_apply, hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e, quarter_neg_quarter]
  have hlin : HasFDerivAt (fun q : ℝ × ℝ => ((4 * q.1 + 5 / 2 - j, q.2) : ℝ × ℝ))
      (((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (τ, s) :=
    (((hasFDerivAt_fst.const_mul 4).add_const (5 / 2 : ℝ)).sub_const (j : ℝ)).prodMk hasFDerivAt_snd
  rw [hcomp, ((hM.differentiable (by simp) _).hasFDerivAt.comp (τ, s) hlin).fderiv,
    ContinuousLinearMap.coe_comp]
  refine (injective_fderiv_squareModel hw ⟨hr.1, hr.2.le⟩ hs).comp fun v w hvw => ?_
  simp at hvw
  exact Prod.ext hvw.1 hvw.2

/-! ### The two ends -/

/-- The band along the periodic walk. -/
theorem squareLoop_first (q : ℝ × ℝ) : squareLoop 1 0 0 q =
    !₂[(chain loopCell (4 * q.1 + 5 / 2, q.2)).1 / 2,
      (chain loopCell (4 * q.1 + 5 / 2, q.2)).2 / 2, 0] := by
  simp [squareLoop, squareLoopPlane]

/-- The small cube about the centre of the square, turned upside down. -/
def circleChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(1 / 4) + p 0 / 16, -(1 / 4) - p 1 / 16, -(p 2 / 16)]

/-- The last loop is the standard circle in the small cube turned upside down. -/
theorem squareLoop_last (τ s : ℝ) :
    squareLoop 0 0 1 (τ, s) = circleChart (flatRing (2 * Real.pi * τ, s)) := by
  have e : Real.pi / 4 + (2 - (4 * τ + 5 / 2)) * (Real.pi / 2) = -(2 * Real.pi * τ) := by ring
  simp only [squareLoop, squareLoopPlane, loopDir, e, Real.cos_neg, Real.sin_neg, zero_mul,
    zero_smul, zero_add, one_mul, circleChart, flatRing]
  ext k
  fin_cases k <;> simp <;> ring

end Skein.Curl
