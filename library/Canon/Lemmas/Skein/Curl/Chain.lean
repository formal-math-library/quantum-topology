import Canon.Lemmas.Skein.Curl.Cell
import Canon.Lemmas.Skein.StripSurgery

/-!
# Bands along walks on the square grid

A walk on the square grid of the plane is a sequence of cells `c j`, `j : ℤ`: the walk enters the
unit square about the grid point `((c j).gx, (c j).gy)` with the heading `(c j).n` (in quarter
turns), passes through it straight on or turning left or right, and enters the next square.  The
band along the walk is the map `Skein.Curl.chain c` of the parameter plane, with variables `Λ`
along the walk and `s` across it, which for `Λ` near the integer `j` is the cell of
`Canon.Lemmas.Skein.Curl.Cell` at scale `1 / 16` placed in the `j`-th square.

## Main definitions and statements

* `Skein.Curl.Cell`, `Skein.Curl.IsWalk`, `Skein.Curl.chain`: walks and their bands.
* `Skein.Curl.contDiff_chain`: the band is smooth.
* `Skein.Curl.chain_mem_square`: the part of the band in the `j`-th cell lies in the `j`-th
  square.
* `Skein.Curl.chain_inj`: if the walk does not run through an edge of the grid in both
  directions, two parameters of the band `|s| ≤ 1` with the same image are equal or belong to two
  cells with the same grid point.
* `Skein.Curl.image_chain_cell`: the part of the band in the `j`-th cell is the band of the
  standard picture of this cell.
* `Skein.Curl.det_fderiv_chain_pos`: the Jacobian determinant of the band is positive.
* `Skein.Curl.heading`, `Skein.Curl.fderiv_chain_core`: the heading angle of the core of the
  band, a smooth function, and the velocity of the core.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Curl

/-! ### Quarter turns -/

/-- The unit vector of `n` quarter turns has length `1`. -/
theorem dirX_sq_add_dirY_sq (n : ℤ) : dirX n * dirX n + dirY n * dirY n = 1 := by
  rcases dir_cases n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

/-- Rotating by no quarter turn is the identity. -/
theorem quarter_zero (p : ℝ × ℝ) : quarter 0 p = p := by
  simp [quarter, dirX, dirY]

/-- Rotating by `n` quarter turns and back is the identity. -/
theorem quarter_neg_quarter (n : ℤ) (p : ℝ × ℝ) : quarter (-n) (quarter n p) = p := by
  rw [← quarter_add, neg_add_cancel, quarter_zero]

/-- Rotating back by `n` quarter turns and forth is the identity. -/
theorem quarter_quarter_neg (n : ℤ) (p : ℝ × ℝ) : quarter n (quarter (-n) p) = p := by
  rw [← quarter_add, add_neg_cancel, quarter_zero]

/-- Quarter turns are injective. -/
theorem quarter_injective (n : ℤ) : Function.Injective (quarter n) := fun p q h => by
  rw [← quarter_neg_quarter n p, h, quarter_neg_quarter]

/-- Quarter turns preserve the open squares about the origin. -/
theorem abs_quarter_lt (n : ℤ) {p : ℝ × ℝ} {B : ℝ} (h1 : |p.1| < B) (h2 : |p.2| < B) :
    |(quarter n p).1| < B ∧ |(quarter n p).2| < B := by
  rcases dir_cases n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only [quarter, e1, e2] <;> constructor <;> simpa using (by assumption)

/-- Quarter turns preserve the closed squares about the origin. -/
theorem abs_quarter_le (n : ℤ) {p : ℝ × ℝ} {B : ℝ} (h1 : |p.1| ≤ B) (h2 : |p.2| ≤ B) :
    |(quarter n p).1| ≤ B ∧ |(quarter n p).2| ≤ B := by
  rcases dir_cases n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only [quarter, e1, e2] <;> constructor <;> simpa using (by assumption)

/-- A quarter turn of a translate along the first axis. -/
theorem quarter_sub_one (n : ℤ) (a b : ℝ) :
    quarter n (a - 1, b) = ((quarter n (a, b)).1 - dirX n, (quarter n (a, b)).2 - dirY n) := by
  simp only [quarter]
  ext <;> simp <;> ring

/-! ### Walks -/

/-- A cell of a walk on the square grid: the grid point `(gx, gy)` at the centre of its unit
square, the heading `n`, in quarter turns, with which the walk enters the square, and the way
in which it passes through the square. -/
structure Cell where
  /-- The first coordinate of the grid point. -/
  gx : ℤ
  /-- The second coordinate of the grid point. -/
  gy : ℤ
  /-- The heading on entering the cell, in quarter turns. -/
  n : ℤ
  /-- Straight on, or a turn to the left or to the right. -/
  turn : Turn

/-- The point of the plane at the place `p` of the cell `c`: the model cell is turned by the
heading of `c` and moved to its grid point. -/
def Cell.place (c : Cell) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((c.gx : ℝ) + (quarter c.n p).1, (c.gy : ℝ) + (quarter c.n p).2)

/-- The sequence of cells `c` is a walk on the grid: the heading of each cell is the heading of
the cell before it turned by its turn, and its grid point is the next grid point in the
direction of this heading. -/
def IsWalk (c : ℤ → Cell) : Prop :=
  ∀ j, (c (j + 1)).n = (c j).n + (c j).turn.num ∧
    ((c (j + 1)).gx : ℝ) = (c j).gx + dirX (c (j + 1)).n ∧
    ((c (j + 1)).gy : ℝ) = (c j).gy + dirY (c (j + 1)).n

/-- The band of the `j`-th cell of a walk, in the variables `(Λ, s)` of the band along the walk:
the cell at scale `1 / 16`, in the variables `(Λ - j, s)`, at its place in the plane.  The
variable `s` is clamped, so that the map is defined and smooth on the whole plane. -/
def cellBand (c : ℤ → Cell) (j : ℤ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (c j).place (cellMap (1 / 16) (c j).turn (q.1 - j, StripSurgery.clamp q.2))

/-- The band along a walk: at the parameter `(Λ, s)` it is the band of the cell whose number is
the integer nearest to `Λ`. -/
def chain (c : ℤ → Cell) (q : ℝ × ℝ) : ℝ × ℝ :=
  cellBand c (round q.1) q

/-- Placing a point in a cell is injective. -/
theorem Cell.place_injective (c : Cell) : Function.Injective c.place := fun p q h => by
  have h1 : (quarter c.n p).1 = (quarter c.n q).1 := by
    have := congrArg Prod.fst h
    simpa [Cell.place] using this
  have h2 : (quarter c.n p).2 = (quarter c.n q).2 := by
    have := congrArg Prod.snd h
    simpa [Cell.place] using this
  exact quarter_injective c.n (Prod.ext h1 h2)

/-- The band of a cell is smooth. -/
theorem contDiff_cellBand (c : ℤ → Cell) (j : ℤ) : ContDiff ℝ ∞ (cellBand c j) := by
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      cellMap (1 / 16) (c j).turn (q.1 - j, StripSurgery.clamp q.2) :=
    (contDiff_cellMap _ _).comp
      ((contDiff_fst.sub contDiff_const).prodMk (StripSurgery.contDiff_clamp.comp contDiff_snd))
  unfold cellBand Cell.place quarter
  exact (contDiff_const.add ((contDiff_const.mul hF.fst).sub (contDiff_const.mul hF.snd))).prodMk
    (contDiff_const.add ((contDiff_const.mul hF.fst).add (contDiff_const.mul hF.snd)))

/-- Gluing along the integers, pointwise: if `f (j + 1)` and `f j` agree where the coordinate
`ρ` lies in `[j + 1/4, j + 3/4]`, then `f (round (ρ x)) x = f j x` where `ρ` is at distance less
than `3/4` from `j`. -/
theorem glue_round {X E : Type*} {f : ℤ → X → E} {ρ : X → ℝ}
    (h : ∀ (j : ℤ) (x : X), (j : ℝ) + 1 / 4 ≤ ρ x → ρ x ≤ j + 3 / 4 → f (j + 1) x = f j x)
    (j : ℤ) {x : X} (hx : |ρ x - j| < 3 / 4) : f (round (ρ x)) x = f j x := by
  have hr := abs_sub_round (ρ x)
  rw [abs_le] at hr
  rw [abs_lt] at hx
  have h1 : ((round (ρ x) - j : ℤ) : ℝ) < 2 := by push_cast; linarith [hr.1, hx.2]
  have h2 : (-2 : ℝ) < ((round (ρ x) - j : ℤ) : ℝ) := by push_cast; linarith [hr.2, hx.1]
  have h1' : round (ρ x) - j < 2 := by exact_mod_cast h1
  have h2' : -2 < round (ρ x) - j := by exact_mod_cast h2
  have h3 : round (ρ x) = j ∨ round (ρ x) = j + 1 ∨ round (ρ x) = j - 1 := by omega
  rcases h3 with h3 | h3 | h3
  · rw [h3]
  · rw [h3]
    rw [h3] at hr
    push_cast at hr
    exact h j x (by linarith [hr.2]) (by linarith [hx.2])
  · rw [h3]
    rw [h3] at hr
    push_cast at hr
    have := h (j - 1) x (by push_cast; linarith [hx.1]) (by push_cast; linarith [hr.1])
    rw [sub_add_cancel] at this
    exact this.symm

/-- The bands of two consecutive cells of a walk agree around their common door. -/
theorem cellBand_succ {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) (q : ℝ × ℝ)
    (h1 : (j : ℝ) + 1 / 4 ≤ q.1) (h2 : q.1 ≤ j + 3 / 4) :
    cellBand c (j + 1) q = cellBand c j q := by
  obtain ⟨hn, hx, hy⟩ := hw j
  have hc : |StripSurgery.clamp q.2| ≤ 3 := (StripSurgery.abs_clamp_le q.2).trans (by norm_num)
  have e1 : cellMap (1 / 16) (c j).turn (q.1 - j, StripSurgery.clamp q.2) =
      quarter (c j).turn.num (q.1 - j, 1 / 16 * StripSurgery.clamp q.2 / 4) :=
    cellMap_exit (by norm_num) _ (by simp only; linarith) hc
  have e2 : cellMap (1 / 16) (c (j + 1)).turn (q.1 - (j + 1 : ℤ), StripSurgery.clamp q.2) =
      (q.1 - (j + 1 : ℤ), 1 / 16 * StripSurgery.clamp q.2 / 4) :=
    cellMap_entry (by norm_num) _ (by push_cast; linarith) hc
  unfold cellBand Cell.place
  rw [e1, e2, ← quarter_add, ← hn]
  push_cast
  rw [show q.1 - ((j : ℝ) + 1) = q.1 - j - 1 by ring, quarter_sub_one]
  ext
  · simp only
    rw [hx]
    ring
  · simp only
    rw [hy]
    ring

/-- Near the `j`-th cell of a walk the band along the walk is the band of this cell. -/
theorem chain_eq_cellBand {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {q : ℝ × ℝ}
    (h : |q.1 - j| < 3 / 4) : chain c q = cellBand c j q :=
  glue_round (f := cellBand c) (ρ := Prod.fst) (cellBand_succ hw) j h

/-- Near the `j`-th cell of a walk the band along the walk is the band of this cell. -/
theorem chain_eventuallyEq {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {q : ℝ × ℝ}
    (h : |q.1 - j| < 3 / 4) : chain c =ᶠ[𝓝 q] cellBand c j := by
  have ho : IsOpen {p : ℝ × ℝ | |p.1 - j| < 3 / 4} :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
  filter_upwards [ho.mem_nhds h] with p hp
  exact chain_eq_cellBand hw j hp

/-- The band along a walk is smooth. -/
theorem contDiff_chain {c : ℤ → Cell} (hw : IsWalk c) : ContDiff ℝ ∞ (chain c) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have h : |q.1 - round q.1| < 3 / 4 := (abs_sub_round q.1).trans_lt (by norm_num)
  exact (contDiff_cellBand c (round q.1)).contDiffAt.congr_of_eventuallyEq
    (chain_eventuallyEq hw _ h)

/-- On the band `|s| ≤ 3/2` the band of a cell is the placed cell. -/
theorem cellBand_apply (c : ℤ → Cell) (j : ℤ) {Λ s : ℝ} (hs : |s| ≤ 3 / 2) :
    cellBand c j (Λ, s) = (c j).place (cellMap (1 / 16) (c j).turn (Λ - j, s)) := by
  unfold cellBand
  rw [StripSurgery.clamp_of_abs_le hs]

/-- The difference between a real number and the nearest integer lies in `[-1/2, 1/2)`. -/
theorem sub_round_mem (x : ℝ) : -(1 / 2) ≤ x - round x ∧ x - round x < 1 / 2 := by
  rw [round_eq]
  constructor
  · linarith [Int.floor_le (x + 1 / 2)]
  · linarith [Int.lt_floor_add_one (x + 1 / 2)]

/-! ### The band in the squares of the grid -/

/-- Up to its doors a cell at scale `1 / 16` stays in the closed unit square about the origin. -/
theorem cellMap_mem_closedSquare (k : Turn) {τ s : ℝ} (hτ : |τ| ≤ 1 / 2) (hs : |s| ≤ 1) :
    |(cellMap (1 / 16) k (τ, s)).1| ≤ 1 / 2 ∧ |(cellMap (1 / 16) k (τ, s)).2| ≤ 1 / 2 := by
  have hy : |(1 / 16 : ℝ) * s / 4| ≤ 1 / 2 := by
    rw [abs_le] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  rcases lt_or_eq_of_le hτ with h | h
  · have := cellMap_mem_square (by norm_num) le_rfl k h hs
    exact ⟨this.1.le, this.2.le⟩
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
    · rw [cellMap_exit (by norm_num) k (by simp only; linarith) (by simp only; linarith)]
      exact abs_quarter_le _ hτ hy
    · rw [cellMap_entry (by norm_num) k (by simp only; linarith) (by simp only; linarith)]
      exact ⟨hτ, hy⟩

/-- Between its doors the `j`-th cell of a walk stays in the open unit square about its grid
point. -/
theorem chain_mem_square {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {Λ s : ℝ} (hΛ : |Λ - j| < 1 / 2)
    (hs : |s| ≤ 1) : |(chain c (Λ, s)).1 - (c j).gx| < 1 / 2 ∧
      |(chain c (Λ, s)).2 - (c j).gy| < 1 / 2 := by
  rw [chain_eq_cellBand hw j (by simp only; linarith), cellBand_apply c j (by linarith)]
  have h := cellMap_mem_square (by norm_num) le_rfl (c j).turn hΛ hs
  have h' := abs_quarter_lt (c j).n h.1 h.2
  simpa [Cell.place] using h'

/-- Up to its doors the `j`-th cell of a walk stays in the closed unit square about its grid
point. -/
theorem chain_mem_closedSquare {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {Λ s : ℝ}
    (hΛ : |Λ - j| ≤ 1 / 2) (hs : |s| ≤ 1) : |(chain c (Λ, s)).1 - (c j).gx| ≤ 1 / 2 ∧
      |(chain c (Λ, s)).2 - (c j).gy| ≤ 1 / 2 := by
  rw [chain_eq_cellBand hw j (by simp only; linarith), cellBand_apply c j (by linarith)]
  have h := cellMap_mem_closedSquare (c j).turn hΛ hs
  have h' := abs_quarter_le (c j).n h.1 h.2
  simpa [Cell.place] using h'

/-- Two integers at distance less than `1` are equal. -/
theorem int_eq_of_abs_sub_lt {a b : ℤ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have h' : |((a - b : ℤ) : ℝ)| < 1 := by push_cast; exact h
  have h'' : |a - b| < 1 := by exact_mod_cast h'
  have := abs_lt.1 h''
  omega

/-- A point of the entry door of the `j`-th cell of a walk lies in the closed unit squares about
two grid points only: those of the `j`-th cell and of the cell before it. -/
theorem door_mem_closedSquare {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {y : ℝ} (hy : |y| < 1 / 2)
    {gx' gy' : ℤ} (h1 : |((c j).place (-(1 / 2), y)).1 - gx'| ≤ 1 / 2)
    (h2 : |((c j).place (-(1 / 2), y)).2 - gy'| ≤ 1 / 2) :
    (gx' = (c j).gx ∧ gy' = (c j).gy) ∨ (gx' = (c (j - 1)).gx ∧ gy' = (c (j - 1)).gy) := by
  obtain ⟨-, hx, hy'⟩ := hw (j - 1)
  rw [sub_add_cancel] at hx hy'
  rw [abs_lt] at hy
  rw [abs_le] at h1 h2
  have key : ∀ a b a' b' : ℤ, ((a : ℝ) = a' + dirX (c j).n) → ((b : ℝ) = b' + dirY (c j).n) →
      (-(1 / 2) ≤ (a : ℝ) + (dirX (c j).n * -(1 / 2) - dirY (c j).n * y) - gx' ∧
        (a : ℝ) + (dirX (c j).n * -(1 / 2) - dirY (c j).n * y) - gx' ≤ 1 / 2) →
      (-(1 / 2) ≤ (b : ℝ) + (dirY (c j).n * -(1 / 2) + dirX (c j).n * y) - gy' ∧
        (b : ℝ) + (dirY (c j).n * -(1 / 2) + dirX (c j).n * y) - gy' ≤ 1 / 2) →
      (gx' = a ∧ gy' = b) ∨ (gx' = a' ∧ gy' = b') := by
    intro a b a' b' hx hy' h1 h2
    rcases dir_cases (c j).n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rw [e1, e2] at h1 h2 <;> rw [e1] at hx <;> rw [e2] at hy'
    · have hx' : a = a' + 1 := by exact_mod_cast hx
      have hy'' : b = b' := by exact_mod_cast (by linarith : (b : ℝ) = b')
      have m1 : (0 : ℝ) ≤ ((a - gx' : ℤ) : ℝ) := by push_cast; linarith [h1.1]
      have m2 : ((a - gx' : ℤ) : ℝ) ≤ 1 := by push_cast; linarith [h1.2]
      have m3 : b = gy' := int_eq_of_abs_sub_lt (by
        rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, hy.1, hy.2])
      have m1' : 0 ≤ a - gx' := by exact_mod_cast m1
      have m2' : a - gx' ≤ 1 := by exact_mod_cast m2
      omega
    · have hx' : a = a' := by exact_mod_cast (by linarith : (a : ℝ) = a')
      have hy'' : b = b' + 1 := by exact_mod_cast hy'
      have m1 : (0 : ℝ) ≤ ((b - gy' : ℤ) : ℝ) := by push_cast; linarith [h2.1]
      have m2 : ((b - gy' : ℤ) : ℝ) ≤ 1 := by push_cast; linarith [h2.2]
      have m3 : a = gx' := int_eq_of_abs_sub_lt (by
        rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, hy.1, hy.2])
      have m1' : 0 ≤ b - gy' := by exact_mod_cast m1
      have m2' : b - gy' ≤ 1 := by exact_mod_cast m2
      omega
    · have hx' : a = a' - 1 := by exact_mod_cast (by linarith : (a : ℝ) = a' - 1)
      have hy'' : b = b' := by exact_mod_cast (by linarith : (b : ℝ) = b')
      have m1 : (-1 : ℝ) ≤ ((a - gx' : ℤ) : ℝ) := by push_cast; linarith [h1.1]
      have m2 : ((a - gx' : ℤ) : ℝ) ≤ 0 := by push_cast; linarith [h1.2]
      have m3 : b = gy' := int_eq_of_abs_sub_lt (by
        rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, hy.1, hy.2])
      have m1' : -1 ≤ a - gx' := by exact_mod_cast m1
      have m2' : a - gx' ≤ 0 := by exact_mod_cast m2
      omega
    · have hx' : a = a' := by exact_mod_cast (by linarith : (a : ℝ) = a')
      have hy'' : b = b' - 1 := by exact_mod_cast (by linarith : (b : ℝ) = b' - 1)
      have m1 : (-1 : ℝ) ≤ ((b - gy' : ℤ) : ℝ) := by push_cast; linarith [h2.1]
      have m2 : ((b - gy' : ℤ) : ℝ) ≤ 0 := by push_cast; linarith [h2.2]
      have m3 : a = gx' := int_eq_of_abs_sub_lt (by
        rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, hy.1, hy.2])
      have m1' : -1 ≤ b - gy' := by exact_mod_cast m1
      have m2' : b - gy' ≤ 0 := by exact_mod_cast m2
      omega
  exact key _ _ _ _ hx hy' h1 h2

/-- **Injectivity of the band along a walk.**  Suppose that the walk never runs through an edge
of the grid in both directions.  If two parameters of the band `|s| ≤ 1` have the same image,
then they are equal, or they belong to two different cells with the same grid point. -/
theorem chain_inj {c : ℤ → Cell} (hw : IsWalk c)
    (hedge : ∀ j j', (c (j - 1)).gx = (c j').gx → (c (j - 1)).gy = (c j').gy →
      (c j).gx = (c (j' - 1)).gx → (c j).gy = (c (j' - 1)).gy → False)
    {Λ s Λ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) (h : chain c (Λ, s) = chain c (Λ', s')) :
    (Λ = Λ' ∧ s = s') ∨ (round Λ ≠ round Λ' ∧ (c (round Λ)).gx = (c (round Λ')).gx ∧
      (c (round Λ)).gy = (c (round Λ')).gy) := by
  have hr := sub_round_mem Λ
  have hr' := sub_round_mem Λ'
  have e : chain c (Λ, s) = (c (round Λ)).place (cellMap (1 / 16) (c (round Λ)).turn
      (Λ - round Λ, s)) := by
    rw [chain_eq_cellBand hw (round Λ) (by simp only; rw [abs_lt]; constructor <;> linarith),
      cellBand_apply c _ (by linarith)]
  have e' : chain c (Λ', s') = (c (round Λ')).place (cellMap (1 / 16) (c (round Λ')).turn
      (Λ' - round Λ', s')) := by
    rw [chain_eq_cellBand hw (round Λ') (by simp only; rw [abs_lt]; constructor <;> linarith),
      cellBand_apply c _ (by linarith)]
  by_cases hjj : round Λ = round Λ'
  · left
    rw [e, e', ← hjj] at h
    have h2 := cellMap_injective (by norm_num) _ hs hs' ((c (round Λ)).place_injective h)
    exact ⟨by linarith [h2.1], h2.2⟩
  · by_cases hv : (c (round Λ)).gx = (c (round Λ')).gx ∧ (c (round Λ)).gy = (c (round Λ')).gy
    · exact Or.inr ⟨hjj, hv⟩
    · exfalso
      have hcl := chain_mem_closedSquare hw (round Λ) (Λ := Λ) (s := s)
        (by rw [abs_le]; constructor <;> linarith) hs
      have hcl' := chain_mem_closedSquare hw (round Λ') (Λ := Λ') (s := s')
        (by rw [abs_le]; constructor <;> linarith) hs'
      rw [h] at hcl
      by_cases h1 : -(1 / 2) < Λ - round Λ
      · have hop := chain_mem_square hw (round Λ) (Λ := Λ) (s := s)
          (by rw [abs_lt]; constructor <;> linarith) hs
        rw [h] at hop
        apply hv
        constructor
        · apply int_eq_of_abs_sub_lt
          have a1 := abs_lt.1 hop.1
          have a2 := abs_le.1 hcl'.1
          rw [abs_lt]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
        · apply int_eq_of_abs_sub_lt
          have a1 := abs_lt.1 hop.2
          have a2 := abs_le.1 hcl'.2
          rw [abs_lt]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      · by_cases h1' : -(1 / 2) < Λ' - round Λ'
        · have hop := chain_mem_square hw (round Λ') (Λ := Λ') (s := s')
            (by rw [abs_lt]; constructor <;> linarith) hs'
          apply hv
          constructor
          · apply int_eq_of_abs_sub_lt
            have a1 := abs_lt.1 hop.1
            have a2 := abs_le.1 hcl.1
            rw [abs_lt]
            constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
          · apply int_eq_of_abs_sub_lt
            have a1 := abs_lt.1 hop.2
            have a2 := abs_le.1 hcl.2
            rw [abs_lt]
            constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
        · have t1 : Λ - round Λ = -(1 / 2) := le_antisymm (not_lt.1 h1) hr.1
          have t2 : Λ' - round Λ' = -(1 / 2) := le_antisymm (not_lt.1 h1') hr'.1
          have hy : ∀ σ : ℝ, |σ| ≤ 1 → |(1 / 16 : ℝ) * σ / 4| < 1 / 2 := fun σ hσ => by
            rw [abs_le] at hσ
            rw [abs_lt]
            constructor <;> linarith [hσ.1, hσ.2]
          rw [t1, cellMap_entry (by norm_num) _ (by norm_num) (by simp only; linarith)] at e
          rw [t2, cellMap_entry (by norm_num) _ (by norm_num) (by simp only; linarith)] at e'
          have d1 := door_mem_closedSquare hw (round Λ) (hy s hs)
            (gx' := (c (round Λ')).gx) (gy' := (c (round Λ')).gy)
            (by rw [← e, h]; exact hcl'.1) (by rw [← e, h]; exact hcl'.2)
          have d2 := door_mem_closedSquare hw (round Λ') (hy s' hs')
            (gx' := (c (round Λ)).gx) (gy' := (c (round Λ)).gy)
            (by rw [← e']; exact hcl.1) (by rw [← e']; exact hcl.2)
          rcases d1 with d1 | d1
          · exact hv ⟨d1.1.symm, d1.2.symm⟩
          · rcases d2 with d2 | d2
            · exact hv ⟨d2.1, d2.2⟩
            · exact hedge (round Λ) (round Λ') d1.1.symm d1.2.symm d2.1 d2.2

/-! ### The image of a cell -/

/-- The band of the standard picture of a cell: the points of the closed unit square about its
grid point which, in the coordinates of the cell, lie in the band `cellSet (1 / 16)` of its
turn. -/
def Cell.band (c : Cell) : Set (ℝ × ℝ) :=
  {p | |p.1 - c.gx| ≤ 1 / 2 ∧ |p.2 - c.gy| ≤ 1 / 2 ∧
    quarter (-c.n) (p.1 - c.gx, p.2 - c.gy) ∈ cellSet (1 / 16) c.turn}

/-- The part of the band along a walk in the `j`-th cell sweeps out the band of the standard
picture of this cell. -/
theorem image_chain_cell {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) :
    chain c '' (Icc ((j : ℝ) - 1 / 2) (j + 1 / 2) ×ˢ Icc (-1 : ℝ) 1) = (c j).band := by
  ext p
  constructor
  · rintro ⟨⟨Λ, s⟩, ⟨hΛ, hs⟩, rfl⟩
    have hΛ' : |Λ - j| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hΛ.1, hΛ.2]
    have hs' : |s| ≤ 1 := abs_le.2 hs
    refine ⟨(chain_mem_closedSquare hw j hΛ' hs').1, (chain_mem_closedSquare hw j hΛ' hs').2, ?_⟩
    rw [chain_eq_cellBand hw j (by simp only; linarith), cellBand_apply c j (by linarith)]
    have : quarter (-(c j).n) (((c j).place (cellMap (1 / 16) (c j).turn (Λ - j, s))).1 - (c j).gx,
        ((c j).place (cellMap (1 / 16) (c j).turn (Λ - j, s))).2 - (c j).gy) =
        cellMap (1 / 16) (c j).turn (Λ - j, s) := by
      simp only [Cell.place, add_sub_cancel_left]
      exact quarter_neg_quarter _ _
    rw [this]
    exact (mem_cellSet_iff (by norm_num) _ _).2 ⟨_, _, hs', rfl⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨τ, s, hs, hm⟩ := (mem_cellSet_iff (by norm_num) _ _).1 h3
    have hb := abs_quarter_le (-(c j).n) (p := (p.1 - (c j).gx, p.2 - (c j).gy)) h1 h2
    rw [← hm] at hb
    have hs3 : |s| ≤ 3 := hs.trans (by norm_num)
    have hτ : |τ| ≤ 1 / 2 := by
      by_contra hcon
      rw [abs_le, not_and_or, not_le, not_le] at hcon
      rcases hcon with hcon | hcon
      · rw [cellMap_entry (by norm_num) _ (by simp only; linarith) hs3] at hb
        have := abs_le.1 hb.1
        simp only at this
        linarith [this.1]
      · have hex := cellMap_exit (l := 1 / 16) (by norm_num) (c j).turn (q := (τ, s))
          (by simp only; linarith) hs3
        have hb2 := abs_quarter_le (-(c j).turn.num) hb.1 hb.2
        rw [hex, quarter_neg_quarter] at hb2
        have := abs_le.1 hb2.1
        simp only at this
        linarith [this.2]
    refine ⟨((j : ℝ) + τ, s), ⟨?_, abs_le.1 hs⟩, ?_⟩
    · have := abs_le.1 hτ
      constructor <;> linarith [this.1, this.2]
    · rw [chain_eq_cellBand hw j (by simp only; rw [add_sub_cancel_left]; linarith),
        cellBand_apply c j (by linarith), add_sub_cancel_left, hm]
      have := quarter_quarter_neg (c j).n (p.1 - (c j).gx, p.2 - (c j).gy)
      unfold Cell.place
      rw [this]
      ext <;> simp

/-! ### The differential of the band -/

/-- The differential of the band along a walk near its `j`-th cell: the differential of the cell,
turned by the heading of the cell. -/
theorem fderiv_chain {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {Λ s : ℝ} (hΛ : |Λ - j| < 3 / 4)
    (hs : |s| < 3 / 2) (v : ℝ × ℝ) : fderiv ℝ (chain c) (Λ, s) v =
      quarter (c j).n (fderiv ℝ (cellMap (1 / 16) (c j).turn) (Λ - j, s) v) := by
  have ho : IsOpen {p : ℝ × ℝ | |p.2| < 3 / 2} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hev : chain c =ᶠ[𝓝 (Λ, s)] fun q : ℝ × ℝ =>
      (c j).place (cellMap (1 / 16) (c j).turn (q.1 - j, q.2)) := by
    filter_upwards [chain_eventuallyEq hw j (q := (Λ, s)) hΛ, ho.mem_nhds hs] with q h1 h2
    exact h1.trans (cellBand_apply c j (Λ := q.1) (s := q.2) (le_of_lt h2))
  rw [hev.fderiv_eq]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - (j : ℝ), q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (Λ, s) := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (Λ, s))).sub_const (j : ℝ) |>.prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (Λ, s)))
    rwa [ContinuousLinearMap.fst_prod_snd] at this
  have h2 : HasFDerivAt (cellMap (1 / 16) (c j).turn)
      (fderiv ℝ (cellMap (1 / 16) (c j).turn) (Λ - j, s)) (Λ - j, s) :=
    ((contDiff_cellMap _ _).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hD : HasFDerivAt (fun q : ℝ × ℝ => cellMap (1 / 16) (c j).turn (q.1 - j, q.2))
      (fderiv ℝ (cellMap (1 / 16) (c j).turn) (Λ - j, s)) (Λ, s) := by
    have := h2.comp (Λ, s) h1
    rwa [ContinuousLinearMap.comp_id] at this
  have hG := (((hD.fst.const_mul (dirX (c j).n)).sub (hD.snd.const_mul (dirY (c j).n))).const_add
    ((c j).gx : ℝ)).prodMk (((hD.fst.const_mul (dirY (c j).n)).add
      (hD.snd.const_mul (dirX (c j).n))).const_add ((c j).gy : ℝ))
  have hG' : HasFDerivAt (fun q : ℝ × ℝ =>
      (c j).place (cellMap (1 / 16) (c j).turn (q.1 - j, q.2))) _ (Λ, s) := hG
  rw [hG'.fderiv]
  simp [quarter]

/-- The Jacobian determinant of the band along a walk is positive on the band `|s| ≤ 1`. -/
theorem det_fderiv_chain_pos {c : ℤ → Cell} (hw : IsWalk c) {Λ s : ℝ} (hs : |s| ≤ 1) :
    0 < (fderiv ℝ (chain c) (Λ, s) (1, 0)).1 * (fderiv ℝ (chain c) (Λ, s) (0, 1)).2 -
      (fderiv ℝ (chain c) (Λ, s) (1, 0)).2 * (fderiv ℝ (chain c) (Λ, s) (0, 1)).1 := by
  have hΛ : |Λ - round Λ| < 3 / 4 := (abs_sub_round Λ).trans_lt (by norm_num)
  rw [fderiv_chain hw _ hΛ (by linarith), fderiv_chain hw _ hΛ (by linarith)]
  have hd := det_fderiv_cellMap_pos (l := 1 / 16) (by norm_num) (c (round Λ)).turn
    (τ := Λ - round Λ) hs
  have hn := dirX_sq_add_dirY_sq (c (round Λ)).n
  simp only [quarter]
  nlinarith [hd, hn]

/-! ### The heading angle -/

/-- The heading angle of the core of the `j`-th cell of a walk, in the variable `Λ` of the band
along the walk. -/
def cellAngle (c : ℤ → Cell) (j : ℤ) (Λ : ℝ) : ℝ :=
  (c j).n * (Real.pi / 2) + cellHeading (1 / 16) (c j).turn (Λ - j)

/-- The heading angle of the core of the band along a walk. -/
def heading (c : ℤ → Cell) (Λ : ℝ) : ℝ :=
  cellAngle c (round Λ) Λ

/-- The heading angles of two consecutive cells of a walk agree around their common door. -/
theorem cellAngle_succ {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) (Λ : ℝ)
    (h1 : (j : ℝ) + 1 / 4 ≤ Λ) (h2 : Λ ≤ j + 3 / 4) : cellAngle c (j + 1) Λ = cellAngle c j Λ := by
  obtain ⟨hn, -, -⟩ := hw j
  have e1 : cellHeading (1 / 16) (c j).turn (Λ - j) = (c j).turn.num * (Real.pi / 2) :=
    cellHeading_exit (by norm_num) _ (by linarith)
  have e2 : cellHeading (1 / 16) (c (j + 1)).turn (Λ - (j + 1 : ℤ)) = 0 :=
    cellHeading_entry (by norm_num) _ (by push_cast; linarith)
  unfold cellAngle
  rw [e1, e2, hn]
  push_cast
  ring

/-- Near the `j`-th cell of a walk the heading angle is that of this cell. -/
theorem heading_eq_cellAngle {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {Λ : ℝ}
    (h : |Λ - j| < 3 / 4) : heading c Λ = cellAngle c j Λ :=
  glue_round (f := cellAngle c) (ρ := id) (cellAngle_succ hw) j h

/-- The heading angle of the core of the band along a walk is smooth. -/
theorem contDiff_heading {c : ℤ → Cell} (hw : IsWalk c) : ContDiff ℝ ∞ (heading c) := by
  rw [contDiff_iff_contDiffAt]
  intro Λ
  have h : |Λ - round Λ| < 3 / 4 := (abs_sub_round Λ).trans_lt (by norm_num)
  have ho : IsOpen {x : ℝ | |x - round Λ| < 3 / 4} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : heading c =ᶠ[𝓝 Λ] cellAngle c (round Λ) := by
    filter_upwards [ho.mem_nhds h] with x hx
    exact heading_eq_cellAngle hw _ hx
  have hsm : ContDiff ℝ ∞ (cellAngle c (round Λ)) :=
    contDiff_const.add ((contDiff_cellHeading _ _).comp (contDiff_id.sub contDiff_const))
  exact hsm.contDiffAt.congr_of_eventuallyEq hev

/-- The velocity of the core of the band along a walk is a positive multiple of the unit vector
of the heading angle. -/
theorem fderiv_chain_core {c : ℤ → Cell} (hw : IsWalk c) (Λ : ℝ) :
    ∃ v : ℝ, 0 < v ∧ fderiv ℝ (chain c) (Λ, 0) (1, 0) =
      (v * Real.cos (heading c Λ), v * Real.sin (heading c Λ)) := by
  have hΛ : |Λ - round Λ| < 3 / 4 := (abs_sub_round Λ).trans_lt (by norm_num)
  obtain ⟨v, hv, hD⟩ := fderiv_cellMap_core (l := 1 / 16) (by norm_num) (c (round Λ)).turn
    (Λ - round Λ)
  refine ⟨v, hv, ?_⟩
  rw [fderiv_chain hw _ hΛ (by norm_num), hD, heading_eq_cellAngle hw _ hΛ]
  unfold cellAngle quarter
  rw [Real.cos_add, Real.sin_add, ← dirX_eq_cos, ← dirY_eq_sin]
  ext <;> simp <;> ring

end Skein.Curl
