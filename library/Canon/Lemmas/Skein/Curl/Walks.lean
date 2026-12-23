import Canon.Lemmas.Skein.Curl.Strip
import Canon.Lemmas.Skein.StripLoop

/-!
# The curl and its two smoothings

Three walks on the square grid and their strips in the standard cube, with the crossing of the
first at the grid point `(-1, 0)`:

* the curl `Skein.Curl.curl`: the walk goes east through `(-1, 0)`, once around the unit square
  below it, clockwise, north through `(-1, 0)`, and back down to the first axis.  Its strip
  passes over itself at `(-1, 0)`, the first passage above;
* the bump `Skein.Curl.bump`: the walk turns north at `(-1, 0)` and comes back down to the first
  axis in the same way.  It is the strand of the `0`-smoothing of the curl which runs from end to
  end;
* the detour `Skein.Curl.detour`: the walk turns south at `(-1, 0)`, goes once around the unit
  square, anticlockwise, comes back to `(-1, 0)` from the east and turns north.  It is the
  `∞`-smoothing of the curl.

The cube of half-side `3 / 32` about the point `(-1/2, 0, 0)`, with the coordinates
`Skein.Curl.crossChart`, is the cube of the crossing of the curl.

## Main statements

* `Skein.Curl.isCurlWalk_cellK`, `Skein.Curl.isCurlWalk_cellZ`, `Skein.Curl.isCurlWalk_cellD`:
  the three walks are walks through the nine squares.
* `Skein.Curl.cellK_vertex`, `Skein.Curl.cellZ_vertex`, `Skein.Curl.cellD_vertex`: the grid
  points visited twice.
* `Skein.Curl.curl_cross`: where the two passages of the curl lie over each other, the first is
  above the plane of the walk and the second below.
* `Skein.Curl.isStripOn_curl`, `Skein.Curl.isStripOn_bump`, `Skein.Curl.isStripOn_detour`: the
  three strips are embedded bands of the standard cube.
* `Skein.Curl.bump_diamond`: the bump misses the open square with the vertices `(-3/4, -1/4)`,
  `(1/4, -1/4)`, `(-1/4, 1/4)`, `(-1/4, -3/4)`, in which the closed band of the `0`-smoothing
  of the curl lies.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Curl

/-! ### The three walks -/

/-- The walk of the curl. -/
def cellK (j : ℤ) : Cell :=
  if j ≤ 1 then ⟨j - 2, 0, 0, Turn.straight⟩
  else if 10 ≤ j then ⟨j - 8, 0, -4, Turn.straight⟩
  else if j = 2 then ⟨0, 0, 0, Turn.right⟩
  else if j = 3 then ⟨0, -1, -1, Turn.right⟩
  else if j = 4 then ⟨-1, -1, -2, Turn.right⟩
  else if j = 5 then ⟨-1, 0, -3, Turn.straight⟩
  else if j = 6 then ⟨-1, 1, -3, Turn.right⟩
  else if j = 7 then ⟨0, 1, -4, Turn.straight⟩
  else if j = 8 then ⟨1, 1, -4, Turn.right⟩
  else ⟨1, 0, -5, Turn.left⟩

/-- The walk of the bump. -/
def cellZ (j : ℤ) : Cell :=
  if j ≤ 0 then ⟨j - 2, 0, 0, Turn.straight⟩
  else if 6 ≤ j then ⟨j - 4, 0, 0, Turn.straight⟩
  else if j = 1 then ⟨-1, 0, 0, Turn.left⟩
  else if j = 2 then ⟨-1, 1, 1, Turn.right⟩
  else if j = 3 then ⟨0, 1, 0, Turn.straight⟩
  else if j = 4 then ⟨1, 1, 0, Turn.right⟩
  else ⟨1, 0, -1, Turn.left⟩

/-- The walk of the detour. -/
def cellD (j : ℤ) : Cell :=
  if j ≤ 0 then ⟨j - 2, 0, 0, Turn.straight⟩
  else if 10 ≤ j then ⟨j - 8, 0, 0, Turn.straight⟩
  else if j = 1 then ⟨-1, 0, 0, Turn.right⟩
  else if j = 2 then ⟨-1, -1, -1, Turn.left⟩
  else if j = 3 then ⟨0, -1, 0, Turn.left⟩
  else if j = 4 then ⟨0, 0, 1, Turn.left⟩
  else if j = 5 then ⟨-1, 0, 2, Turn.right⟩
  else if j = 6 then ⟨-1, 1, 1, Turn.right⟩
  else if j = 7 then ⟨0, 1, 0, Turn.straight⟩
  else if j = 8 then ⟨1, 1, 0, Turn.right⟩
  else ⟨1, 0, -1, Turn.left⟩

/-- The cells of the curl on the way in. -/
theorem cellK_of_le {j : ℤ} (hj : j ≤ 1) : cellK j = ⟨j - 2, 0, 0, Turn.straight⟩ := by
  simp [cellK, hj]

/-- The cells of the curl on the way out. -/
theorem cellK_of_ge {j : ℤ} (hj : 10 ≤ j) : cellK j = ⟨j - 8, 0, -4, Turn.straight⟩ := by
  simp [cellK, hj, show ¬ j ≤ 1 by omega]

/-- The cells of the bump on the way in. -/
theorem cellZ_of_le {j : ℤ} (hj : j ≤ 0) : cellZ j = ⟨j - 2, 0, 0, Turn.straight⟩ := by
  simp [cellZ, hj]

/-- The cells of the bump on the way out. -/
theorem cellZ_of_ge {j : ℤ} (hj : 6 ≤ j) : cellZ j = ⟨j - 4, 0, 0, Turn.straight⟩ := by
  simp [cellZ, hj, show ¬ j ≤ 0 by omega]

/-- The cells of the detour on the way in. -/
theorem cellD_of_le {j : ℤ} (hj : j ≤ 0) : cellD j = ⟨j - 2, 0, 0, Turn.straight⟩ := by
  simp [cellD, hj]

/-- The cells of the detour on the way out. -/
theorem cellD_of_ge {j : ℤ} (hj : 10 ≤ j) : cellD j = ⟨j - 8, 0, 0, Turn.straight⟩ := by
  simp [cellD, hj, show ¬ j ≤ 0 by omega]

/-- The cells of the curl form a walk. -/
theorem isWalk_cellK : IsWalk cellK := by
  intro j
  rcases le_or_gt j 0 with h | h
  · rw [cellK_of_le (show j ≤ 1 by omega), cellK_of_le (show j + 1 ≤ 1 by omega)]
    simp [Turn.num, dirX, dirY]
    ring
  · rcases le_or_gt 10 j with h' | h'
    · rw [cellK_of_ge h', cellK_of_ge (show 10 ≤ j + 1 by omega)]
      simp [Turn.num, dirX, dirY]
      ring
    · interval_cases j <;> simp [cellK, dirX, dirY, Turn.num]
      norm_num

/-- The cells of the bump form a walk. -/
theorem isWalk_cellZ : IsWalk cellZ := by
  intro j
  rcases lt_or_ge j 0 with h | h
  · rw [cellZ_of_le (show j ≤ 0 by omega), cellZ_of_le (show j + 1 ≤ 0 by omega)]
    simp [Turn.num, dirX, dirY]
    ring
  · rcases le_or_gt 6 j with h' | h'
    · rw [cellZ_of_ge h', cellZ_of_ge (show 6 ≤ j + 1 by omega)]
      simp [Turn.num, dirX, dirY]
      ring
    · interval_cases j <;> simp [cellZ, dirX, dirY, Turn.num] <;> norm_num

/-- The cells of the detour form a walk. -/
theorem isWalk_cellD : IsWalk cellD := by
  intro j
  rcases lt_or_ge j 0 with h | h
  · rw [cellD_of_le (show j ≤ 0 by omega), cellD_of_le (show j + 1 ≤ 0 by omega)]
    simp [Turn.num, dirX, dirY]
    ring
  · rcases le_or_gt 10 j with h' | h'
    · rw [cellD_of_ge h', cellD_of_ge (show 10 ≤ j + 1 by omega)]
      simp [Turn.num, dirX, dirY]
      ring
    · interval_cases j <;> simp [cellD, dirX, dirY, Turn.num] <;> norm_num

/-- The walk of the curl visits the grid point `(-1, 0)` twice, with its cells `1` and `5`, and
every other grid point at most once. -/
theorem cellK_vertex {j j' : ℤ} (hx : (cellK j).gx = (cellK j').gx)
    (hy : (cellK j).gy = (cellK j').gy) : j = j' ∨ (j = 1 ∧ j' = 5) ∨ (j = 5 ∧ j' = 1) := by
  have gl : ∀ i : ℤ, i ≤ 0 → (cellK i).gx = i - 2 := fun i hi => by
    rw [cellK_of_le (by omega)]
  have gr : ∀ i : ℤ, 10 ≤ i → (cellK i).gx = i - 8 := fun i hi => by
    rw [cellK_of_ge hi]
  have gm : ∀ i : ℤ, 0 < i → i < 10 → -1 ≤ (cellK i).gx ∧ (cellK i).gx ≤ 1 := fun i h0 h1 => by
    interval_cases i <;> simp [cellK]
  rcases le_or_gt j 0 with h | h
  · rw [gl j h] at hx
    rcases le_or_gt j' 0 with h' | h'
    · rw [gl j' h'] at hx; omega
    · rcases le_or_gt 10 j' with h'' | h''
      · rw [gr j' h''] at hx; omega
      · have := gm j' h' h''; omega
  · rcases le_or_gt 10 j with h1 | h1
    · rw [gr j h1] at hx
      rcases le_or_gt j' 0 with h' | h'
      · rw [gl j' h'] at hx; omega
      · rcases le_or_gt 10 j' with h'' | h''
        · rw [gr j' h''] at hx; omega
        · have := gm j' h' h''; omega
    · rcases le_or_gt j' 0 with h' | h'
      · rw [gl j' h'] at hx; have := gm j h h1; omega
      · rcases le_or_gt 10 j' with h'' | h''
        · rw [gr j' h''] at hx; have := gm j h h1; omega
        · interval_cases j <;> interval_cases j' <;> simp [cellK] at hx hy ⊢

/-- The walk of the bump visits every grid point at most once. -/
theorem cellZ_vertex {j j' : ℤ} (hx : (cellZ j).gx = (cellZ j').gx)
    (hy : (cellZ j).gy = (cellZ j').gy) : j = j' := by
  have gl : ∀ i : ℤ, i ≤ 0 → (cellZ i).gx = i - 2 := fun i hi => by
    rw [cellZ_of_le hi]
  have gr : ∀ i : ℤ, 6 ≤ i → (cellZ i).gx = i - 4 := fun i hi => by
    rw [cellZ_of_ge hi]
  have gm : ∀ i : ℤ, 0 < i → i < 6 → -1 ≤ (cellZ i).gx ∧ (cellZ i).gx ≤ 1 := fun i h0 h1 => by
    interval_cases i <;> simp [cellZ]
  rcases le_or_gt j 0 with h | h
  · rw [gl j h] at hx
    rcases le_or_gt j' 0 with h' | h'
    · rw [gl j' h'] at hx; omega
    · rcases le_or_gt 6 j' with h'' | h''
      · rw [gr j' h''] at hx; omega
      · have := gm j' h' h''; omega
  · rcases le_or_gt 6 j with h1 | h1
    · rw [gr j h1] at hx
      rcases le_or_gt j' 0 with h' | h'
      · rw [gl j' h'] at hx; omega
      · rcases le_or_gt 6 j' with h'' | h''
        · rw [gr j' h''] at hx; omega
        · have := gm j' h' h''; omega
    · rcases le_or_gt j' 0 with h' | h'
      · rw [gl j' h'] at hx; have := gm j h h1; omega
      · rcases le_or_gt 6 j' with h'' | h''
        · rw [gr j' h''] at hx; have := gm j h h1; omega
        · interval_cases j <;> interval_cases j' <;> simp [cellZ] at hx hy ⊢

/-- The walk of the detour visits the grid point `(-1, 0)` twice, with its cells `1` and `5`,
and every other grid point at most once. -/
theorem cellD_vertex {j j' : ℤ} (hx : (cellD j).gx = (cellD j').gx)
    (hy : (cellD j).gy = (cellD j').gy) : j = j' ∨ (j = 1 ∧ j' = 5) ∨ (j = 5 ∧ j' = 1) := by
  have gl : ∀ i : ℤ, i ≤ 0 → (cellD i).gx = i - 2 := fun i hi => by
    rw [cellD_of_le hi]
  have gr : ∀ i : ℤ, 10 ≤ i → (cellD i).gx = i - 8 := fun i hi => by
    rw [cellD_of_ge hi]
  have gm : ∀ i : ℤ, 0 < i → i < 10 → -1 ≤ (cellD i).gx ∧ (cellD i).gx ≤ 1 := fun i h0 h1 => by
    interval_cases i <;> simp [cellD]
  rcases le_or_gt j 0 with h | h
  · rw [gl j h] at hx
    rcases le_or_gt j' 0 with h' | h'
    · rw [gl j' h'] at hx; omega
    · rcases le_or_gt 10 j' with h'' | h''
      · rw [gr j' h''] at hx; omega
      · have := gm j' h' h''; omega
  · rcases le_or_gt 10 j with h1 | h1
    · rw [gr j h1] at hx
      rcases le_or_gt j' 0 with h' | h'
      · rw [gl j' h'] at hx; omega
      · rcases le_or_gt 10 j' with h'' | h''
        · rw [gr j' h''] at hx; omega
        · have := gm j' h' h''; omega
    · rcases le_or_gt j' 0 with h' | h'
      · rw [gl j' h'] at hx; have := gm j h h1; omega
      · rcases le_or_gt 10 j' with h'' | h''
        · rw [gr j' h''] at hx; have := gm j h h1; omega
        · interval_cases j <;> interval_cases j' <;> simp [cellD] at hx hy ⊢

/-- The walk of the curl is a walk through the nine squares, with one full turn to the right. -/
theorem isCurlWalk_cellK : IsCurlWalk cellK 3 (-1) where
  walk := isWalk_cellK
  nonneg := by norm_num
  le := le_rfl
  left j hj := cellK_of_le (by omega)
  right j hj := by
    rw [cellK_of_ge (by omega)]
    simp
    ring
  mid j h0 h1 := by
    have h1' : j < 10 := by omega
    interval_cases j <;> simp [cellK]
  edge j j' h1 h2 h3 h4 := by
    rcases cellK_vertex h1 h2 with h | h | h <;> rcases cellK_vertex h3 h4 with h' | h' | h' <;>
      omega

/-- The walk of the bump is a walk through the nine squares. -/
theorem isCurlWalk_cellZ : IsCurlWalk cellZ 1 0 where
  walk := isWalk_cellZ
  nonneg := by norm_num
  le := by norm_num
  left j hj := cellZ_of_le hj
  right j hj := by
    rw [cellZ_of_ge (by omega)]
    simp
    ring
  mid j h0 h1 := by
    have h1' : j < 6 := by omega
    interval_cases j <;> simp [cellZ]
  edge j j' h1 h2 h3 h4 := by
    have := cellZ_vertex h1 h2
    have := cellZ_vertex h3 h4
    omega

/-- The walk of the detour is a walk through the nine squares. -/
theorem isCurlWalk_cellD : IsCurlWalk cellD 3 0 where
  walk := isWalk_cellD
  nonneg := by norm_num
  le := le_rfl
  left j hj := cellD_of_le hj
  right j hj := by
    rw [cellD_of_ge (by omega)]
    simp
    ring
  mid j h0 h1 := by
    have h1' : j < 10 := by omega
    interval_cases j <;> simp [cellD]
  edge j j' h1 h2 h3 h4 := by
    rcases cellD_vertex h1 h2 with h | h | h <;> rcases cellD_vertex h3 h4 with h' | h' | h' <;>
      omega


/-! ### The three strips -/

/-- The height function of the curl, in the parameter along its walk: a hill at the first
passage through the crossing, around the parameter `1`, and a dip at the second, around the
parameter `5`. -/
def curlHeight (Λ : ℝ) : ℝ :=
  hill (16 * (Λ - 1)) - hill (16 * (Λ - 5))

/-- The curl: the strip along the walk `cellK`, passing over itself at the grid point
`(-1, 0)`. -/
def curl : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  strip cellK 3 curlHeight

/-- The bump: the strip along the walk `cellZ`, in the plane `z = 0`. -/
def bump : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  strip cellZ 1 fun _ => 0

/-- The detour: the strip along the walk `cellD`, in the plane `z = 0`. -/
def detour : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  strip cellD 3 fun _ => 0

/-- The coordinates of the cube of half-side `3 / 32` about the crossing of the curl. -/
def crossChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(1 / 2), 0, 0] + (1 / 32 : ℝ) • p

/-- The coordinates of the cube about the crossing of the curl preserve the orientation. -/
theorem isOrientedBall_crossChart :
    IsOrientedBall (Manifold.Orientation.euclidean 3) crossChart :=
  StripSurgery.isOrientedBall_loopChart !₂[-(1 / 2), 0, 0] (by norm_num : (0 : ℝ) < 1 / 32)

/-- The cube about the crossing of the curl lies in the standard cube. -/
theorem crossChart_image_subset : crossChart '' standardBall ⊆ standardBall :=
  StripSurgery.loopChart_image_subset (a := !₂[-(1 / 2), 0, 0]) (l := 1 / 32) (by norm_num)
    (by norm_num) (by norm_num) (by simp; norm_num)

/-! ### The height of the curl -/

/-- The height function of the curl is smooth. -/
theorem contDiff_curlHeight : ContDiff ℝ ∞ curlHeight := by
  unfold curlHeight
  exact (contDiff_hill.comp (by fun_prop)).sub (contDiff_hill.comp (by fun_prop))

/-- The height function of the curl around the first passage through the crossing. -/
theorem curlHeight_near_one {Λ : ℝ} (h : |Λ - 1| ≤ 2) :
    curlHeight Λ = hill (16 * (Λ - 1)) := by
  have h' := abs_le.1 h
  unfold curlHeight
  rw [hill_of_one_le (x := 16 * (Λ - 5)), sub_zero]
  rw [le_abs]
  right
  linarith [h'.2]

/-- The height function of the curl around the second passage through the crossing. -/
theorem curlHeight_near_five {Λ : ℝ} (h : |Λ - 5| ≤ 2) :
    curlHeight Λ = -hill (16 * (Λ - 5)) := by
  have h' := abs_le.1 h
  unfold curlHeight
  rw [hill_of_one_le (x := 16 * (Λ - 1)), zero_sub]
  rw [le_abs]
  left
  linarith [h'.1]

/-- The height function of the curl vanishes on the way in. -/
theorem curlHeight_of_le {Λ : ℝ} (h : Λ ≤ 1 / 2) : curlHeight Λ = 0 := by
  unfold curlHeight
  rw [hill_of_one_le (x := 16 * (Λ - 1)), hill_of_one_le (x := 16 * (Λ - 5)), sub_zero]
  · rw [le_abs]
    right
    linarith
  · rw [le_abs]
    right
    linarith

/-- The height function of the curl vanishes on the way out. -/
theorem curlHeight_of_ge {Λ : ℝ} (h : 6 ≤ Λ) : curlHeight Λ = 0 := by
  unfold curlHeight
  rw [hill_of_one_le (x := 16 * (Λ - 1)), hill_of_one_le (x := 16 * (Λ - 5)), sub_zero]
  · rw [le_abs]
    left
    linarith
  · rw [le_abs]
    left
    linarith

/-- The height function of the curl is bounded by `1`. -/
theorem abs_curlHeight_le (Λ : ℝ) : |curlHeight Λ| ≤ 1 := by
  unfold curlHeight
  rw [abs_le]
  constructor <;>
    linarith [hill_nonneg (16 * (Λ - 1)), hill_le_one (16 * (Λ - 1)),
      hill_nonneg (16 * (Λ - 5)), hill_le_one (16 * (Λ - 5))]

/-! ### The passages through the grid point `(-1, 0)` -/

/-- The band of the curl along its first passage through the crossing. -/
theorem chain_cellK_one {Λ s : ℝ} (hr : round Λ = 1) (hs : |s| ≤ 1) :
    chain cellK (Λ, s) = (Λ - 2, s / 64) := by
  have e : chain cellK (Λ, s) = cellBand cellK (round Λ) (Λ, s) := rfl
  rw [e, hr, cellBand_apply cellK 1 (by linarith)]
  simp [cellK, Cell.place, quarter, dirX, dirY, cellMap]
  constructor <;> ring

/-- The band of the curl along its second passage through the crossing. -/
theorem chain_cellK_five {Λ s : ℝ} (hr : round Λ = 5) (hs : |s| ≤ 1) :
    chain cellK (Λ, s) = (-1 - s / 64, Λ - 5) := by
  have e : chain cellK (Λ, s) = cellBand cellK (round Λ) (Λ, s) := rfl
  rw [e, hr, cellBand_apply cellK 5 (by linarith)]
  simp [cellK, Cell.place, quarter, dirX, dirY, cellMap]
  ring

/-- Where the two passages of the curl through the crossing lie over each other, the first is
above the plane of the walk and the second below. -/
theorem curl_cross {t s t' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (hr : round (param 3 t) = 1) (hr' : round (param 3 t') = 5)
    (h0 : curl (t, s) 0 = curl (t', s') 0) (h1 : curl (t, s) 1 = curl (t', s') 1) :
    0 < curl (t, s) 2 ∧ curl (t', s') 2 < 0 := by
  have ht : |t| ≤ 5 / 4 := (abs_le_of_round (by rw [hr]; norm_num)
    (by rw [hr]; norm_num)).trans (by norm_num)
  have ht' : |t'| ≤ 5 / 4 := (abs_le_of_round (by rw [hr']; norm_num)
    (by rw [hr']; norm_num)).trans (by norm_num)
  have hch := strip_eq_imp_chain cellK 3 curlHeight ht ht' hs hs' h0 h1
  rw [chain_cellK_one hr hs, chain_cellK_five hr' hs'] at hch
  have e1 := (Prod.ext_iff.1 hch).1
  have e2 := (Prod.ext_iff.1 hch).2
  simp only at e1 e2
  have hs1 := abs_le.1 hs
  have hs2 := abs_le.1 hs'
  have a1 : |param 3 t - 1| ≤ 1 / 64 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |param 3 t' - 5| ≤ 1 / 64 := abs_le.2 ⟨by linarith, by linarith⟩
  have p1 : 0 < hill (16 * (param 3 t - 1)) := by
    rw [hill_pos_iff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  have p2 : 0 < hill (16 * (param 3 t' - 5)) := by
    rw [hill_pos_iff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  unfold curl
  rw [strip_apply_two, strip_apply_two, curlHeight_near_one (a1.trans (by norm_num)),
    curlHeight_near_five (a2.trans (by norm_num))]
  constructor
  · positivity
  · have := div_pos p2 (by norm_num : (0 : ℝ) < 32)
    rw [neg_div]
    linarith

/-- A right-turn cell lies below the second diagonal of its square. -/
theorem cellMap_right_add_neg (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    (cellMap (1 / 16) Turn.right (τ, s)).1 + (cellMap (1 / 16) Turn.right (τ, s)).2 < 0 := by
  have h0 : cellMap (1 / 16) Turn.right (τ, s) ∈ cellSet (1 / 16) Turn.right :=
    (mem_cellSet_iff (by norm_num) _ _).2 ⟨τ, s, hs, rfl⟩
  have h : |(cellMap (1 / 16) Turn.right (τ, s)).1 + (cellMap (1 / 16) Turn.right (τ, s)).2 +
      corner (1 / 16) ((cellMap (1 / 16) Turn.right (τ, s)).2 -
        (cellMap (1 / 16) Turn.right (τ, s)).1)| ≤ 1 / 16 / 2 := h0
  have h' := (abs_le.1 h).2
  have := le_corner (l := 1 / 16) (by norm_num)
    ((cellMap (1 / 16) Turn.right (τ, s)).2 - (cellMap (1 / 16) Turn.right (τ, s)).1)
  linarith

/-- The two passages of the detour through the grid point `(-1, 0)` are disjoint. -/
theorem chain_cellD_ne {Λ s Λ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) (hr : round Λ = 1)
    (hr' : round Λ' = 5) : chain cellD (Λ, s) ≠ chain cellD (Λ', s') := by
  have e : chain cellD (Λ, s) = cellBand cellD (round Λ) (Λ, s) := rfl
  have e' : chain cellD (Λ', s') = cellBand cellD (round Λ') (Λ', s') := rfl
  rw [e, e', hr, hr', cellBand_apply cellD 1 (by linarith), cellBand_apply cellD 5 (by linarith)]
  intro h
  have a := cellMap_right_add_neg (Λ - 1) hs
  have b := cellMap_right_add_neg (Λ' - 5) hs'
  simp [cellD, Cell.place, quarter, dirX, dirY] at h
  linarith [h.1, h.2]

/-! ### The three strips are embedded bands -/

/-- The curl is an embedded band of the standard cube. -/
theorem isStripOn_curl (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.IsStripOn 1 curl ℓ := by
  refine isCurlWalk_cellK.isStripOn contDiff_curlHeight (fun Λ h => curlHeight_of_le h)
    (fun Λ h => curlHeight_of_ge (by push_cast at h; linarith)) abs_curlHeight_le ?_ ℓ
  intro t s t' s' hs hs' hne hx hy heq
  have heq' : curl (t, s) = curl (t', s') := heq
  rcases cellK_vertex hx hy with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact hne h
  · have := curl_cross hs hs' h h' (by rw [heq']) (by rw [heq'])
    rw [heq'] at this
    linarith [this.1, this.2]
  · have := curl_cross hs' hs h' h (by rw [heq']) (by rw [heq'])
    rw [heq'] at this
    linarith [this.1, this.2]

/-- The bump is an embedded band of the standard cube. -/
theorem isStripOn_bump (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.IsStripOn 1 bump ℓ := by
  refine isCurlWalk_cellZ.isStripOn contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => by simp) ?_ ℓ
  intro t s t' s' _ _ hne hx hy _
  exact hne (cellZ_vertex hx hy)

/-- The detour is an embedded band of the standard cube. -/
theorem isStripOn_detour (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.IsStripOn 1 detour ℓ := by
  refine isCurlWalk_cellD.isStripOn contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => by simp) ?_ ℓ
  intro t s t' s' hs hs' hne hx hy heq
  have key : ∀ {t s t' s' : ℝ}, |s| ≤ 1 → |s'| ≤ 1 → round (param 3 t) = 1 →
      round (param 3 t') = 5 →
      strip cellD 3 (fun _ => 0) (t, s) = strip cellD 3 (fun _ => 0) (t', s') → False := by
    intro t s t' s' hs hs' hr hr' heq
    have ht : |t| ≤ 5 / 4 := (abs_le_of_round (by rw [hr]; norm_num)
      (by rw [hr]; norm_num)).trans (by norm_num)
    have ht' : |t'| ≤ 5 / 4 := (abs_le_of_round (by rw [hr']; norm_num)
      (by rw [hr']; norm_num)).trans (by norm_num)
    exact chain_cellD_ne hs hs' hr hr'
      (strip_eq_imp_chain cellD 3 _ ht ht' hs hs' (by rw [heq]) (by rw [heq]))
  rcases cellD_vertex hx hy with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact hne h
  · exact key hs hs' h h' heq
  · exact key hs' hs h' h heq.symm

/-! ### The bump misses the square of the loop -/

/-- A left-turn cell lies above the first diagonal of its square. -/
theorem cellMap_left_sub_pos (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    0 < (cellMap (1 / 16) Turn.left (τ, s)).2 - (cellMap (1 / 16) Turn.left (τ, s)).1 := by
  have h0 : cellMap (1 / 16) Turn.left (τ, s) ∈ cellSet (1 / 16) Turn.left :=
    (mem_cellSet_iff (by norm_num) _ _).2 ⟨τ, s, hs, rfl⟩
  have h : |(cellMap (1 / 16) Turn.left (τ, s)).2 - (cellMap (1 / 16) Turn.left (τ, s)).1 -
      corner (1 / 16) ((cellMap (1 / 16) Turn.left (τ, s)).1 +
        (cellMap (1 / 16) Turn.left (τ, s)).2)| ≤ 1 / 16 / 2 := h0
  have h' := (abs_le.1 h).1
  have := le_corner (l := 1 / 16) (by norm_num)
    ((cellMap (1 / 16) Turn.left (τ, s)).1 + (cellMap (1 / 16) Turn.left (τ, s)).2)
  linarith

/-- The band along the walk of the bump misses the open square with the vertices `(-3/2, -1/2)`,
`(1/2, -1/2)`, `(-1/2, 1/2)` and `(-1/2, -3/2)`. -/
theorem chain_cellZ_diamond (Λ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    1 ≤ |(chain cellZ (Λ, s)).1 + 1 / 2| + |(chain cellZ (Λ, s)).2 + 1 / 2| := by
  have hr := sub_round_mem Λ
  have hΛ : |Λ - round Λ| ≤ 1 / 2 := abs_le.2 ⟨hr.1, hr.2.le⟩
  obtain ⟨hx, hy⟩ := chain_mem_closedSquare isWalk_cellZ (round Λ) hΛ hs
  rw [abs_le] at hx hy
  have ax := abs_nonneg ((chain cellZ (Λ, s)).1 + 1 / 2)
  have ay := abs_nonneg ((chain cellZ (Λ, s)).2 + 1 / 2)
  have lx := le_abs_self ((chain cellZ (Λ, s)).1 + 1 / 2)
  have ly := le_abs_self ((chain cellZ (Λ, s)).2 + 1 / 2)
  have nx := neg_abs_le ((chain cellZ (Λ, s)).1 + 1 / 2)
  rcases le_or_gt (round Λ) 0 with h | h
  · rw [cellZ_of_le h] at hx
    have h' : ((round Λ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast at hx
    linarith [hx.2]
  rcases le_or_gt 6 (round Λ) with h6 | h6
  · rw [cellZ_of_ge h6] at hx
    have h' : (6 : ℝ) ≤ ((round Λ : ℤ) : ℝ) := by exact_mod_cast h6
    push_cast at hx
    linarith [hx.1]
  have hj : round Λ = 1 ∨ round Λ = 2 ∨ round Λ = 3 ∨ round Λ = 4 ∨ round Λ = 5 := by omega
  rcases hj with hj | hj | hj | hj | hj
  · have e : chain cellZ (Λ, s) = cellBand cellZ (round Λ) (Λ, s) := rfl
    have hpos := cellMap_left_sub_pos (Λ - 1) hs
    rw [hj] at hx hy
    have e1 : (chain cellZ (Λ, s)).1 = -1 + (cellMap (1 / 16) Turn.left (Λ - 1, s)).1 := by
      rw [e, hj, cellBand_apply cellZ 1 (by linarith)]
      simp [cellZ, Cell.place, quarter, dirX, dirY]
    have e2 : (chain cellZ (Λ, s)).2 = (cellMap (1 / 16) Turn.left (Λ - 1, s)).2 := by
      rw [e, hj, cellBand_apply cellZ 1 (by linarith)]
      simp [cellZ, Cell.place, quarter, dirX, dirY]
    have gx : ((cellZ 1).gx : ℝ) = -1 := by simp [cellZ]
    have gy : ((cellZ 1).gy : ℝ) = 0 := by simp [cellZ]
    rw [gx] at hx
    rw [gy] at hy
    linarith [hx.2, hy.1]
  · rw [hj] at hy
    have gy : ((cellZ 2).gy : ℝ) = 1 := by simp [cellZ]
    rw [gy] at hy
    linarith [hy.1]
  · rw [hj] at hy
    have gy : ((cellZ 3).gy : ℝ) = 1 := by simp [cellZ]
    rw [gy] at hy
    linarith [hy.1]
  · rw [hj] at hy
    have gy : ((cellZ 4).gy : ℝ) = 1 := by simp [cellZ]
    rw [gy] at hy
    linarith [hy.1]
  · rw [hj] at hx
    have gx : ((cellZ 5).gx : ℝ) = 1 := by simp [cellZ]
    rw [gx] at hx
    linarith [hx.1]

/-- The band of the bump misses the open square with the vertices `(-3/4, -1/4)`, `(1/4, -1/4)`,
`(-1/4, 1/4)` and `(-1/4, -3/4)`. -/
theorem bump_diamond (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    1 / 2 ≤ |bump (t, s) 0 + 1 / 4| + |bump (t, s) 1 + 1 / 4| := by
  by_cases h : |t| ≤ 5 / 4
  · unfold bump
    rw [strip_mid cellZ 1 _ h (by linarith)]
    have key := chain_cellZ_diamond (param 1 t) hs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (chain cellZ (param 1 t, s)).1 / 2 + 1 / 4 =
        ((chain cellZ (param 1 t, s)).1 + 1 / 2) / 2 := by ring
    have e2 : (chain cellZ (param 1 t, s)).2 / 2 + 1 / 4 =
        ((chain cellZ (param 1 t, s)).2 + 1 / 2) / 2 := by ring
    rw [e1, e2, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [not_le] at h
    have h0 : bump (t, s) 0 = t := by
      rcases lt_abs.1 h with h' | h'
      · exact isCurlWalk_cellZ.strip_zero_of_ge _ (by linarith) s
      · exact isCurlWalk_cellZ.strip_zero_of_le _ (by linarith) s
    rw [h0]
    have a1 : 1 ≤ |t + 1 / 4| := by
      rcases lt_abs.1 h with h' | h'
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    linarith [abs_nonneg (bump (t, s) 1 + 1 / 4)]

/-- The subset swept out by the bump misses the open square with the vertices `(-3/4, -1/4)`,
`(1/4, -1/4)`, `(-1/4, 1/4)` and `(-1/4, -3/4)`. -/
theorem le_of_mem_stripSet_bump (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ StripSurgery.stripSet bump ℓ) :
    1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4| := by
  rcases hp with ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩ | hp
  · exact bump_diamond t (abs_le.2 hs)
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

end Skein.Curl
