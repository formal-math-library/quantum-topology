import Canon.Lemmas.Skein.Curl.Walks
import Canon.Lemmas.Skein.Curl.Loop
import Canon.Lemmas.Skein.Curl.LoopCells

/-!
# The curl and its two smoothings as subsets of the standard cube

The strips `Skein.Curl.curl`, `Skein.Curl.bump` and `Skein.Curl.detour` along the three walks of
`Canon.Lemmas.Skein.Curl.Walks` are compared as subsets of the standard cube.  In the cube
`Skein.Curl.crossChart '' standardBall` of half-side `3 / 32` about the crossing of the curl they
are the standard crossing, its `0`-smoothing (the bump together with the rounded square loop
`Skein.Curl.curlLoop 0` below the crossing) and its `∞`-smoothing (the detour); outside this cube
the three agree.

The subset swept out by a strip along a walk is the union of the two narrowing ends of the flat
strip and of the parts over the cells of the walk (`Skein.Curl.IsCurlWalk.mem_image_strip_iff`);
over a cell above which the height function vanishes, this part is the band of the cell, in the
plane `z = 0` (`Skein.Curl.cellLift_eq_flatLift`).  The cells of the three walks at the grid
points other than `(-1, 0)` have the same bands, some of them run through in the opposite
direction (`Skein.Curl.Cell.band_left_eq_right`).  In the unit square about `(-1, 0)` the three
pictures are `Skein.Curl.crossSquare`, `Skein.Curl.zeroSquare` and `Skein.Curl.inftySquare`; they
agree outside the cube of the crossing, because there a band around a rounded corner is the union
of the bands around its two straight legs (`Skein.Curl.axes_iff_zero`,
`Skein.Curl.axes_iff_infty`).

## Main statements

* `Skein.Curl.curl_inter`, `Skein.Curl.bump_inter`, `Skein.Curl.detour_inter`: the three pictures
  in the cube of the crossing.
* `Skein.Curl.curl_diff_eq_bump_diff`, `Skein.Curl.curl_diff_eq_detour_diff`: the three pictures
  agree outside the cube of the crossing.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.Curl

/-! ### Two bands along the axes and the rounded corners -/

/-- The distance between `|v - u|` and `|u + v|` is twice the smaller of `|u|` and `|v|`. -/
theorem abs_abs_sub_sub_abs_add (u v : ℝ) : |(|v - u|) - (|u + v|)| = 2 * min (|u|) (|v|) := by
  rcases le_total (|u|) (|v|) with h | h
  · rw [min_eq_left h]
    rcases abs_cases u with h1 | h1 <;> rcases abs_cases v with h2 | h2 <;>
      rcases abs_cases (v - u) with h3 | h3 <;> rcases abs_cases (u + v) with h4 | h4 <;>
      rcases abs_cases ((|v - u|) - (|u + v|)) with h5 | h5 <;> linarith
  · rw [min_eq_right h]
    rcases abs_cases u with h1 | h1 <;> rcases abs_cases v with h2 | h2 <;>
      rcases abs_cases (v - u) with h3 | h3 <;> rcases abs_cases (u + v) with h4 | h4 <;>
      rcases abs_cases ((|v - u|) - (|u + v|)) with h5 | h5 <;> linarith

/-- Outside the square `|u| ≤ 3`, `|v| ≤ 3` the band of half-width `1/2` around the rounded
corners `|v - u| = smoothAbs (u + v)` is the union of the bands of half-width `1/4` around the
two axes. -/
theorem axes_iff_zero {u v : ℝ} (h : ¬(|u| ≤ 3 ∧ |v| ≤ 3)) :
    (|v| ≤ 1 / 4 ∨ |u| ≤ 1 / 4) ↔ |(|v - u|) - smoothAbs (u + v)| ≤ 1 / 2 := by
  rcases le_or_gt (3 / 2) |u + v| with h1 | h1
  · rw [smoothAbs_eq_abs_of_le h1, abs_abs_sub_sub_abs_add]
    constructor
    · rintro (h2 | h2)
      · linarith [min_le_right (|u|) (|v|)]
      · linarith [min_le_left (|u|) (|v|)]
    · intro h2
      rcases min_le_iff.1 (by linarith : min (|u|) (|v|) ≤ 1 / 4) with h3 | h3
      · exact Or.inr h3
      · exact Or.inl h3
  · have a1 := abs_add_le (u + v) (-v)
    have a2 := abs_add_le (u + v) (-u)
    rw [show u + v + -v = u by ring, abs_neg] at a1
    rw [show u + v + -u = v by ring, abs_neg] at a2
    have h3 : 3 < |u| ∨ 3 < |v| := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact h hcon
    constructor
    · rintro (h2 | h2) <;> exfalso <;> rcases h3 with h3 | h3 <;> linarith
    · intro h2
      exfalso
      have b1 := smoothAbs_le (u + v)
      have b2 := (abs_le.1 h2).2
      have b3 : 2 * |u| ≤ |v - u| + |u + v| := by
        have := abs_add_le (u + v) (-(v - u))
        rw [show u + v + -(v - u) = 2 * u by ring, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      have b4 : 2 * |v| ≤ |v - u| + |u + v| := by
        have := abs_add_le (u + v) (v - u)
        rw [show u + v + (v - u) = 2 * v by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      rcases h3 with h3 | h3 <;> linarith

/-- Outside the square `|u| ≤ 3`, `|v| ≤ 3` the band of half-width `1/2` around the rounded
corners `|u + v| = smoothAbs (v - u)` is the union of the bands of half-width `1/4` around the
two axes. -/
theorem axes_iff_infty {u v : ℝ} (h : ¬(|u| ≤ 3 ∧ |v| ≤ 3)) :
    (|v| ≤ 1 / 4 ∨ |u| ≤ 1 / 4) ↔ |(|u + v|) - smoothAbs (v - u)| ≤ 1 / 2 := by
  have h' : ¬(|(-v)| ≤ 3 ∧ |u| ≤ 3) := by
    rw [abs_neg]
    exact fun hc => h ⟨hc.2, hc.1⟩
  have key := axes_iff_zero h'
  rw [abs_neg, show u - -v = u + v by ring, show -v + u = -(v - u) by ring, smoothAbs_neg] at key
  rw [← key]
  exact or_comm

/-- The two bands of half-width `w` around the graphs of `C` and `-C`, for `w < C`, form the
band around the graph of `C` in the absolute value of the variable. -/
theorem abs_sub_or_abs_add_iff {d C w : ℝ} (hC : w < C) :
    (|d - C| ≤ w ∨ |d + C| ≤ w) ↔ |(|d|) - C| ≤ w := by
  rcases abs_cases d with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    constructor
    · rintro (h | h)
      · exact h
      · have := (abs_le.1 h).2
        exfalso
        linarith [(abs_le.1 h).1]
    · exact fun h => Or.inl h
  · rw [h1]
    constructor
    · rintro (h | h)
      · exfalso
        linarith [(abs_le.1 h).1, (abs_le.1 h).2]
      · rw [show -d - C = -(d + C) by ring, abs_neg]
        exact h
    · intro h
      rw [show -d - C = -(d + C) by ring, abs_neg] at h
      exact Or.inr h

/-- The rounded corner at scale `1 / 16`. -/
theorem corner_sixteenth (U : ℝ) : corner (1 / 16) U = smoothAbs (16 * U) / 16 := by
  unfold corner
  rw [show U / (1 / 16) = 16 * U by ring]
  ring

/-! ### The bands of cells -/

/-- Quarter turns depend on the number of quarter turns modulo `4` only. -/
theorem quarter_congr {n n' : ℤ} (h : n % 4 = n' % 4) : quarter n = quarter n' := by
  funext p
  simp [quarter, dirX, dirY, h]

/-- The band of a cell depends on its heading modulo full turns only. -/
theorem Cell.band_congr {c c' : Cell} (hx : c.gx = c'.gx) (hy : c.gy = c'.gy)
    (hn : c.n % 4 = c'.n % 4) (ht : c.turn = c'.turn) : c.band = c'.band := by
  unfold Cell.band
  rw [hx, hy, ht, quarter_congr (n := -c.n) (n' := -c'.n) (by omega)]

/-- The band of a left-turn cell is the band of the right-turn cell through which the walk
runs in the opposite direction. -/
theorem Cell.band_left_eq_right {c c' : Cell} (hx : c.gx = c'.gx) (hy : c.gy = c'.gy)
    (ht : c.turn = Turn.left) (ht' : c'.turn = Turn.right) (hn : (c'.n - c.n) % 4 = 3) :
    c.band = c'.band := by
  unfold Cell.band
  rw [hx, hy, ht, ht', quarter_congr (n := -c'.n) (n' := 1 + -c.n) (by omega)]
  ext p
  simp only [mem_ofPred_eq, quarter_add]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  generalize quarter (-c.n) (p.1 - c'.gx, p.2 - c'.gy) = q
  simp only [cellSet, mem_ofPred_eq, quarter, dir_one.1, dir_one.2]
  rw [show (0 * q.1 - 1 * q.2 + (1 * q.1 + 0 * q.2)) = -(q.2 - q.1) by ring,
    show (1 * q.1 + 0 * q.2 - (0 * q.1 - 1 * q.2)) = q.1 + q.2 by ring,
    show -(q.2 - q.1) + corner (1 / 16) (q.1 + q.2) = -(q.2 - q.1 - corner (1 / 16) (q.1 + q.2))
      by ring, abs_neg]

/-- The band of a cell lies in the closed unit square about its grid point. -/
theorem Cell.band_subset (c : Cell) {P : ℝ × ℝ} (h : P ∈ c.band) :
    |P.1 - c.gx| ≤ 1 / 2 ∧ |P.2 - c.gy| ≤ 1 / 2 :=
  ⟨h.1, h.2.1⟩

/-! ### The cube of the crossing -/

/-- The coordinates in the cube of the crossing of a point of a subset of the cube. -/
theorem mem_image_crossChart (S : Set (EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3)) : p ∈ crossChart '' S ↔
      (!₂[32 * p 0 + 16, 32 * p 1, 32 * p 2] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
  have e1 : crossChart !₂[32 * p 0 + 16, 32 * p 1, 32 * p 2] = p := by
    ext k
    fin_cases k
    · simp [crossChart]
      ring
    · simp [crossChart]
    · simp [crossChart]
  have e2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      (!₂[32 * crossChart x 0 + 16, 32 * crossChart x 1, 32 * crossChart x 2] :
        EuclideanSpace ℝ (Fin 3)) = x := by
    intro x
    ext k
    fin_cases k
    · simp [crossChart]
      ring
    · simp [crossChart]
    · simp [crossChart]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [e2]
  · intro h
    exact ⟨_, h, e1⟩

/-- The cube of the crossing. -/
theorem mem_crossChart_ball (p : EuclideanSpace ℝ (Fin 3)) : p ∈ crossChart '' standardBall ↔
    |32 * p 0 + 16| ≤ 3 ∧ |32 * p 1| ≤ 3 ∧ |32 * p 2| ≤ 3 := by
  rw [mem_image_crossChart]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    exacts [h0, h1, h2]

/-- The crossing in the square of the crossing: the band along the first axis, lifted over the
band along the second axis, which is pushed down. -/
def crossSquare : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (|32 * p 0 + 16| ≤ 8 ∧ |32 * p 1| ≤ 1 / 4 ∧ 32 * p 2 = hill (32 * p 0 + 16)) ∨
    (|32 * p 1| ≤ 8 ∧ |32 * p 0 + 16| ≤ 1 / 4 ∧ 32 * p 2 = -hill (32 * p 1))}

/-- The `0`-smoothing in the square of the crossing. -/
def zeroSquare : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |32 * p 0 + 16| ≤ 8 ∧ |32 * p 1| ≤ 8 ∧
    |(|32 * p 1 - (32 * p 0 + 16)|) - smoothAbs (32 * p 0 + 16 + 32 * p 1)| ≤ 1 / 2}

/-- The `∞`-smoothing in the square of the crossing. -/
def inftySquare : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |32 * p 0 + 16| ≤ 8 ∧ |32 * p 1| ≤ 8 ∧
    |(|32 * p 0 + 16 + 32 * p 1|) - smoothAbs (32 * p 1 - (32 * p 0 + 16))| ≤ 1 / 2}

/-- In the cube of the crossing the crossing is the standard crossing. -/
theorem crossSquare_inter :
    crossSquare ∩ crossChart '' standardBall = crossChart '' (crossingTangle ∩ standardBall) := by
  ext p
  rw [mem_inter_iff, mem_crossChart_ball, mem_image_crossChart, mem_inter_iff,
    ← mem_image_crossChart standardBall, mem_crossChart_ball]
  refine and_congr_left fun hQ => ?_
  simp only [crossSquare, crossingTangle, mem_ofPred_eq, mem_union]
  have e0 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 0 = a := fun _ _ _ => rfl
  have e1 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 1 = b := fun _ _ _ => rfl
  have e2 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 2 = d := fun _ _ _ => rfl
  simp only [e0, e1, e2]
  constructor
  · rintro (⟨-, h2, h3⟩ | ⟨-, h2, h3⟩)
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inr ⟨h2, h3⟩
  · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
    · exact Or.inl ⟨hQ.1.trans (by norm_num), h2, h3⟩
    · exact Or.inr ⟨hQ.2.1.trans (by norm_num), h2, h3⟩

/-- In the cube of the crossing the `0`-smoothing is the standard `0`-smoothing. -/
theorem zeroSquare_inter :
    zeroSquare ∩ crossChart '' standardBall = crossChart '' (zeroSmoothing ∩ standardBall) := by
  ext p
  rw [mem_inter_iff, mem_crossChart_ball, mem_image_crossChart, mem_inter_iff,
    ← mem_image_crossChart standardBall, mem_crossChart_ball]
  refine and_congr_left fun hQ => ?_
  simp only [zeroSquare, zeroSmoothing, mem_ofPred_eq]
  have e0 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 0 = a := fun _ _ _ => rfl
  have e1 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 1 = b := fun _ _ _ => rfl
  have e2 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 2 = d := fun _ _ _ => rfl
  simp only [e0, e1, e2]
  constructor
  · rintro ⟨h1, -, -, h4⟩
    exact ⟨by rw [h1, mul_zero], h4⟩
  · rintro ⟨h1, h4⟩
    exact ⟨by linarith, hQ.1.trans (by norm_num), hQ.2.1.trans (by norm_num), h4⟩

/-- In the cube of the crossing the `∞`-smoothing is the standard `∞`-smoothing. -/
theorem inftySquare_inter :
    inftySquare ∩ crossChart '' standardBall = crossChart '' (inftySmoothing ∩ standardBall) := by
  ext p
  rw [mem_inter_iff, mem_crossChart_ball, mem_image_crossChart, mem_inter_iff,
    ← mem_image_crossChart standardBall, mem_crossChart_ball]
  refine and_congr_left fun hQ => ?_
  simp only [inftySquare, inftySmoothing, mem_ofPred_eq]
  have e0 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 0 = a := fun _ _ _ => rfl
  have e1 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 1 = b := fun _ _ _ => rfl
  have e2 : ∀ a b d : ℝ, (![a, b, d] : Fin 3 → ℝ) 2 = d := fun _ _ _ => rfl
  simp only [e0, e1, e2]
  constructor
  · rintro ⟨h1, -, -, h4⟩
    exact ⟨by rw [h1, mul_zero], h4⟩
  · rintro ⟨h1, h4⟩
    exact ⟨by linarith, hQ.1.trans (by norm_num), hQ.2.1.trans (by norm_num), h4⟩

/-- A point of the crossing in the square of the crossing which is not in the cube of the
crossing lies in the plane `z = 0`, on one of the two bands along the axes. -/
theorem mem_crossSquare_diff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ crossSquare \ crossChart '' standardBall ↔ p 2 = 0 ∧ |32 * p 0 + 16| ≤ 8 ∧
      |32 * p 1| ≤ 8 ∧ ¬(|32 * p 0 + 16| ≤ 3 ∧ |32 * p 1| ≤ 3) ∧
      (|32 * p 1| ≤ 1 / 4 ∨ |32 * p 0 + 16| ≤ 1 / 4) := by
  rw [Set.mem_sdiff, mem_crossChart_ball]
  simp only [crossSquare, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, hQ⟩
    · have hu : 3 < |32 * p 0 + 16| := by
        by_contra hcon
        refine hQ ⟨not_lt.1 hcon, h2.trans (by norm_num), ?_⟩
        rw [h3, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (32 * p 0 + 16)]
      have hz : hill (32 * p 0 + 16) = 0 := hill_eq_zero_iff.2 (by linarith)
      rw [hz] at h3
      exact ⟨by linarith, h1, h2.trans (by norm_num), fun hc => by linarith [hc.1], Or.inl h2⟩
    · have hv : 3 < |32 * p 1| := by
        by_contra hcon
        refine hQ ⟨h2.trans (by norm_num), not_lt.1 hcon, ?_⟩
        rw [h3, abs_neg, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (32 * p 1)]
      have hz : hill (32 * p 1) = 0 := hill_eq_zero_iff.2 (by linarith)
      rw [hz] at h3
      exact ⟨by linarith, h2.trans (by norm_num), h1, fun hc => by linarith [hc.2], Or.inr h2⟩
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · have hu : 3 < |32 * p 0 + 16| := by
        by_contra hcon
        exact h4 ⟨not_lt.1 hcon, h5.trans (by norm_num)⟩
      have hz : hill (32 * p 0 + 16) = 0 := hill_eq_zero_iff.2 (by linarith)
      exact ⟨Or.inl ⟨h2, h5, by rw [hz, h1, mul_zero]⟩, fun hc => by linarith [hc.1]⟩
    · have hv : 3 < |32 * p 1| := by
        by_contra hcon
        exact h4 ⟨h5.trans (by norm_num), not_lt.1 hcon⟩
      have hz : hill (32 * p 1) = 0 := hill_eq_zero_iff.2 (by linarith)
      exact ⟨Or.inr ⟨h3, h5, by rw [hz, h1, mul_zero, neg_zero]⟩, fun hc => by linarith [hc.2.1]⟩

/-- Outside the cube of the crossing the crossing and the `0`-smoothing agree in the square of
the crossing. -/
theorem crossSquare_diff_eq_zeroSquare_diff :
    crossSquare \ crossChart '' standardBall = zeroSquare \ crossChart '' standardBall := by
  ext p
  rw [mem_crossSquare_diff, Set.mem_sdiff, mem_crossChart_ball]
  simp only [zeroSquare, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, h3, (axes_iff_zero h4).1 h5⟩, fun hc => h4 ⟨hc.1, hc.2.1⟩⟩
  · rintro ⟨⟨h1, h2, h3, h5⟩, hQ⟩
    have h4 : ¬(|32 * p 0 + 16| ≤ 3 ∧ |32 * p 1| ≤ 3) := fun hc =>
      hQ ⟨hc.1, hc.2, by rw [h1, mul_zero, abs_zero]; norm_num⟩
    exact ⟨h1, h2, h3, h4, (axes_iff_zero h4).2 h5⟩

/-- Outside the cube of the crossing the crossing and the `∞`-smoothing agree in the square of
the crossing. -/
theorem crossSquare_diff_eq_inftySquare_diff :
    crossSquare \ crossChart '' standardBall = inftySquare \ crossChart '' standardBall := by
  ext p
  rw [mem_crossSquare_diff, Set.mem_sdiff, mem_crossChart_ball]
  simp only [inftySquare, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, h3, (axes_iff_infty h4).1 h5⟩, fun hc => h4 ⟨hc.1, hc.2.1⟩⟩
  · rintro ⟨⟨h1, h2, h3, h5⟩, hQ⟩
    have h4 : ¬(|32 * p 0 + 16| ≤ 3 ∧ |32 * p 1| ≤ 3) := fun hc =>
      hQ ⟨hc.1, hc.2, by rw [h1, mul_zero, abs_zero]; norm_num⟩
    exact ⟨h1, h2, h3, h4, (axes_iff_infty h4).2 h5⟩

/-- The `0`-smoothing in the square of the crossing, in the coordinates of the grid. -/
theorem mem_zeroSquare_iff (p : EuclideanSpace ℝ (Fin 3)) : p ∈ zeroSquare ↔
    p 2 = 0 ∧ |2 * p 0 + 1| ≤ 1 / 2 ∧ |2 * p 1| ≤ 1 / 2 ∧
      |(|2 * p 1 - (2 * p 0 + 1)|) - corner (1 / 16) (2 * p 0 + 1 + 2 * p 1)| ≤ 1 / 32 := by
  have h16 : ∀ x c : ℝ, |16 * x| ≤ 16 * c ↔ |x| ≤ c := fun x c => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    constructor <;> intro h <;> linarith
  have e1 : 32 * p 0 + 16 = 16 * (2 * p 0 + 1) := by ring
  have e2 : 32 * p 1 = 16 * (2 * p 1) := by ring
  have e3 : smoothAbs (16 * (2 * p 0 + 1) + 16 * (2 * p 1)) =
      16 * corner (1 / 16) (2 * p 0 + 1 + 2 * p 1) := by
    rw [corner_sixteenth, ← mul_add]
    ring
  simp only [zeroSquare, mem_ofPred_eq]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · rw [e1, show (8 : ℝ) = 16 * (1 / 2) by norm_num, h16]
  · rw [e2, show (8 : ℝ) = 16 * (1 / 2) by norm_num, h16]
  · rw [e1, e2, e3, ← mul_sub, abs_mul 16 (2 * p 1 - (2 * p 0 + 1)),
      abs_of_pos (by norm_num : (0 : ℝ) < 16), ← mul_sub,
      show (1 / 2 : ℝ) = 16 * (1 / 32) by norm_num, h16]

/-- The `∞`-smoothing in the square of the crossing, in the coordinates of the grid. -/
theorem mem_inftySquare_iff (p : EuclideanSpace ℝ (Fin 3)) : p ∈ inftySquare ↔
    p 2 = 0 ∧ |2 * p 0 + 1| ≤ 1 / 2 ∧ |2 * p 1| ≤ 1 / 2 ∧
      |(|2 * p 0 + 1 + 2 * p 1|) - corner (1 / 16) (2 * p 1 - (2 * p 0 + 1))| ≤ 1 / 32 := by
  have h16 : ∀ x c : ℝ, |16 * x| ≤ 16 * c ↔ |x| ≤ c := fun x c => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    constructor <;> intro h <;> linarith
  have e1 : 32 * p 0 + 16 = 16 * (2 * p 0 + 1) := by ring
  have e2 : 32 * p 1 = 16 * (2 * p 1) := by ring
  have e3 : smoothAbs (16 * (2 * p 1) - 16 * (2 * p 0 + 1)) =
      16 * corner (1 / 16) (2 * p 1 - (2 * p 0 + 1)) := by
    rw [corner_sixteenth, ← mul_sub]
    ring
  simp only [inftySquare, mem_ofPred_eq]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · rw [e1, show (8 : ℝ) = 16 * (1 / 2) by norm_num, h16]
  · rw [e2, show (8 : ℝ) = 16 * (1 / 2) by norm_num, h16]
  · rw [e1, e2, e3, ← mul_add, abs_mul 16 (2 * p 0 + 1 + 2 * p 1),
      abs_of_pos (by norm_num : (0 : ℝ) < 16), ← mul_sub,
      show (1 / 2 : ℝ) = 16 * (1 / 32) by norm_num, h16]

/-! ### The parts of a strip over the cells of its walk -/

/-- The part of the strip along the walk `c` with the height function `H` over the `j`-th cell of
the walk. -/
def cellLift (c : ℤ → Cell) (H : ℝ → ℝ) (j : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun q : ℝ × ℝ =>
    (!₂[(chain c q).1 / 2, (chain c q).2 / 2, H q.1 / 32] : EuclideanSpace ℝ (Fin 3))) ''
      (Icc ((j : ℝ) - 1 / 2) (j + 1 / 2) ×ˢ Icc (-1 : ℝ) 1)

/-- The subset of the plane `z = 0` of `ℝ³` over the subset `B` of the plane of the grid, at the
scale `1 / 2`. -/
def flatLift (B : Set (ℝ × ℝ)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ (2 * p 0, 2 * p 1) ∈ B}

/-- The subset over a union. -/
theorem flatLift_union (B B' : Set (ℝ × ℝ)) : flatLift (B ∪ B') = flatLift B ∪ flatLift B' := by
  ext p
  simp only [flatLift, mem_ofPred_eq, mem_union]
  tauto

variable {c : ℤ → Cell} {m r : ℤ} {H : ℝ → ℝ}

/-- The strip along a walk sweeps out the narrowing ends of the flat strip and the parts over the
cells `0`, …, `2 m + 4` of the walk. -/
theorem IsCurlWalk.mem_image_strip_iff (hc : IsCurlWalk c m r) (hH0 : ∀ Λ, Λ ≤ 1 / 2 → H Λ = 0)
    (hH1 : ∀ Λ, 2 * (m : ℝ) + 7 / 2 ≤ Λ → H Λ = 0) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ strip c m H '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ↔
      p ∈ tails ∨ ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 * m + 4 ∧ p ∈ cellLift c H j := by
  rw [hc.image_strip hH0 hH1, mem_union]
  refine or_congr_right ?_
  constructor
  · rintro ⟨Λ, s, h1, h2, hs, rfl⟩
    have hr := sub_round_mem Λ
    have hj0 : 0 ≤ round Λ := by
      by_contra hcon
      have : (round Λ : ℝ) ≤ -1 := by exact_mod_cast (by omega : round Λ ≤ -1)
      linarith [hr.2]
    by_cases hj1 : round Λ ≤ 2 * m + 4
    · exact ⟨round Λ, hj0, hj1, (Λ, s), ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, abs_le.1 hs⟩,
        rfl⟩
    · have h5 : ((2 * m + 5 : ℤ) : ℝ) ≤ round Λ := by
        exact_mod_cast (by omega : 2 * m + 5 ≤ round Λ)
      push_cast at h5
      exact ⟨2 * m + 4, by have := hc.nonneg; omega, le_rfl, (Λ, s),
        ⟨⟨by push_cast; linarith [hr.1], by push_cast; linarith⟩, abs_le.1 hs⟩, rfl⟩
  · rintro ⟨j, hj0, hj1, ⟨Λ, s⟩, ⟨hΛ, hs⟩, rfl⟩
    have hj0' : (0 : ℝ) ≤ j := by exact_mod_cast hj0
    have hj1' : (j : ℝ) ≤ 2 * m + 4 := by exact_mod_cast hj1
    exact ⟨Λ, s, by linarith [hΛ.1], by linarith [hΛ.2], abs_le.2 hs, rfl⟩

/-- Over a cell above which the height function vanishes, the strip sweeps out the band of the
cell, in the plane `z = 0`. -/
theorem cellLift_eq_flatLift (hw : IsWalk c) {j : ℤ}
    (hH : ∀ Λ : ℝ, |Λ - j| ≤ 1 / 2 → H Λ = 0) : cellLift c H j = flatLift (c j).band := by
  rw [← image_chain_cell hw j]
  ext p
  constructor
  · rintro ⟨⟨Λ, s⟩, hq, rfl⟩
    have hΛ : |Λ - j| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hq.1.1, hq.1.2]
    refine ⟨by simp [hH Λ hΛ], (Λ, s), hq, ?_⟩
    ext <;> simp <;> ring
  · rintro ⟨h2, ⟨Λ, s⟩, hq, he⟩
    have hΛ : |Λ - j| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hq.1.1, hq.1.2]
    refine ⟨(Λ, s), hq, ?_⟩
    have e1 : (chain c (Λ, s)).1 = 2 * p 0 := congrArg Prod.fst he
    have e2 : (chain c (Λ, s)).2 = 2 * p 1 := congrArg Prod.snd he
    ext k
    fin_cases k
    · simp [e1]
    · simp [e2]
    · simp [hH Λ hΛ, h2]

/-- The part of the strip over a straight cell. -/
theorem mem_cellLift_straight (hw : IsWalk c) {j : ℤ} (hj : (c j).turn = Turn.straight)
    (p : EuclideanSpace ℝ (Fin 3)) : p ∈ cellLift c H j ↔
      |(quarter (-(c j).n) (2 * p 0 - (c j).gx, 2 * p 1 - (c j).gy)).1| ≤ 1 / 2 ∧
      |(quarter (-(c j).n) (2 * p 0 - (c j).gx, 2 * p 1 - (c j).gy)).2| ≤ 1 / 64 ∧
      p 2 = H (j + (quarter (-(c j).n) (2 * p 0 - (c j).gx, 2 * p 1 - (c j).gy)).1) / 32 := by
  have key : ∀ Λ s : ℝ, |Λ - j| ≤ 1 / 2 → |s| ≤ 1 →
      chain c (Λ, s) = (c j).place (Λ - j, s / 64) := by
    intro Λ s hΛ hs
    rw [chain_eq_cellBand hw j (by simp only; linarith), cellBand_apply c j (by linarith), hj]
    simp only [cellMap]
    congr 2
    ring
  constructor
  · rintro ⟨⟨Λ, s⟩, hq, rfl⟩
    have hΛ : |Λ - j| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hq.1.1, hq.1.2]
    have hs : |s| ≤ 1 := abs_le.2 hq.2
    have e : quarter (-(c j).n) (2 * ((chain c (Λ, s)).1 / 2) - (c j).gx,
        2 * ((chain c (Λ, s)).2 / 2) - (c j).gy) = (Λ - j, s / 64) := by
      rw [key Λ s hΛ hs]
      simp only [Cell.place]
      rw [show 2 * (((c j).gx + (quarter (c j).n (Λ - j, s / 64)).1) / 2) - ((c j).gx : ℝ) =
        (quarter (c j).n (Λ - j, s / 64)).1 by ring,
        show 2 * (((c j).gy + (quarter (c j).n (Λ - j, s / 64)).2) / 2) - ((c j).gy : ℝ) =
        (quarter (c j).n (Λ - j, s / 64)).2 by ring]
      exact quarter_neg_quarter _ _
    have e0 : ∀ a b d : ℝ, (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 0 = a := fun _ _ _ => rfl
    have e1 : ∀ a b d : ℝ, (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 1 = b := fun _ _ _ => rfl
    have e2 : ∀ a b d : ℝ, (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 2 = d := fun _ _ _ => rfl
    rw [e0, e1, e2, e]
    refine ⟨hΛ, ?_, by simp⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith
  · rintro ⟨h1, h2, h3⟩
    set q := quarter (-(c j).n) (2 * p 0 - (c j).gx, 2 * p 1 - (c j).gy) with hq
    have hs : |64 * q.2| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      linarith
    have hΛ : |(j : ℝ) + q.1 - j| ≤ 1 / 2 := by rwa [add_sub_cancel_left]
    refine ⟨((j : ℝ) + q.1, 64 * q.2), ⟨⟨?_, ?_⟩, abs_le.1 hs⟩, ?_⟩
    · linarith [(abs_le.1 h1).1]
    · linarith [(abs_le.1 h1).2]
    · have e : chain c ((j : ℝ) + q.1, 64 * q.2) = (2 * p 0, 2 * p 1) := by
        rw [key _ _ hΛ hs, add_sub_cancel_left,
          show (64 * q.2 / 64 : ℝ) = q.2 by ring, Prod.mk.eta, hq]
        unfold Cell.place
        rw [quarter_quarter_neg]
        ext <;> simp
      ext k
      fin_cases k
      · simp [e]
      · simp [e]
      · simp [h3]

/-! ### The square of the crossing and the cells of the three walks -/

/-- The band of the left turn from the west door to the north door of the square of the
crossing. -/
theorem mem_band_left (P : ℝ × ℝ) : P ∈ Cell.band ⟨-1, 0, 0, Turn.left⟩ ↔
    |P.1 + 1| ≤ 1 / 2 ∧ |P.2| ≤ 1 / 2 ∧
      |P.2 - (P.1 + 1) - corner (1 / 16) (P.1 + 1 + P.2)| ≤ 1 / 32 := by
  simp only [Cell.band, cellSet, quarter, dirX, dirY, mem_ofPred_eq]
  norm_num

/-- The band of the right turn from the south door to the east door of the square of the
crossing. -/
theorem mem_band_right_one (P : ℝ × ℝ) : P ∈ Cell.band ⟨-1, 0, 1, Turn.right⟩ ↔
    |P.1 + 1| ≤ 1 / 2 ∧ |P.2| ≤ 1 / 2 ∧
      |P.2 - (P.1 + 1) + corner (1 / 16) (P.1 + 1 + P.2)| ≤ 1 / 32 := by
  simp only [Cell.band, cellSet, quarter, dirX, dirY, mem_ofPred_eq]
  norm_num
  intro _ _
  rw [show -1 + -P.1 - P.2 = -(P.1 + 1 + P.2) by ring, corner_neg,
    show P.2 + (-1 + -P.1) = P.2 - (P.1 + 1) by ring]

/-- The band of the right turn from the west door to the south door of the square of the
crossing. -/
theorem mem_band_right_zero (P : ℝ × ℝ) : P ∈ Cell.band ⟨-1, 0, 0, Turn.right⟩ ↔
    |P.1 + 1| ≤ 1 / 2 ∧ |P.2| ≤ 1 / 2 ∧
      |P.1 + 1 + P.2 + corner (1 / 16) (P.2 - (P.1 + 1))| ≤ 1 / 32 := by
  simp only [Cell.band, cellSet, quarter, dirX, dirY, mem_ofPred_eq]
  norm_num

/-- The band of the right turn from the east door to the north door of the square of the
crossing. -/
theorem mem_band_right_two (P : ℝ × ℝ) : P ∈ Cell.band ⟨-1, 0, 2, Turn.right⟩ ↔
    |P.1 + 1| ≤ 1 / 2 ∧ |P.2| ≤ 1 / 2 ∧
      |P.1 + 1 + P.2 - corner (1 / 16) (P.2 - (P.1 + 1))| ≤ 1 / 32 := by
  simp only [Cell.band, cellSet, quarter, dirX, dirY, mem_ofPred_eq]
  norm_num
  intro _ _
  rw [show -P.2 - (-1 + -P.1) = -(P.2 - (P.1 + 1)) by ring, corner_neg,
    show -1 + -P.1 + -P.2 + corner (1 / 16) (P.2 - (P.1 + 1)) =
      -(P.1 + 1 + P.2 - corner (1 / 16) (P.2 - (P.1 + 1))) by ring, abs_neg]

/-- The two arcs of the `0`-smoothing in the square of the crossing are the bands of the left
turn from the west door to the north door and of the right turn from the south door to the east
door. -/
theorem flatLift_zero : flatLift (Cell.band ⟨-1, 0, 0, Turn.left⟩ ∪
    Cell.band ⟨-1, 0, 1, Turn.right⟩) = zeroSquare := by
  ext p
  have hC := le_corner (l := 1 / 16) (by norm_num) (2 * p 0 + 1 + 2 * p 1)
  rw [mem_zeroSquare_iff, ← abs_sub_or_abs_add_iff (by linarith)]
  simp only [flatLift, mem_ofPred_eq, mem_union, mem_band_left, mem_band_right_one]
  tauto

/-- The two arcs of the `∞`-smoothing in the square of the crossing are the bands of the right
turns from the west door to the south door and from the east door to the north door. -/
theorem flatLift_infty : flatLift (Cell.band ⟨-1, 0, 0, Turn.right⟩ ∪
    Cell.band ⟨-1, 0, 2, Turn.right⟩) = inftySquare := by
  ext p
  have hC := le_corner (l := 1 / 16) (by norm_num) (2 * p 1 - (2 * p 0 + 1))
  rw [mem_inftySquare_iff, ← abs_sub_or_abs_add_iff (by linarith)]
  simp only [flatLift, mem_ofPred_eq, mem_union, mem_band_right_zero, mem_band_right_two]
  tauto

/-- The first passage of the curl through the square of the crossing. -/
theorem cellK_one : cellK 1 = ⟨-1, 0, 0, Turn.straight⟩ := by
  simp [cellK]

/-- The second passage of the curl through the square of the crossing. -/
theorem cellK_five : cellK 5 = ⟨-1, 0, -3, Turn.straight⟩ := by
  simp [cellK]

/-- The height function of the curl vanishes away from the two passages through the crossing. -/
theorem curlHeight_eq_zero {Λ : ℝ} (h1 : 1 / 16 ≤ |Λ - 1|) (h5 : 1 / 16 ≤ |Λ - 5|) :
    curlHeight Λ = 0 := by
  unfold curlHeight
  rw [hill_eq_zero_iff.2, hill_eq_zero_iff.2, sub_zero]
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith

/-- The height function of the curl vanishes above the cells other than the two passages through
the crossing. -/
theorem curlHeight_eq_zero_of_ne {j : ℤ} (h1 : j ≠ 1) (h5 : j ≠ 5) {Λ : ℝ}
    (hΛ : |Λ - j| ≤ 1 / 2) : curlHeight Λ = 0 := by
  have key : ∀ k : ℤ, j ≠ k → 1 / 16 ≤ |Λ - k| := by
    intro k hk
    have h : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      have : (1 : ℤ) ≤ |j - k| := Int.one_le_abs (sub_ne_zero.2 hk)
      exact_mod_cast this
    have h' := abs_sub_abs_le_abs_sub ((j : ℝ) - k) ((j : ℝ) - Λ)
    rw [show (j : ℝ) - k - (j - Λ) = Λ - k by ring, abs_sub_comm (j : ℝ) Λ] at h'
    linarith
  have k1 := key 1 h1
  have k5 := key 5 h5
  push_cast at k1 k5
  exact curlHeight_eq_zero k1 k5

/-- The part of the curl over its first passage through the square of the crossing. -/
theorem mem_cellLift_curl_one (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ cellLift cellK curlHeight 1 ↔
      |32 * p 0 + 16| ≤ 8 ∧ |32 * p 1| ≤ 1 / 4 ∧ 32 * p 2 = hill (32 * p 0 + 16) := by
  rw [mem_cellLift_straight isCurlWalk_cellK.walk (by rw [cellK_one]), cellK_one]
  have eq : quarter (-(0 : ℤ)) (2 * p 0 - ((-1 : ℤ) : ℝ), 2 * p 1 - ((0 : ℤ) : ℝ)) =
      (2 * p 0 + 1, 2 * p 1) := by
    simp [quarter, dirX, dirY]
  dsimp only
  rw [eq]
  dsimp only
  have hz : |2 * p 0 + 1| ≤ 1 / 2 → curlHeight (((1 : ℤ) : ℝ) + (2 * p 0 + 1)) =
      hill (32 * p 0 + 16) := by
    intro h
    have h' := abs_le.1 h
    unfold curlHeight
    rw [(hill_eq_zero_iff (x := 16 * (((1 : ℤ) : ℝ) + (2 * p 0 + 1) - 5))).2, sub_zero]
    · congr 1
      push_cast
      ring
    · rw [abs_of_nonpos (by push_cast; linarith)]
      push_cast
      linarith
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [h3, hz h1]
    ring
  · rintro ⟨h1, h2, h3⟩
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    have h1'' : |2 * p 0 + 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨h1'', abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [hz h1'', ← h3]
    ring

/-- The part of the curl over its second passage through the square of the crossing. -/
theorem mem_cellLift_curl_five (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ cellLift cellK curlHeight 5 ↔
      |32 * p 1| ≤ 8 ∧ |32 * p 0 + 16| ≤ 1 / 4 ∧ 32 * p 2 = -hill (32 * p 1) := by
  rw [mem_cellLift_straight isCurlWalk_cellK.walk (by rw [cellK_five]), cellK_five]
  have eq : quarter (-(-3 : ℤ)) (2 * p 0 - ((-1 : ℤ) : ℝ), 2 * p 1 - ((0 : ℤ) : ℝ)) =
      (2 * p 1, -(2 * p 0 + 1)) := by
    simp [quarter, dirX, dirY]
  dsimp only
  rw [eq]
  dsimp only
  have hz : |2 * p 1| ≤ 1 / 2 → curlHeight (((5 : ℤ) : ℝ) + 2 * p 1) = -hill (32 * p 1) := by
    intro h
    have h' := abs_le.1 h
    unfold curlHeight
    rw [(hill_eq_zero_iff (x := 16 * (((5 : ℤ) : ℝ) + 2 * p 1 - 1))).2, zero_sub]
    · congr 2
      push_cast
      ring
    · rw [abs_of_nonneg (by push_cast; linarith)]
      push_cast
      linarith
  rw [abs_neg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [h3, hz h1]
    ring
  · rintro ⟨h1, h2, h3⟩
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    have h1'' : |2 * p 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨h1'', abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [hz h1'', ← h3]
    ring

/-- The two passages of the curl through the square of the crossing sweep out the crossing. -/
theorem cellLift_curl :
    cellLift cellK curlHeight 1 ∪ cellLift cellK curlHeight 5 = crossSquare := by
  ext p
  simp only [mem_union, mem_cellLift_curl_one, mem_cellLift_curl_five, crossSquare, mem_ofPred_eq]

/-! ### Outside the square of the crossing -/

/-- The narrowing ends of the flat strip miss the cube of the crossing. -/
theorem notMem_crossChart_of_mem_tails {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tails) :
    p ∉ crossChart '' standardBall := by
  obtain ⟨t, s, h1, h2, hs, rfl⟩ := hp
  rw [mem_crossChart_ball]
  rintro ⟨h, -, -⟩
  have h' : |32 * t + 16| ≤ 3 := h
  rw [abs_le] at h'
  rcases le_abs.1 h1 with h'' | h'' <;> linarith [h'.1, h'.2]

/-- The band of a cell at a grid point other than `(-1, 0)` misses the cube of the crossing. -/
theorem notMem_crossChart_of_mem_flatLift {c : Cell} (hc : c.gx ≠ -1 ∨ c.gy ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ flatLift c.band) :
    p ∉ crossChart '' standardBall := by
  rw [mem_crossChart_ball]
  rintro ⟨h0, h1, -⟩
  obtain ⟨b0, b1⟩ := c.band_subset hp.2
  rw [abs_le] at h0 h1 b0 b1
  simp only at b0 b1
  rcases hc with hc | hc
  · have : (1 : ℝ) ≤ |(c.gx : ℝ) + 1| := by
      have : (1 : ℤ) ≤ |c.gx + 1| := Int.one_le_abs (by omega)
      exact_mod_cast this
    rcases le_abs.1 this with h | h <;> linarith [b0.1, b0.2, h0.1, h0.2]
  · have : (1 : ℝ) ≤ |(c.gy : ℝ)| := by
      have : (1 : ℤ) ≤ |c.gy| := Int.one_le_abs hc
      exact_mod_cast this
    rcases le_abs.1 this with h | h <;> linarith [b1.1, b1.2, h1.1, h1.2]

/-- The bands of the cells of the curl outside the square of the crossing. -/
def outer : Set (ℝ × ℝ) :=
  ⋃ j ∈ {j : ℤ | 0 ≤ j ∧ j ≤ 10 ∧ j ≠ 1 ∧ j ≠ 5}, (cellK j).band

/-- The part common to the curl and its two smoothings: the narrowing ends of the flat strip and
the bands outside the square of the crossing. -/
def rest : Set (EuclideanSpace ℝ (Fin 3)) :=
  tails ∪ flatLift outer

/-- The cells of the curl outside the square of the crossing are not at the grid point
`(-1, 0)`. -/
theorem cellK_ne {j : ℤ} (h0 : 0 ≤ j) (h10 : j ≤ 10) (h1 : j ≠ 1) (h5 : j ≠ 5) :
    (cellK j).gx ≠ -1 ∨ (cellK j).gy ≠ 0 := by
  interval_cases j <;> simp [cellK] at h1 h5 ⊢

/-- The part common to the curl and its two smoothings misses the cube of the crossing. -/
theorem disjoint_rest : Disjoint rest (crossChart '' standardBall) := by
  rw [Set.disjoint_left]
  rintro p (hp | ⟨h2, hp⟩)
  · exact notMem_crossChart_of_mem_tails hp
  · obtain ⟨j, ⟨h0, h10, h1, h5⟩, hb⟩ := mem_iUnion₂.1 hp
    exact notMem_crossChart_of_mem_flatLift (cellK_ne h0 h10 h1 h5) ⟨h2, hb⟩

/-- The curl sweeps out the crossing in the square of the crossing and the common part. -/
theorem stripSet_curl (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.stripSet curl ℓ = crossSquare ∪ rest := by
  have hH1 : ∀ Λ : ℝ, 2 * ((3 : ℤ) : ℝ) + 7 / 2 ≤ Λ → curlHeight Λ = 0 := fun Λ hΛ =>
    curlHeight_of_ge (by push_cast at hΛ; linarith)
  ext p
  rw [StripSurgery.stripSet, iUnion_of_empty, union_empty]
  unfold curl
  rw [isCurlWalk_cellK.mem_image_strip_iff (fun _ => curlHeight_of_le) hH1, rest,
    ← cellLift_curl]
  constructor
  · rintro (hp | ⟨j, h0, h10, hp⟩)
    · exact Or.inr (Or.inl hp)
    · by_cases h1 : j = 1
      · rw [h1] at hp
        exact Or.inl (Or.inl hp)
      · by_cases h5 : j = 5
        · rw [h5] at hp
          exact Or.inl (Or.inr hp)
        · rw [cellLift_eq_flatLift isCurlWalk_cellK.walk
            (fun Λ hΛ => curlHeight_eq_zero_of_ne h1 h5 hΛ)] at hp
          exact Or.inr (Or.inr ⟨hp.1, mem_biUnion (x := j) ⟨h0, by omega, h1, h5⟩ hp.2⟩)
  · rintro ((hp | hp) | hp | ⟨h2, hp⟩)
    · exact Or.inr ⟨1, by norm_num, by norm_num, hp⟩
    · exact Or.inr ⟨5, by norm_num, by norm_num, hp⟩
    · exact Or.inl hp
    · obtain ⟨j, ⟨h0, h10, h1, h5⟩, hb⟩ := mem_iUnion₂.1 hp
      refine Or.inr ⟨j, h0, by omega, ?_⟩
      rw [cellLift_eq_flatLift isCurlWalk_cellK.walk
        (fun Λ hΛ => curlHeight_eq_zero_of_ne h1 h5 hΛ)]
      exact ⟨h2, hb⟩

/-- A strip along a walk in the plane `z = 0` sweeps out the narrowing ends of the flat strip and
the bands of the cells `0`, …, `2 m + 4` of the walk. -/
theorem IsCurlWalk.mem_image_strip_zero_iff (hc : IsCurlWalk c m r)
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ strip c m (fun _ => 0) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ↔
      p ∈ tails ∨ ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 * m + 4 ∧ p ∈ flatLift (c j).band := by
  rw [hc.mem_image_strip_iff (fun _ _ => rfl) (fun _ _ => rfl)]
  refine or_congr_right (exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_)
  rw [cellLift_eq_flatLift hc.walk (fun _ _ => rfl)]

/-- Outside the square of the crossing the cells of the detour sweep out the bands of the cells
of the curl: the cells `2`, `3`, `4` of the detour are the cells `4`, `3`, `2` of the curl run
through in the opposite direction. -/
theorem band_cellD {j : ℤ} (h0 : 0 ≤ j) (h10 : j ≤ 10) (h1 : j ≠ 1) (h5 : j ≠ 5) :
    (cellD j).band = (cellK (if 2 ≤ j ∧ j ≤ 4 then 6 - j else j)).band := by
  interval_cases j
  · exact Cell.band_congr (c := cellD 0) (c' := cellK 0) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD, cellK]) (by simp [cellD, cellK])
  · exact absurd rfl h1
  · exact Cell.band_left_eq_right (c := cellD 2) (c' := cellK 4) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD]) (by simp [cellK]) (by simp [cellD, cellK])
  · exact Cell.band_left_eq_right (c := cellD 3) (c' := cellK 3) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD]) (by simp [cellK]) (by simp [cellD, cellK])
  · exact Cell.band_left_eq_right (c := cellD 4) (c' := cellK 2) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD]) (by simp [cellK]) (by simp [cellD, cellK])
  · exact absurd rfl h5
  · exact Cell.band_congr (c := cellD 6) (c' := cellK 6) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD, cellK]) (by simp [cellD, cellK])
  · exact Cell.band_congr (c := cellD 7) (c' := cellK 7) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD, cellK]) (by simp [cellD, cellK])
  · exact Cell.band_congr (c := cellD 8) (c' := cellK 8) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD, cellK]) (by simp [cellD, cellK])
  · exact Cell.band_congr (c := cellD 9) (c' := cellK 9) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD, cellK]) (by simp [cellD, cellK])
  · exact Cell.band_congr (c := cellD 10) (c' := cellK 10) (by simp [cellD, cellK])
      (by simp [cellD, cellK]) (by simp [cellD, cellK]) (by simp [cellD, cellK])

/-- The bands of the cells of the detour outside the square of the crossing are those of the
curl. -/
theorem iUnion_band_cellD :
    (⋃ j ∈ {j : ℤ | 0 ≤ j ∧ j ≤ 10 ∧ j ≠ 1 ∧ j ≠ 5}, (cellD j).band) = outer := by
  have hσ : ∀ j : ℤ, 0 ≤ j ∧ j ≤ 10 ∧ j ≠ 1 ∧ j ≠ 5 →
      (if 2 ≤ j ∧ j ≤ 4 then 6 - j else j) ∈ {j : ℤ | 0 ≤ j ∧ j ≤ 10 ∧ j ≠ 1 ∧ j ≠ 5} := by
    intro j hj
    rw [mem_ofPred_eq]
    split_ifs <;> omega
  apply Subset.antisymm
  · refine iUnion₂_subset fun j hj => ?_
    rw [band_cellD hj.1 hj.2.1 hj.2.2.1 hj.2.2.2]
    exact subset_biUnion_of_mem (u := fun j => (cellK j).band) (hσ j hj)
  · refine iUnion₂_subset fun j hj => ?_
    have h := hσ j hj
    have e := band_cellD h.1 h.2.1 h.2.2.1 h.2.2.2
    have hσσ : (if 2 ≤ (if 2 ≤ j ∧ j ≤ 4 then 6 - j else j) ∧
        (if 2 ≤ j ∧ j ≤ 4 then 6 - j else j) ≤ 4 then 6 - (if 2 ≤ j ∧ j ≤ 4 then 6 - j else j)
        else (if 2 ≤ j ∧ j ≤ 4 then 6 - j else j)) = j := by
      split_ifs <;> omega
    rw [hσσ] at e
    rw [← e]
    exact subset_biUnion_of_mem (u := fun j => (cellD j).band) h

/-- The first passage of the detour through the square of the crossing. -/
theorem cellD_one : cellD 1 = ⟨-1, 0, 0, Turn.right⟩ := by
  simp [cellD]

/-- The second passage of the detour through the square of the crossing. -/
theorem cellD_five : cellD 5 = ⟨-1, 0, 2, Turn.right⟩ := by
  simp [cellD]

/-- The detour sweeps out the `∞`-smoothing in the square of the crossing and the common
part. -/
theorem stripSet_detour (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.stripSet detour ℓ = inftySquare ∪ rest := by
  ext p
  rw [StripSurgery.stripSet, iUnion_of_empty, union_empty]
  unfold detour
  rw [isCurlWalk_cellD.mem_image_strip_zero_iff, rest, ← flatLift_infty, ← iUnion_band_cellD,
    flatLift_union, ← cellD_one, ← cellD_five]
  constructor
  · rintro (hp | ⟨j, h0, h10, hp⟩)
    · exact Or.inr (Or.inl hp)
    · by_cases h1 : j = 1
      · rw [h1] at hp
        exact Or.inl (Or.inl hp)
      · by_cases h5 : j = 5
        · rw [h5] at hp
          exact Or.inl (Or.inr hp)
        · exact Or.inr (Or.inr ⟨hp.1, mem_biUnion (x := j) ⟨h0, by omega, h1, h5⟩ hp.2⟩)
  · rintro ((hp | hp) | hp | ⟨h2, hp⟩)
    · exact Or.inr ⟨1, by norm_num, by norm_num, hp⟩
    · exact Or.inr ⟨5, by norm_num, by norm_num, hp⟩
    · exact Or.inl hp
    · obtain ⟨j, ⟨h0, h10, h1, h5⟩, hb⟩ := mem_iUnion₂.1 hp
      exact Or.inr ⟨j, h0, by omega, h2, hb⟩

/-- The passage of the bump through the square of the crossing. -/
theorem cellZ_one : cellZ 1 = ⟨-1, 0, 0, Turn.left⟩ := by
  simp [cellZ]

/-- The first cell of the bump is the first cell of the curl. -/
theorem band_cellZ_zero : (cellZ 0).band = (cellK 0).band :=
  Cell.band_congr (by simp [cellZ, cellK]) (by simp [cellZ, cellK]) (by simp [cellZ, cellK])
    (by simp [cellZ, cellK])

/-- After the square of the crossing the cells of the bump sweep out the bands of the cells of
the curl after its second passage through this square. -/
theorem band_cellZ_add {j : ℤ} (h2 : 2 ≤ j) (h6 : j ≤ 6) :
    (cellZ j).band = (cellK (j + 4)).band := by
  interval_cases j
  · exact Cell.band_congr (c := cellZ 2) (c' := cellK 6) (by simp [cellZ, cellK])
      (by simp [cellZ, cellK]) (by simp [cellZ, cellK]) (by simp [cellZ, cellK])
  · exact Cell.band_congr (c := cellZ 3) (c' := cellK 7) (by simp [cellZ, cellK])
      (by simp [cellZ, cellK]) (by simp [cellZ, cellK]) (by simp [cellZ, cellK])
  · exact Cell.band_congr (c := cellZ 4) (c' := cellK 8) (by simp [cellZ, cellK])
      (by simp [cellZ, cellK]) (by simp [cellZ, cellK]) (by simp [cellZ, cellK])
  · exact Cell.band_congr (c := cellZ 5) (c' := cellK 9) (by simp [cellZ, cellK])
      (by simp [cellZ, cellK]) (by simp [cellZ, cellK]) (by simp [cellZ, cellK])
  · exact Cell.band_congr (c := cellZ 6) (c' := cellK 10) (by simp [cellZ, cellK])
      (by simp [cellZ, cellK]) (by simp [cellZ, cellK]) (by simp [cellZ, cellK])

/-- The bump and the band along the four cells around the unit square below the crossing sweep
out the `0`-smoothing in the square of the crossing and the common part. -/
theorem bump_union_loop : bump '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
    flatLift (Cell.band ⟨-1, 0, 1, Turn.right⟩ ∪ Cell.band ⟨0, 0, 0, Turn.right⟩ ∪
      Cell.band ⟨0, -1, -1, Turn.right⟩ ∪ Cell.band ⟨-1, -1, -2, Turn.right⟩) =
      zeroSquare ∪ rest := by
  have e2 : cellK 2 = ⟨0, 0, 0, Turn.right⟩ := by simp [cellK]
  have e3 : cellK 3 = ⟨0, -1, -1, Turn.right⟩ := by simp [cellK]
  have e4 : cellK 4 = ⟨-1, -1, -2, Turn.right⟩ := by simp [cellK]
  ext p
  unfold bump
  rw [mem_union, isCurlWalk_cellZ.mem_image_strip_zero_iff, rest, ← flatLift_zero, ← cellZ_one,
    ← e2, ← e3, ← e4]
  simp only [flatLift_union, mem_union]
  constructor
  · rintro ((hp | ⟨j, h0, h6, hp⟩) | ((hp | hp) | hp) | hp)
    · exact Or.inr (Or.inl hp)
    · by_cases h1 : j = 1
      · rw [h1] at hp
        exact Or.inl (Or.inl hp)
      · by_cases hj : j = 0
        · rw [hj, flatLift, band_cellZ_zero] at hp
          exact Or.inr (Or.inr ⟨hp.1, mem_biUnion (x := 0) ⟨le_rfl, by norm_num, by norm_num,
            by norm_num⟩ hp.2⟩)
        · rw [flatLift, band_cellZ_add (by omega) (by omega)] at hp
          exact Or.inr (Or.inr ⟨hp.1, mem_biUnion (x := j + 4) ⟨by omega, by omega, by omega,
            by omega⟩ hp.2⟩)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr (Or.inr ⟨hp.1, mem_biUnion (x := 2) ⟨by norm_num, by norm_num, by norm_num,
        by norm_num⟩ hp.2⟩)
    · exact Or.inr (Or.inr ⟨hp.1, mem_biUnion (x := 3) ⟨by norm_num, by norm_num, by norm_num,
        by norm_num⟩ hp.2⟩)
    · exact Or.inr (Or.inr ⟨hp.1, mem_biUnion (x := 4) ⟨by norm_num, by norm_num, by norm_num,
        by norm_num⟩ hp.2⟩)
  · rintro ((hp | hp) | hp | ⟨h2, hp⟩)
    · exact Or.inl (Or.inr ⟨1, by norm_num, by norm_num, hp⟩)
    · exact Or.inr (Or.inl (Or.inl (Or.inl hp)))
    · exact Or.inl (Or.inl hp)
    · obtain ⟨j, ⟨h0, h10, h1, h5⟩, hb⟩ := mem_iUnion₂.1 hp
      rcases (by omega : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ (6 ≤ j ∧ j ≤ 10)) with
        rfl | rfl | rfl | rfl | ⟨h6, -⟩
      · exact Or.inl (Or.inr ⟨0, le_rfl, by norm_num, h2, by rw [band_cellZ_zero]; exact hb⟩)
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨h2, hb⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨h2, hb⟩))
      · exact Or.inr (Or.inr ⟨h2, hb⟩)
      · refine Or.inl (Or.inr ⟨j - 4, by omega, by omega, h2, ?_⟩)
        rw [band_cellZ_add (by omega) (by omega), sub_add_cancel]
        exact hb

/-! ### The three pictures -/

/-- The rounded square band below the crossing, scaled by `1 / 2`, is swept out by the bands of
the four cells around the unit square below the crossing. -/
theorem image_smul_loopBand : (fun p : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • p) ''
    loopBand (1 / 16) !₂[-(1 / 2), -(1 / 2), 0] =
      flatLift (Cell.band ⟨-1, 0, 1, Turn.right⟩ ∪ Cell.band ⟨0, 0, 0, Turn.right⟩ ∪
        Cell.band ⟨0, -1, -1, Turn.right⟩ ∪ Cell.band ⟨-1, -1, -2, Turn.right⟩) := by
  rw [loopBand_eq_bands]
  ext p
  constructor
  · rintro ⟨x, ⟨h2, hx⟩, rfl⟩
    have e : (2 * ((1 / 2 : ℝ) • x) 0, 2 * ((1 / 2 : ℝ) • x) 1) = (x 0, x 1) := by
      ext <;> simp
    exact ⟨by simp [h2], by rw [e]; exact hx⟩
  · rintro ⟨h2, hp⟩
    refine ⟨(2 : ℝ) • p, ⟨by simp [h2], by simpa using hp⟩, ?_⟩
    simp [smul_smul]

/-- The bump and the rounded square loop below the crossing sweep out the `0`-smoothing in the
square of the crossing and the common part. -/
theorem stripSet_bump :
    StripSurgery.stripSet bump (fun _ : Fin 1 => curlLoop 0) = zeroSquare ∪ rest := by
  rw [stripSet_curlLoop_zero bump Fin.elim0, StripSurgery.stripSet, iUnion_of_empty, union_empty,
    image_smul_loopBand, bump_union_loop]

/-- In the cube of the crossing the curl is the standard crossing. -/
theorem curl_inter (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.stripSet curl ℓ ∩ crossChart '' standardBall =
      crossChart '' (crossingTangle ∩ standardBall) := by
  rw [stripSet_curl, union_inter_distrib_right, disjoint_rest.inter_eq, union_empty,
    crossSquare_inter]

/-- In the cube of the crossing the bump and the loop below the crossing are the standard
`0`-smoothing. -/
theorem bump_inter :
    StripSurgery.stripSet bump (fun _ : Fin 1 => curlLoop 0) ∩ crossChart '' standardBall =
      crossChart '' (zeroSmoothing ∩ standardBall) := by
  rw [stripSet_bump, union_inter_distrib_right, disjoint_rest.inter_eq, union_empty,
    zeroSquare_inter]

/-- In the cube of the crossing the detour is the standard `∞`-smoothing. -/
theorem detour_inter (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.stripSet detour ℓ ∩ crossChart '' standardBall =
      crossChart '' (inftySmoothing ∩ standardBall) := by
  rw [stripSet_detour, union_inter_distrib_right, disjoint_rest.inter_eq, union_empty,
    inftySquare_inter]

/-- Outside the cube of the crossing the curl agrees with the bump and the loop below the
crossing. -/
theorem curl_diff_eq_bump_diff (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.stripSet curl ℓ \ crossChart '' standardBall =
      StripSurgery.stripSet bump (fun _ : Fin 1 => curlLoop 0) \ crossChart '' standardBall := by
  rw [stripSet_curl, stripSet_bump, union_sdiff_distrib, union_sdiff_distrib,
    crossSquare_diff_eq_zeroSquare_diff]

/-- Outside the cube of the crossing the curl agrees with the detour. -/
theorem curl_diff_eq_detour_diff (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.stripSet curl ℓ \ crossChart '' standardBall =
      StripSurgery.stripSet detour ℓ \ crossChart '' standardBall := by
  rw [stripSet_curl, stripSet_detour, union_sdiff_distrib, union_sdiff_distrib,
    crossSquare_diff_eq_inftySquare_diff]

end Skein.Curl
