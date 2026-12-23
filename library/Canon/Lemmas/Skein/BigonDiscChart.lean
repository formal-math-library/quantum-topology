/-
The chart of the bigon: the strip onto the closed disc without two boundary points, and the
parallel arcs of the strip as a stated tangle.
-/
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.BigonDisc

/-!
# The chart of the bigon

The map `(x, y) ↦ ((2 x - 1) / √(1 + y²), y / √(1 + y²))` sends the strip `[0, 1] × ℝ` onto the
closed unit disc without the points `(0, -1)` and `(0, 1)`, with inverse
`(u, v) ↦ ((u / √(1 - v²) + 1) / 2, v / √(1 - v²))`.  This file proves the facts that make the
two maps a homeomorphism, each for the explicit formulas, and locates the two boundary lines of
the strip on the unit circle.  It also shows that the parallel arcs of the strip with given
states at their ends are a stated tangle.

## Main statements

* `Skein.Bigon.Disc.map_mem`, `Skein.Bigon.Disc.symm_mem`: the two maps land in the disc without
  two points and in the strip.
* `Skein.Bigon.Disc.symm_map_fst`, `Skein.Bigon.Disc.symm_map_snd`,
  `Skein.Bigon.Disc.map_symm_fst`, `Skein.Bigon.Disc.map_symm_snd`: they are inverse to each
  other.
* `Skein.Bigon.Disc.continuous_map`, `Skein.Bigon.Disc.continuous_symm_fst`,
  `Skein.Bigon.Disc.continuous_symm_snd`: they are continuous.
* `Skein.Bigon.Disc.map_mem_left_iff`, `Skein.Bigon.Disc.map_mem_right_iff`: the line over `0`
  is the part of the strip that goes to the open left half circle, and the line over `1` the
  part that goes to the open right half circle.
* `Skein.Bigon.Disc.pole_mem_closure`, `Skein.Bigon.Disc.convex_sdiff_pole`: the points `(0, -1)`
  and `(0, 1)` are limits of points of the vertical diameter, and the disc without one of them is
  convex.
* `Skein.Bigon.Disc.strictMono_map_snd`: the level `y / √(1 + y²)` increases with `y`.
* `Skein.Bigon.isStatedTangle_of_ends`: the bands over the segments `[0, 1] × {j}` at the
  heights `j`, with states at their ends, are a stated tangle.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

namespace Bigon

/-- The square root `√(1 + y²)` is positive. -/
theorem Disc.sqrt_one_add_sq_pos (y : ℝ) : 0 < √(1 + y ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of `√(1 + y²)`. -/
theorem Disc.sq_sqrt_one_add_sq (y : ℝ) : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The second coordinate `y / √(1 + y²)` of the image of a point of the strip has absolute
value less than `1`. -/
theorem Disc.map_snd_sq_lt_one (y : ℝ) : (y / √(1 + y ^ 2)) ^ 2 < 1 := by
  rw [div_pow, Disc.sq_sqrt_one_add_sq, div_lt_one (by positivity)]
  linarith

/-- The square root `√(1 - v²)` at the image of a point of the strip. -/
theorem Disc.sqrt_one_sub_map_snd_sq (y : ℝ) :
    √(1 - (y / √(1 + y ^ 2)) ^ 2) = 1 / √(1 + y ^ 2) := by
  have h1 : 1 - (y / √(1 + y ^ 2)) ^ 2 = (1 / √(1 + y ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Disc.sq_sqrt_one_add_sq]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity)]

/-- **The strip goes into the disc without two points.**  The image
`((2 x - 1) / √(1 + y²), y / √(1 + y²))` of a point `(x, y)` of the strip `[0, 1] × ℝ` lies in
the closed unit disc and is neither `(0, -1)` nor `(0, 1)`. -/
theorem Disc.map_mem (p : Icc (0 : ℝ) 1 × ℝ) :
    ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2)) ^ 2 + (p.2 / √(1 + p.2 ^ 2)) ^ 2 ≤ 1 ∧
      (((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2)) : ℝ × ℝ) ≠ (0, -1) ∧
      (((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2)) : ℝ × ℝ) ≠ (0, 1) := by
  have hlt := Disc.map_snd_sq_lt_one p.2
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [div_pow, div_pow, Disc.sq_sqrt_one_add_sq, ← add_div, div_le_one (by positivity)]
    nlinarith [p.1.2.1, p.1.2.2]
  · have h1 : p.2 / √(1 + p.2 ^ 2) = -1 := congrArg Prod.snd h
    rw [h1] at hlt
    norm_num at hlt
  · have h1 : p.2 / √(1 + p.2 ^ 2) = 1 := congrArg Prod.snd h
    rw [h1] at hlt
    norm_num at hlt

/-- In the closed unit disc without the points `(0, -1)` and `(0, 1)` the square root
`√(1 - v²)` is positive. -/
theorem Disc.sqrt_one_sub_sq_pos {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    0 < √(1 - q.2 ^ 2) :=
  Real.sqrt_pos.2 (by linarith [Disc.snd_sq_lt_one hq.1 hq.2.1 hq.2.2])

/-- The square of `√(1 - v²)` on the closed unit disc without the points `(0, -1)` and
`(0, 1)`. -/
theorem Disc.sq_sqrt_one_sub_sq {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    √(1 - q.2 ^ 2) ^ 2 = 1 - q.2 ^ 2 :=
  Real.sq_sqrt (by linarith [Disc.snd_sq_lt_one hq.1 hq.2.1 hq.2.2])

/-- The square root `√(1 + y²)` at the image of a point of the disc without two points. -/
theorem Disc.sqrt_one_add_symm_snd_sq {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    √(1 + (q.2 / √(1 - q.2 ^ 2)) ^ 2) = 1 / √(1 - q.2 ^ 2) := by
  have hpos := Disc.sqrt_one_sub_sq_pos hq
  have hne : (1 : ℝ) - q.2 ^ 2 ≠ 0 := by
    have := Disc.snd_sq_lt_one hq.1 hq.2.1 hq.2.2
    linarith
  have h1 : 1 + (q.2 / √(1 - q.2 ^ 2)) ^ 2 = (1 / √(1 - q.2 ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Disc.sq_sqrt_one_sub_sq hq]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity)]

/-- **The disc without two points goes into the strip.**  For a point `(u, v)` of the closed
unit disc other than `(0, -1)` and `(0, 1)`, the number `(u / √(1 - v²) + 1) / 2` lies in
`[0, 1]`. -/
theorem Disc.symm_mem {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    (q.1 / √(1 - q.2 ^ 2) + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
  have hpos := Disc.sqrt_one_sub_sq_pos hq
  have h1 : q.1 ^ 2 ≤ √(1 - q.2 ^ 2) ^ 2 := by
    rw [Disc.sq_sqrt_one_sub_sq hq]
    linarith [hq.1]
  have h2 := abs_le_of_sq_le_sq' h1 hpos.le
  have h3 : -1 ≤ q.1 / √(1 - q.2 ^ 2) := by
    rw [le_div_iff₀ hpos]
    linarith [h2.1]
  have h4 : q.1 / √(1 - q.2 ^ 2) ≤ 1 := by
    rw [div_le_one hpos]
    exact h2.2
  exact ⟨by linarith, by linarith⟩

/-- The map of the disc undoes the map of the strip: first coordinate. -/
theorem Disc.symm_map_fst (p : Icc (0 : ℝ) 1 × ℝ) :
    ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2) / √(1 - (p.2 / √(1 + p.2 ^ 2)) ^ 2) + 1) / 2 =
      (p.1 : ℝ) := by
  rw [Disc.sqrt_one_sub_map_snd_sq]
  have := (Disc.sqrt_one_add_sq_pos p.2).ne'
  field_simp
  ring

/-- The map of the disc undoes the map of the strip: second coordinate. -/
theorem Disc.symm_map_snd (p : Icc (0 : ℝ) 1 × ℝ) :
    p.2 / √(1 + p.2 ^ 2) / √(1 - (p.2 / √(1 + p.2 ^ 2)) ^ 2) = p.2 := by
  rw [Disc.sqrt_one_sub_map_snd_sq]
  have := (Disc.sqrt_one_add_sq_pos p.2).ne'
  field_simp

/-- The map of the strip undoes the map of the disc: first coordinate. -/
theorem Disc.map_symm_fst {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    (2 * ((q.1 / √(1 - q.2 ^ 2) + 1) / 2) - 1) / √(1 + (q.2 / √(1 - q.2 ^ 2)) ^ 2) = q.1 := by
  rw [Disc.sqrt_one_add_symm_snd_sq hq]
  have := (Disc.sqrt_one_sub_sq_pos hq).ne'
  field_simp
  ring

/-- The map of the strip undoes the map of the disc: second coordinate. -/
theorem Disc.map_symm_snd {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    q.2 / √(1 - q.2 ^ 2) / √(1 + (q.2 / √(1 - q.2 ^ 2)) ^ 2) = q.2 := by
  rw [Disc.sqrt_one_add_symm_snd_sq hq]
  have := (Disc.sqrt_one_sub_sq_pos hq).ne'
  field_simp

/-- The map of the strip to the plane is continuous. -/
theorem Disc.continuous_map :
    Continuous fun p : Icc (0 : ℝ) 1 × ℝ =>
      (((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2)) : ℝ × ℝ) := by
  have hc : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => √(1 + p.2 ^ 2) :=
    Real.continuous_sqrt.comp (by fun_prop)
  exact (Continuous.div (by fun_prop) hc fun p => (Disc.sqrt_one_add_sq_pos p.2).ne').prodMk
    (Continuous.div (by fun_prop) hc fun p => (Disc.sqrt_one_add_sq_pos p.2).ne')

/-- The first coordinate of the map of the disc without two points is continuous on every
subset of the closed unit disc that contains neither `(0, -1)` nor `(0, 1)`. -/
theorem Disc.continuous_symm_fst {s : Set (ℝ × ℝ)}
    (hs : ∀ q ∈ s, q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    Continuous fun q : s => (q.1.1 / √(1 - q.1.2 ^ 2) + 1) / 2 := by
  have hc : Continuous fun q : s => √(1 - q.1.2 ^ 2) := Real.continuous_sqrt.comp (by fun_prop)
  exact ((Continuous.div (by fun_prop) hc fun q =>
    (Disc.sqrt_one_sub_sq_pos (hs q q.2)).ne').add continuous_const).div_const _

/-- The second coordinate of the map of the disc without two points is continuous on every
subset of the closed unit disc that contains neither `(0, -1)` nor `(0, 1)`. -/
theorem Disc.continuous_symm_snd {s : Set (ℝ × ℝ)}
    (hs : ∀ q ∈ s, q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ q ≠ (0, -1) ∧ q ≠ (0, 1)) :
    Continuous fun q : s => q.1.2 / √(1 - q.1.2 ^ 2) := by
  have hc : Continuous fun q : s => √(1 - q.1.2 ^ 2) := Real.continuous_sqrt.comp (by fun_prop)
  exact Continuous.div (by fun_prop) hc fun q => (Disc.sqrt_one_sub_sq_pos (hs q q.2)).ne'

/-- The image of a point of the strip lies on the unit circle exactly when the point lies on one
of the two boundary lines. -/
theorem Disc.map_sq_add_sq_eq_one_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2)) ^ 2 + (p.2 / √(1 + p.2 ^ 2)) ^ 2 = 1 ↔
      (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := by
  rw [div_pow, div_pow, Disc.sq_sqrt_one_add_sq, ← add_div, div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    have h' : (p.1 : ℝ) * ((p.1 : ℝ) - 1) = 0 := by linear_combination h / 4
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> ring

/-- **The left edge.**  The image of a point of the strip lies on the open half of the unit
circle with negative first coordinate exactly when the point lies on the line over `0`. -/
theorem Disc.map_mem_left_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    (((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2)) : ℝ × ℝ) ∈
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1 ∧ q.1 < 0} ↔ (p.1 : ℝ) = 0 := by
  have hs := Disc.sqrt_one_add_sq_pos p.2
  show ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2)) ^ 2 + (p.2 / √(1 + p.2 ^ 2)) ^ 2 = 1 ∧
    (2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2) < 0 ↔ _
  rw [Disc.map_sq_add_sq_eq_one_iff, div_neg_iff]
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · exact h
    · exact h
    · linarith [h'.1, h'.2]
    · linarith [h'.1, h'.2]
  · intro h
    exact ⟨Or.inl h, Or.inr ⟨by linarith, hs⟩⟩

/-- **The right edge.**  The image of a point of the strip lies on the open half of the unit
circle with positive first coordinate exactly when the point lies on the line over `1`. -/
theorem Disc.map_mem_right_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    (((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2)) : ℝ × ℝ) ∈
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1 ∧ 0 < q.1} ↔ (p.1 : ℝ) = 1 := by
  have hs := Disc.sqrt_one_add_sq_pos p.2
  show ((2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2)) ^ 2 + (p.2 / √(1 + p.2 ^ 2)) ^ 2 = 1 ∧
    0 < (2 * (p.1 : ℝ) - 1) / √(1 + p.2 ^ 2) ↔ _
  rw [Disc.map_sq_add_sq_eq_one_iff, div_pos_iff]
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · linarith [h'.1, h'.2]
    · linarith [h'.1, h'.2]
    · exact h
    · exact h
  · intro h
    exact ⟨Or.inr h, Or.inl ⟨by linarith, hs⟩⟩

/-- **The levels increase.**  The second coordinate `y / √(1 + y²)` of the image of a point
`(x, y)` of the strip is a strictly increasing function of `y`: a higher horizontal segment of
the strip goes to a higher horizontal chord of the disc. -/
theorem Disc.strictMono_map_snd : StrictMono fun y : ℝ => y / √(1 + y ^ 2) := by
  have key : ∀ y y' : ℝ, 0 ≤ y → y < y' → y / √(1 + y ^ 2) < y' / √(1 + y' ^ 2) := by
    intro y y' h0 h
    have hs := Disc.sqrt_one_add_sq_pos y
    have hs' := Disc.sqrt_one_add_sq_pos y'
    rw [div_lt_div_iff₀ hs hs']
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hs.le) ?_
    rw [mul_pow, mul_pow, Disc.sq_sqrt_one_add_sq, Disc.sq_sqrt_one_add_sq]
    nlinarith
  have hodd : ∀ y : ℝ, -y / √(1 + (-y) ^ 2) = -(y / √(1 + y ^ 2)) := fun y => by
    rw [neg_sq, neg_div]
  intro y y' h
  show y / √(1 + y ^ 2) < y' / √(1 + y' ^ 2)
  rcases le_or_gt 0 y with h0 | h0
  · exact key y y' h0 h
  · rcases le_or_gt y' 0 with h1 | h1
    · have := key (-y') (-y) (by linarith) (by linarith)
      rw [hodd, hodd] at this
      linarith
    · have h2 : y / √(1 + y ^ 2) < 0 := div_neg_of_neg_of_pos h0 (Disc.sqrt_one_add_sq_pos y)
      have h3 : 0 < y' / √(1 + y' ^ 2) := div_pos h1 (Disc.sqrt_one_add_sq_pos y')
      linarith

/-- The closed unit disc of the plane is closed. -/
theorem Disc.isClosed : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
  isClosed_le (by fun_prop) continuous_const

/-- **A pole of the disc is a limit of points of its axis.**  For `s = 1` or `s = -1`, a set that
contains the points `(0, s t)`, `0 ≤ t < 1`, of the vertical radius has the pole `(0, s)` in
its closure. -/
theorem Disc.pole_mem_closure {s : ℝ} {A : Set (ℝ × ℝ)}
    (hA : ∀ t : ℝ, 0 ≤ t → t < 1 → ((0 : ℝ), s * t) ∈ A) : ((0 : ℝ), s) ∈ closure A := by
  refine mem_closure_of_tendsto (f := fun n : ℕ => ((0 : ℝ), s * (1 - 1 / ((n : ℝ) + 1))))
    (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun n => ?_)
  · have h1 : Filter.Tendsto (fun n : ℕ => s * (1 - 1 / ((n : ℝ) + 1))) Filter.atTop
        (nhds (s * (1 - 0))) :=
      (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).const_mul s
    rw [sub_zero, mul_one] at h1
    exact tendsto_const_nhds.prodMk_nhds h1
  · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact hA _ (by linarith) (by linarith)

/-- **The disc without a pole is convex.**  For `s = 1` or `s = -1`, the closed unit disc without
the point `(0, s)` is convex: the pole is an extreme point of the disc. -/
theorem Disc.convex_sdiff_pole {s : ℝ} (hs : s ^ 2 = 1) :
    Convex ℝ ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} \ {(0, s)}) := by
  intro p hp q hq a b ha hb hab
  have hp1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
  have hq1 : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq.1
  refine ⟨?_, fun h => ?_⟩
  · show (a • p + b • q).1 ^ 2 + (a • p + b • q).2 ^ 2 ≤ 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2), mul_nonneg ha hb]
  · have h2 : a * p.2 + b * q.2 = s := by simpa using congrArg Prod.snd h
    have h1 : a * p.1 + b * q.1 = 0 := by simpa using congrArg Prod.fst h
    have hp2 : s * p.2 ≤ 1 := by
      nlinarith [sq_nonneg p.1, sq_nonneg (s * p.2 - 1), sq_nonneg (s - p.2)]
    have hq2 : s * q.2 ≤ 1 := by
      nlinarith [sq_nonneg q.1, sq_nonneg (s * q.2 - 1), sq_nonneg (s - q.2)]
    have h3 : a * (s * p.2) + b * (s * q.2) = 1 := by
      rw [← hs]
      linear_combination s * h2
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      rw [← ha0, hb1] at h1 h2
      exact hq.2 (Prod.ext (by simpa using h1) (by simpa using h2))
    · have hp3 : s * p.2 = 1 := by nlinarith
      have hp4 : p.2 = s := by
        have : s * (s * p.2) = s * 1 := by rw [hp3]
        rw [← mul_assoc, ← sq, hs, one_mul, mul_one] at this
        exact this
      have hp5 : p.1 = 0 := by
        rw [hp4, hs] at hp1
        nlinarith
      exact hp.2 (Prod.ext hp5 hp4)

/-- The points of the tangle `Skein.Bigon.arcs.tangle 1 η μ` of parallel arcs: the bands over
the segments `[0, 1] × {j}` of the strip, `j < k`, the `j`-th at the height `j` with half-width
`1 / 4`. -/
theorem arcs_tangle_one_bands {k : ℕ} (η μ : Fin k → ℤˣ) :
    (arcs.tangle 1 η μ).1.1 =
      {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ | ∃ j : Fin k, q.1.2 = (j : ℕ) ∧ |q.2 - (j : ℕ)| ≤ 1 / 4} := by
  ext q
  have key := mem_bandSystemSet_band (fun j : Fin k => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
    (fun j => ((j : ℕ) : ℝ)) (fun i : Fin 0 => i.elim0) q
  refine key.trans (exists_congr fun j => and_congr_right fun _ => ?_)
  simp

/-- The ends of the tangle `Skein.Bigon.arcs.tangle 1 η μ` of parallel arcs: a family `e` of
sets is its family of ends when `e l` consists of the points of the `j`-th band over the line
over `0` with `η j = l` and over the line over `1` with `μ j = l`. -/
theorem arcs_tangle_one_ends {k : ℕ} (η μ : Fin k → ℤˣ)
    (e : ℤˣ → Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ))
    (he : ∀ l q, q ∈ e l ↔ ∃ j : Fin k, q.1.2 = (j : ℕ) ∧ |q.2 - (j : ℕ)| ≤ 1 / 4 ∧
      ((q.1.1 : ℝ) = 0 ∧ η j = l ∨ (q.1.1 : ℝ) = 1 ∧ μ j = l)) :
    (arcs.tangle 1 η μ).1.2 = e := by
  funext l
  ext q
  have key := mem_bandEnds_band (fun j : Fin k => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
    (fun j => ((j : ℕ) : ℝ)) (fun j e => bif e then μ j else η j) l q
  refine key.trans ((exists_congr fun j => and_congr_right fun _ => ?_).trans (he l q).symm)
  simp only [Units.val_one, Int.cast_one, one_mul, cond_false, cond_true]
  tauto

/-- **Parallel arcs with states at their ends are a stated tangle.**  Take the bands over the
segments `[0, 1] × {j}` of the strip, `j < k`, the `j`-th at the height `j` with half-width
`1 / 4`, and let the set `e l` consist of the points of the `j`-th band over the line over `0`
with `η j = l` and over the line over `1` with `μ j = l`.  Then the bands with the sets `e l` as
ends of state `l` are a stated tangle. -/
theorem isStatedTangle_of_ends {k : ℕ} (η μ : Fin k → ℤˣ)
    (e : ℤˣ → Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ))
    (he : ∀ l q, q ∈ e l ↔ ∃ j : Fin k, q.1.2 = (j : ℕ) ∧ |q.2 - (j : ℕ)| ≤ 1 / 4 ∧
      ((q.1.1 : ℝ) = 0 ∧ η j = l ∨ (q.1.1 : ℝ) = 1 ∧ μ j = l)) :
    IsStatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ
      {q | ∃ j : Fin k, q.1.2 = (j : ℕ) ∧ |q.2 - (j : ℕ)| ≤ 1 / 4} e := by
  rw [← arcs_tangle_one_bands η μ, ← arcs_tangle_one_ends η μ e he]
  exact (arcs.tangle 1 η μ).2

end Bigon

end Skein
