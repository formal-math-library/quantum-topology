/-
The grid diagram of genus one of the three-sphere with two basepoints: its four regions are
squares.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.CliffordTorusPoints
import Canon.Lemmas.HeegaardFloer.SphereCircles

/-!
# The grid diagram of genus one of the three-sphere with two basepoints

On the Clifford torus of the unit sphere of `ℂ × ℂ` take the two lower circles
`u ↦ (u / √2, e ^ (± i / 4) / √2)` and the two upper circles `u ↦ (e ^ (± i / 4) / √2, u / √2)`.
Every lower circle crosses every upper circle once. The four circles cut the torus into four
regions, one for every pair of signs of the two functions `√2 re p.1 - cos (1 / 4)` and
`√2 re p.2 - cos (1 / 4)`; every region is an open disc with one corner at each of the four
crossing points: a square. With two basepoints in two regions that differ in both signs, this
is a pointed Heegaard diagram of genus one with two basepoints, and the two other regions are
squares without basepoint.

## Main definitions

* `Manifold3.gridTorus`: the Clifford torus, the Heegaard surface of the diagram.
* `Manifold3.gridRegion s t`: the region of the signs `s` and `t`.
* `Manifold3.gridChart j i`: the chart of the torus at the crossing point of the upper circle
  `j` with the lower circle `i`.

## Main results

* `Manifold3.connectedComponentIn_grid`: the regions are the four sets `Manifold3.gridRegion`.
* `Manifold3.isPolygonRegion_gridRegion_iff`,
  `Manifold3.isPolygonRegion_connectedComponentIn_grid_iff`: every region is a polygon with `n`
  corners exactly for `n = 4`.
* `Manifold3.isPointedHeegaardDiagram_grid`: the pointed Heegaard diagram.
* `Manifold3.isNiceDiagram_grid`: the diagram is nice, for any set of basepoints.
* `Manifold3.notMem_gridRegion_one_one`: a region without basepoint.
-/

open Set Topology Metric Complex HeegaardFloer

namespace Manifold3

/-! ### Angles -/

/-- The two angles `1 / 4` and `-1 / 4` of the circles of the grid diagram. -/
noncomputable def gridAngle (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else -(1 / 4)

theorem gridAngle_cases (i : Fin 2) : gridAngle i = 1 / 4 ∨ gridAngle i = -(1 / 4) := by
  unfold gridAngle
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gridAngle_injective : Function.Injective gridAngle := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [gridAngle] at h ⊢ <;> linarith

theorem cos_gridAngle (i : Fin 2) : Real.cos (gridAngle i) = Real.cos (1 / 4) := by
  rcases gridAngle_cases i with h | h
  · rw [h]
  · rw [h, Real.cos_neg]

/-- The cosine is larger than `cos (1 / 4)` on the open interval from `-1 / 4` to `1 / 4`. -/
theorem cos_quarter_lt_of_abs_lt {x : ℝ} (hx : |x| < 1 / 4) : Real.cos (1 / 4) < Real.cos x := by
  have hpi := Real.pi_gt_three
  rw [← Real.cos_abs x]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) hx

/-- The cosine is smaller than `cos (1 / 4)` on the open interval from `1 / 4` to
`2 π - 1 / 4`. -/
theorem cos_lt_quarter_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (1 / 4 : ℝ) (2 * Real.pi - 1 / 4)) :
    Real.cos x < Real.cos (1 / 4) := by
  have hpi := Real.pi_gt_three
  by_cases h : x ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) h hx.1
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith [hx.2])

/-- Near `1 / 4` the cosine takes the value `cos (1 / 4)` only at `1 / 4`. -/
theorem cos_quarter_add_eq_iff {t : ℝ} (ht : |t| < 1 / 4) :
    Real.cos (1 / 4 + t) = Real.cos (1 / 4) ↔ t = 0 := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  constructor
  · intro h
    have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ h
    linarith
  · rintro rfl
    rw [add_zero]

/-- Near `1 / 4` the cosine decreases. -/
theorem mul_cos_quarter_add_neg {t : ℝ} (ht : |t| < 1 / 4) (h0 : t ≠ 0) :
    t * (Real.cos (1 / 4 + t) - Real.cos (1 / 4)) < 0 := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rcases lt_or_gt_of_ne h0 with h | h
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 1 / 4 + t) (y := 1 / 4) (by linarith)
      (by linarith) (by linarith)
    nlinarith
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 1 / 4) (y := 1 / 4 + t) (by norm_num)
      (by linarith) (by linarith)
    nlinarith

/-- Near an angle of the grid the cosine takes the value `cos (1 / 4)` only at that angle. -/
theorem cos_gridAngle_add_eq_iff (i : Fin 2) {t : ℝ} (ht : |t| < 1 / 4) :
    Real.cos (gridAngle i + t) = Real.cos (1 / 4) ↔ t = 0 := by
  rcases gridAngle_cases i with h | h
  · rw [h]
    exact cos_quarter_add_eq_iff ht
  · rw [h, show -(1 / 4 : ℝ) + t = -(1 / 4 + -t) by ring, Real.cos_neg,
      cos_quarter_add_eq_iff (by rwa [abs_neg]), neg_eq_zero]

/-- Near an angle of the grid, the sign of `cos - cos (1 / 4)` is opposite to the sign of the
angle times the increment. -/
theorem mul_cos_gridAngle_add_neg (i : Fin 2) {t : ℝ} (ht : |t| < 1 / 4) (h0 : t ≠ 0) :
    4 * gridAngle i * t * (Real.cos (gridAngle i + t) - Real.cos (1 / 4)) < 0 := by
  rcases gridAngle_cases i with h | h
  · rw [h]
    have := mul_cos_quarter_add_neg ht h0
    linarith
  · rw [h, show -(1 / 4 : ℝ) + t = -(1 / 4 + -t) by ring, Real.cos_neg]
    have := mul_cos_quarter_add_neg (t := -t) (by rwa [abs_neg]) (neg_ne_zero.2 h0)
    linarith

/-- The interval of the angles on the side `s` of the two circles: from `-1 / 4` to `1 / 4`
for `s = 1` and from `1 / 4` to `2 π - 1 / 4` otherwise. -/
noncomputable def gridInterval (s : ℝ) : Set ℝ :=
  if s = 1 then Ioo (-(1 / 4)) (1 / 4) else Ioo (1 / 4) (2 * Real.pi - 1 / 4)

theorem gridInterval_one : gridInterval 1 = Ioo (-(1 / 4)) (1 / 4) := if_pos rfl

theorem gridInterval_neg_one : gridInterval (-1) = Ioo (1 / 4) (2 * Real.pi - 1 / 4) :=
  if_neg (by norm_num)

/-- On the interval of the side `s` the function `cos - cos (1 / 4)` has the sign `s`. -/
theorem pos_of_mem_gridInterval {s x : ℝ} (hs : s = 1 ∨ s = -1) (hx : x ∈ gridInterval s) :
    0 < s * (Real.cos x - Real.cos (1 / 4)) := by
  rcases hs with rfl | rfl
  · rw [gridInterval_one] at hx
    have := cos_quarter_lt_of_abs_lt (abs_lt.2 ⟨hx.1, hx.2⟩)
    linarith
  · rw [gridInterval_neg_one] at hx
    have := cos_lt_quarter_of_mem_Ioo hx
    linarith

/-- An angle at which `cos - cos (1 / 4)` has the sign `s` lies in the interval of the side `s`
up to a multiple of `2 π`. -/
theorem exists_int_add_mem_gridInterval {s x : ℝ} (hs : s = 1 ∨ s = -1)
    (hx : 0 < s * (Real.cos x - Real.cos (1 / 4))) :
    ∃ k : ℤ, x + k * (2 * Real.pi) ∈ gridInterval s := by
  have hpi := Real.pi_gt_three
  obtain ⟨y, n, hy, rfl⟩ := exists_abs_le_pi_add_int_mul x
  rw [Real.cos_add_int_mul_two_pi] at hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  rcases hs with rfl | rfl
  · refine ⟨-n, ?_⟩
    rw [gridInterval_one]
    have hlt : |y| < 1 / 4 := by
      by_contra h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 1 / 4) (y := |y|) (by norm_num) hy
        (not_lt.1 h)
      rw [Real.cos_abs] at this
      linarith
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    push_cast
    exact ⟨by linarith, by linarith⟩
  · rw [gridInterval_neg_one]
    have hgt : 1 / 4 < |y| := by
      by_contra h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := |y|) (y := 1 / 4) (abs_nonneg y)
        (by linarith) (not_lt.1 h)
      rw [Real.cos_abs] at this
      linarith
    rcases lt_abs.1 hgt with h | h
    · refine ⟨-n, ?_⟩
      push_cast
      exact ⟨by linarith, by linarith⟩
    · refine ⟨-n + 1, ?_⟩
      push_cast
      exact ⟨by linarith, by linarith⟩

theorem four_mul_gridAngle_mul_self (i : Fin 2) : 4 * gridAngle i * (4 * gridAngle i) = 1 := by
  rcases gridAngle_cases i with h | h <;> rw [h] <;> norm_num

theorem abs_gridAngle (i : Fin 2) : |gridAngle i| = 1 / 4 := by
  rcases gridAngle_cases i with h | h <;> rw [h] <;> norm_num [abs_of_pos]

/-- An angle in `[-π, π]` with the cosine of `1 / 4` is one of the two angles of the grid. -/
theorem exists_gridAngle_eq {x : ℝ} (hx : |x| ≤ Real.pi)
    (h : Real.cos x = Real.cos (1 / 4)) : ∃ i, gridAngle i = x := by
  have hpi := Real.pi_gt_three
  rw [← Real.cos_abs] at h
  have h1 : |x| = 1 / 4 := Real.injOn_cos ⟨abs_nonneg _, hx⟩ ⟨by norm_num, by linarith⟩ h
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 h1 with h2 | h2
  · exact ⟨0, by rw [h2]; rfl⟩
  · exact ⟨1, by rw [h2]; rfl⟩

/-! ### The four circles -/

/-- The level function of the grid, `√2 re ζ - cos (1 / 4)`: on the Clifford torus its zeros in
the second coordinate are the points of the lower circles, and its zeros in the first
coordinate are the points of the upper circles. -/
noncomputable def gridLevel (ζ : ℂ) : ℝ := √2 * ζ.re - Real.cos (1 / 4)

theorem continuous_gridLevel : Continuous gridLevel :=
  (continuous_const.mul Complex.continuous_re).sub continuous_const

theorem gridLevel_exp_div (x : ℝ) :
    gridLevel (exp (x * I) / (√2 : ℝ)) = Real.cos x - Real.cos (1 / 4) := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [gridLevel, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  field_simp

theorem gridLevel_cliffordPoint_fst (z : ℂ) :
    gridLevel (cliffordPoint z : ℂ × ℂ).1 = Real.cos z.re - Real.cos (1 / 4) := by
  rw [cliffordPoint_fst, gridLevel_exp_div]

theorem gridLevel_cliffordPoint_snd (z : ℂ) :
    gridLevel (cliffordPoint z : ℂ × ℂ).2 = Real.cos z.im - Real.cos (1 / 4) := by
  rw [cliffordPoint_snd, gridLevel_exp_div]

/-- The Clifford torus of the unit sphere of `ℂ × ℂ`: the common boundary of the two solid tori
`‖p.1‖ ≤ ‖p.2‖` and `‖p.2‖ ≤ ‖p.1‖`, which is the Heegaard surface of the grid diagram. -/
abbrev gridTorus : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  {p | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩ {p | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}

variable {α β : Fin 2 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- The points of the lower circles of the grid are the points of the Clifford torus at which
the level of the second coordinate vanishes. -/
theorem mem_circleSet_grid_lower
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    p ∈ circleSet α ↔ p ∈ gridTorus ∧ gridLevel (p : ℂ × ℂ).2 = 0 := by
  constructor
  · intro h
    obtain ⟨i, u, rfl⟩ := mem_circleSet.1 h
    refine ⟨cliffordTorus_mem_inter (hα i u), ?_⟩
    rw [hα, Circle.coe_exp, gridLevel_exp_div, cos_gridAngle, sub_self]
  · rintro ⟨hp, h0⟩
    obtain ⟨z, -, hz, rfl⟩ := exists_cliffordPoint_eq_of_abs_le hp
    rw [gridLevel_cliffordPoint_snd, sub_eq_zero] at h0
    obtain ⟨i, hi⟩ := exists_gridAngle_eq hz h0
    refine mem_circleSet.2 ⟨i, Circle.exp z.re, Subtype.ext ?_⟩
    rw [hα]
    refine Prod.ext ?_ ?_ <;>
      simp only [cliffordPoint_fst, cliffordPoint_snd, Circle.coe_exp, hi]

/-- The points of the upper circles of the grid are the points of the Clifford torus at which
the level of the first coordinate vanishes. -/
theorem mem_circleSet_grid_upper
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    p ∈ circleSet β ↔ p ∈ gridTorus ∧ gridLevel (p : ℂ × ℂ).1 = 0 := by
  constructor
  · intro h
    obtain ⟨j, u, rfl⟩ := mem_circleSet.1 h
    refine ⟨cliffordTorus_mem_inter (hβ j u), ?_⟩
    rw [hβ, Circle.coe_exp, gridLevel_exp_div, cos_gridAngle, sub_self]
  · rintro ⟨hp, h0⟩
    obtain ⟨z, hz, -, rfl⟩ := exists_cliffordPoint_eq_of_abs_le hp
    rw [gridLevel_cliffordPoint_fst, sub_eq_zero] at h0
    obtain ⟨j, hj⟩ := exists_gridAngle_eq hz h0
    refine mem_circleSet.2 ⟨j, Circle.exp z.im, Subtype.ext ?_⟩
    rw [hβ]
    refine Prod.ext ?_ ?_ <;>
      simp only [cliffordPoint_fst, cliffordPoint_snd, Circle.coe_exp, hj]

/-- The crossing points of the grid are the four points whose two angles are angles of the
grid. -/
theorem mem_circleSet_inter_circleSet_grid
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    p ∈ circleSet α ∩ circleSet β ↔ ∃ j i, p = cliffordPoint ⟨gridAngle j, gridAngle i⟩ := by
  rw [mem_inter_iff, mem_circleSet_grid_lower hα, mem_circleSet_grid_upper hβ]
  constructor
  · rintro ⟨⟨hp, h2⟩, -, h1⟩
    obtain ⟨z, hz1, hz2, rfl⟩ := exists_cliffordPoint_eq_of_abs_le hp
    rw [gridLevel_cliffordPoint_fst, sub_eq_zero] at h1
    rw [gridLevel_cliffordPoint_snd, sub_eq_zero] at h2
    obtain ⟨j, hj⟩ := exists_gridAngle_eq hz1 h1
    obtain ⟨i, hi⟩ := exists_gridAngle_eq hz2 h2
    exact ⟨j, i, by rw [hj, hi]⟩
  · rintro ⟨j, i, rfl⟩
    refine ⟨⟨cliffordPoint_mem _, ?_⟩, cliffordPoint_mem _, ?_⟩
    · rw [gridLevel_cliffordPoint_snd]
      exact sub_eq_zero.2 (cos_gridAngle i)
    · rw [gridLevel_cliffordPoint_fst]
      exact sub_eq_zero.2 (cos_gridAngle j)

/-! ### The four regions -/

/-- The region of the grid on the side `s` of the upper circles and on the side `t` of the
lower circles, for two signs `s` and `t`. -/
def gridRegion (s t : ℝ) : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  {p | p ∈ gridTorus ∧ 0 < s * gridLevel (p : ℂ × ℂ).1 ∧ 0 < t * gridLevel (p : ℂ × ℂ).2}

/-- The open rectangle of the angle plane over a region of the grid. -/
def gridRect (s t : ℝ) : Set ℂ := {z | z.re ∈ gridInterval s ∧ z.im ∈ gridInterval t}

theorem isOpen_gridInterval (s : ℝ) : IsOpen (gridInterval s) := by
  unfold gridInterval
  split_ifs <;> exact isOpen_Ioo

theorem convex_gridInterval (s : ℝ) : Convex ℝ (gridInterval s) := by
  unfold gridInterval
  split_ifs <;> exact convex_Ioo _ _

theorem gridInterval_nonempty (s : ℝ) : (gridInterval s).Nonempty := by
  have hpi := Real.pi_gt_three
  unfold gridInterval
  split_ifs
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by linarith⟩

theorem isOpen_gridRect (s t : ℝ) : IsOpen (gridRect s t) :=
  ((isOpen_gridInterval s).preimage Complex.continuous_re).inter
    ((isOpen_gridInterval t).preimage Complex.continuous_im)

theorem convex_gridRect (s t : ℝ) : Convex ℝ (gridRect s t) :=
  ((convex_gridInterval s).linear_preimage Complex.reLm).inter
    ((convex_gridInterval t).linear_preimage Complex.imLm)

theorem gridRect_nonempty (s t : ℝ) : (gridRect s t).Nonempty := by
  obtain ⟨x, hx⟩ := gridInterval_nonempty s
  obtain ⟨y, hy⟩ := gridInterval_nonempty t
  exact ⟨⟨x, y⟩, hx, hy⟩

/-- A region of the grid is the image of its rectangle under the angle coordinates. -/
theorem gridRegion_eq_image {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    gridRegion s t = cliffordPoint '' gridRect s t := by
  ext p
  constructor
  · rintro ⟨hp, h1, h2⟩
    obtain ⟨z, -, -, rfl⟩ := exists_cliffordPoint_eq hp
    rw [gridLevel_cliffordPoint_fst] at h1
    rw [gridLevel_cliffordPoint_snd] at h2
    obtain ⟨k, hk⟩ := exists_int_add_mem_gridInterval hs h1
    obtain ⟨l, hl⟩ := exists_int_add_mem_gridInterval ht h2
    exact ⟨⟨z.re + k * (2 * Real.pi), z.im + l * (2 * Real.pi)⟩, ⟨hk, hl⟩,
      cliffordPoint_eq_of ⟨k, rfl⟩ ⟨l, rfl⟩⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨cliffordPoint_mem z, ?_, ?_⟩
    · rw [gridLevel_cliffordPoint_fst]
      exact pos_of_mem_gridInterval hs h1
    · rw [gridLevel_cliffordPoint_snd]
      exact pos_of_mem_gridInterval ht h2

theorem isPreconnected_gridRegion {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    IsPreconnected (gridRegion s t) := by
  rw [gridRegion_eq_image hs ht]
  exact (convex_gridRect s t).isPreconnected.image _ continuous_cliffordPoint.continuousOn

theorem gridRegion_nonempty {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (gridRegion s t).Nonempty := by
  rw [gridRegion_eq_image hs ht]
  exact (gridRect_nonempty s t).image _

/-- Two regions of the grid with a common point have the same signs. -/
theorem eq_of_mem_gridRegion {s t s' t' : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1)
    {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} (hp : p ∈ gridRegion s t)
    (hp' : p ∈ gridRegion s' t') : s = s' ∧ t = t' := by
  obtain ⟨-, h1, h2⟩ := hp
  obtain ⟨-, h1', h2'⟩ := hp'
  constructor
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | linarith
  · rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> first | rfl | linarith

/-- The regions of the grid lie on the Clifford torus off the four circles. -/
theorem gridRegion_subset
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {s t : ℝ} : gridRegion s t ⊆ gridTorus \ (circleSet α ∪ circleSet β) := by
  rintro p ⟨hp, h1, h2⟩
  refine ⟨hp, ?_⟩
  rintro (h | h)
  · rw [((mem_circleSet_grid_lower hα p).1 h).2, mul_zero] at h2
    exact lt_irrefl _ h2
  · rw [((mem_circleSet_grid_upper hβ p).1 h).2, mul_zero] at h1
    exact lt_irrefl _ h1

/-- Every point of the Clifford torus off the four circles lies in a region of the grid. -/
theorem exists_mem_gridRegion
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hp : p ∈ gridTorus \ (circleSet α ∪ circleSet β)) :
    ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ p ∈ gridRegion s t := by
  have h1 : gridLevel (p : ℂ × ℂ).1 ≠ 0 := fun h =>
    hp.2 (Or.inr ((mem_circleSet_grid_upper hβ p).2 ⟨hp.1, h⟩))
  have h2 : gridLevel (p : ℂ × ℂ).2 ≠ 0 := fun h =>
    hp.2 (Or.inl ((mem_circleSet_grid_lower hα p).2 ⟨hp.1, h⟩))
  have key : ∀ x : ℝ, x ≠ 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * x := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨s, hs, hs'⟩ := key _ h1
  obtain ⟨t, ht, ht'⟩ := key _ h2
  exact ⟨s, t, hs, ht, hp.1, hs', ht'⟩

/-- A connected subset of `T \ C` that is cut out in `T \ C` by the positivity of two
continuous functions without zeros on `T \ C` is a connected component of `T \ C`. -/
theorem connectedComponentIn_eq_of_pos {X : Type*} [TopologicalSpace X] {T C R : Set X}
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x ∈ T \ C, f x ≠ 0)
    (hg0 : ∀ x ∈ T \ C, g x ≠ 0) (hR : ∀ x, x ∈ R ↔ x ∈ T \ C ∧ 0 < f x ∧ 0 < g x)
    (hRc : IsPreconnected R) {y : X} (hy : y ∈ R) : connectedComponentIn (T \ C) y = R := by
  have hsub : R ⊆ T \ C := fun x hx => ((hR x).1 hx).1
  refine Subset.antisymm (fun x hx => ?_) (hRc.subset_connectedComponentIn hy hsub)
  have hpre : IsPreconnected (connectedComponentIn (T \ C) y) :=
    isPreconnected_connectedComponentIn
  have hcsub := connectedComponentIn_subset (T \ C) y
  have hyc : y ∈ connectedComponentIn (T \ C) y := mem_connectedComponentIn (hsub hy)
  exact (hR x).2 ⟨hcsub hx,
    pos_of_isPreconnected_of_ne_zero hpre hf.continuousOn (fun x hx => hf0 x (hcsub hx)) hyc hx
      ((hR y).1 hy).2.1,
    pos_of_isPreconnected_of_ne_zero hpre hg.continuousOn (fun x hx => hg0 x (hcsub hx)) hyc hx
      ((hR y).1 hy).2.2⟩

/-- The regions of the grid are the connected components of the Clifford torus without the
four circles. -/
theorem connectedComponentIn_grid
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈ gridRegion s t) :
    connectedComponentIn (gridTorus \ (circleSet α ∪ circleSet β)) y = gridRegion s t := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  refine connectedComponentIn_eq_of_pos
    (f := fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => s * gridLevel (p : ℂ × ℂ).1)
    (g := fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => t * gridLevel (p : ℂ × ℂ).2)
    ?_ ?_ ?_ ?_ ?_ (isPreconnected_gridRegion hs ht) hy
  · exact continuous_const.mul
      (continuous_gridLevel.comp (continuous_fst.comp continuous_subtype_val))
  · exact continuous_const.mul
      (continuous_gridLevel.comp (continuous_snd.comp continuous_subtype_val))
  · exact fun x hx h => hx.2 (Or.inr ((mem_circleSet_grid_upper hβ x).2
      ⟨hx.1, (mul_eq_zero.1 h).resolve_left hs0⟩))
  · exact fun x hx h => hx.2 (Or.inl ((mem_circleSet_grid_lower hα x).2
      ⟨hx.1, (mul_eq_zero.1 h).resolve_left ht0⟩))
  · exact fun x => ⟨fun hx => ⟨gridRegion_subset hα hβ hx, hx.2.1, hx.2.2⟩,
      fun hx => ⟨hx.1.1, hx.2.1, hx.2.2⟩⟩

/-! ### The two pieces of the torus cut along one family of circles -/

/-- The points of the Clifford torus on the side `t` of the lower circles of the grid. -/
def gridBandLower (t : ℝ) : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  {p | p ∈ gridTorus ∧ 0 < t * gridLevel (p : ℂ × ℂ).2}

/-- The points of the Clifford torus on the side `s` of the upper circles of the grid. -/
def gridBandUpper (s : ℝ) : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
  {p | p ∈ gridTorus ∧ 0 < s * gridLevel (p : ℂ × ℂ).1}

theorem isPreconnected_gridBandLower {t : ℝ} (ht : t = 1 ∨ t = -1) :
    IsPreconnected (gridBandLower t) := by
  have h : gridBandLower t = cliffordPoint '' {z | z.im ∈ gridInterval t} := by
    ext p
    constructor
    · rintro ⟨hp, h2⟩
      obtain ⟨z, -, -, rfl⟩ := exists_cliffordPoint_eq hp
      rw [gridLevel_cliffordPoint_snd] at h2
      obtain ⟨l, hl⟩ := exists_int_add_mem_gridInterval ht h2
      exact ⟨⟨z.re, z.im + l * (2 * Real.pi)⟩, hl, cliffordPoint_eq_of ⟨0, by simp⟩ ⟨l, rfl⟩⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨cliffordPoint_mem z, ?_⟩
      rw [gridLevel_cliffordPoint_snd]
      exact pos_of_mem_gridInterval ht hz
  rw [h]
  exact ((convex_gridInterval t).linear_preimage Complex.imLm).isPreconnected.image _
    continuous_cliffordPoint.continuousOn

theorem isPreconnected_gridBandUpper {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsPreconnected (gridBandUpper s) := by
  have h : gridBandUpper s = cliffordPoint '' {z | z.re ∈ gridInterval s} := by
    ext p
    constructor
    · rintro ⟨hp, h1⟩
      obtain ⟨z, -, -, rfl⟩ := exists_cliffordPoint_eq hp
      rw [gridLevel_cliffordPoint_fst] at h1
      obtain ⟨k, hk⟩ := exists_int_add_mem_gridInterval hs h1
      exact ⟨⟨z.re + k * (2 * Real.pi), z.im⟩, hk, cliffordPoint_eq_of ⟨k, rfl⟩ ⟨0, by simp⟩⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨cliffordPoint_mem z, ?_⟩
      rw [gridLevel_cliffordPoint_fst]
      exact pos_of_mem_gridInterval hs hz
  rw [h]
  exact ((convex_gridInterval s).linear_preimage Complex.reLm).isPreconnected.image _
    continuous_cliffordPoint.continuousOn

/-- The two sides of the lower circles are the connected components of the Clifford torus
without the lower circles. -/
theorem connectedComponentIn_grid_lower
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    {t : ℝ} (ht : t = 1 ∨ t = -1) {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈ gridBandLower t) :
    connectedComponentIn (gridTorus \ circleSet α) y = gridBandLower t := by
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  refine connectedComponentIn_eq_of_pos
    (f := fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => t * gridLevel (p : ℂ × ℂ).2)
    (g := fun _ => 1) ?_ continuous_const ?_ (fun _ _ => one_ne_zero) ?_
    (isPreconnected_gridBandLower ht) hy
  · exact continuous_const.mul
      (continuous_gridLevel.comp (continuous_snd.comp continuous_subtype_val))
  · exact fun x hx h => hx.2 ((mem_circleSet_grid_lower hα x).2
      ⟨hx.1, (mul_eq_zero.1 h).resolve_left ht0⟩)
  · refine fun x => ⟨fun hx => ⟨⟨hx.1, fun h => ?_⟩, hx.2, one_pos⟩, fun hx => ⟨hx.1.1, hx.2.1⟩⟩
    have h2 := hx.2
    rw [((mem_circleSet_grid_lower hα x).1 h).2, mul_zero] at h2
    exact lt_irrefl _ h2

/-- The two sides of the upper circles are the connected components of the Clifford torus
without the upper circles. -/
theorem connectedComponentIn_grid_upper
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈ gridBandUpper s) :
    connectedComponentIn (gridTorus \ circleSet β) y = gridBandUpper s := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine connectedComponentIn_eq_of_pos
    (f := fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => s * gridLevel (p : ℂ × ℂ).1)
    (g := fun _ => 1) ?_ continuous_const ?_ (fun _ _ => one_ne_zero) ?_
    (isPreconnected_gridBandUpper hs) hy
  · exact continuous_const.mul
      (continuous_gridLevel.comp (continuous_fst.comp continuous_subtype_val))
  · exact fun x hx h => hx.2 ((mem_circleSet_grid_upper hβ x).2
      ⟨hx.1, (mul_eq_zero.1 h).resolve_left hs0⟩)
  · refine fun x => ⟨fun hx => ⟨⟨hx.1, fun h => ?_⟩, hx.2, one_pos⟩, fun hx => ⟨hx.1.1, hx.2.1⟩⟩
    have h1 := hx.2
    rw [((mem_circleSet_grid_upper hβ x).1 h).2, mul_zero] at h1
    exact lt_irrefl _ h1

/-- With one basepoint in the region of the signs `(1, -1)` and one in the region of the signs
`(-1, 1)`, every connected component of the Clifford torus without the lower circles holds
exactly one basepoint. -/
theorem existsUnique_mem_connectedComponentIn_grid_lower
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    {w : Fin 2 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw0 : w 0 ∈ gridRegion 1 (-1)) (hw1 : w 1 ∈ gridRegion (-1) 1)
    {x : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} (hx : x ∈ gridTorus \ circleSet α) :
    ∃! i, w i ∈ connectedComponentIn (gridTorus \ circleSet α) x := by
  have h2 : gridLevel (x : ℂ × ℂ).2 ≠ 0 := fun h =>
    hx.2 ((mem_circleSet_grid_lower hα x).2 ⟨hx.1, h⟩)
  have e0 := hw0.2.2
  have e1 := hw1.2.2
  rcases lt_or_gt_of_ne h2 with h | h
  · rw [connectedComponentIn_grid_lower hα (Or.inr rfl) (y := x) ⟨hx.1, by linarith⟩]
    refine ⟨0, ⟨hw0.1, e0⟩, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => rfl
    | 1, hi => exact absurd hi.2 (by linarith)
  · rw [connectedComponentIn_grid_lower hα (Or.inl rfl) (y := x) ⟨hx.1, by linarith⟩]
    refine ⟨1, ⟨hw1.1, e1⟩, fun i hi => ?_⟩
    match i, hi with
    | 0, hi => exact absurd hi.2 (by linarith)
    | 1, _ => rfl

/-- With one basepoint in the region of the signs `(1, -1)` and one in the region of the signs
`(-1, 1)`, every connected component of the Clifford torus without the upper circles holds
exactly one basepoint. -/
theorem existsUnique_mem_connectedComponentIn_grid_upper
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {w : Fin 2 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw0 : w 0 ∈ gridRegion 1 (-1)) (hw1 : w 1 ∈ gridRegion (-1) 1)
    {x : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} (hx : x ∈ gridTorus \ circleSet β) :
    ∃! i, w i ∈ connectedComponentIn (gridTorus \ circleSet β) x := by
  have h1 : gridLevel (x : ℂ × ℂ).1 ≠ 0 := fun h =>
    hx.2 ((mem_circleSet_grid_upper hβ x).2 ⟨hx.1, h⟩)
  have e0 := hw0.2.1
  have e1 := hw1.2.1
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [connectedComponentIn_grid_upper hβ (Or.inr rfl) (y := x) ⟨hx.1, by linarith⟩]
    refine ⟨1, ⟨hw1.1, e1⟩, fun i hi => ?_⟩
    match i, hi with
    | 0, hi => exact absurd hi.2 (by linarith)
    | 1, _ => rfl
  · rw [connectedComponentIn_grid_upper hβ (Or.inl rfl) (y := x) ⟨hx.1, by linarith⟩]
    refine ⟨0, ⟨hw0.1, e0⟩, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => rfl
    | 1, hi => exact absurd hi.2 (by linarith)

/-! ### The regions are open discs -/

/-- The image of a convex open set of the angle plane under the angle coordinates is an open
disc, as soon as the angle coordinates are injective on a compact set around it. -/
theorem nonempty_homeomorph_cliffordPoint_image_of_injOn {Q K : Set ℂ} (hQo : IsOpen Q)
    (hQc : Convex ℝ Q) (hQne : Q.Nonempty) (hK : IsCompact K) (hQK : Q ⊆ K)
    (hinj : InjOn cliffordPoint K) :
    Nonempty (↥(cliffordPoint '' Q) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) := by
  have hemb : Topology.IsEmbedding (fun z : ↥Q => cliffordPoint (z : ℂ)) := by
    have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
    have h1 : Topology.IsClosedEmbedding (fun z : ↥K => cliffordPoint (z : ℂ)) :=
      (continuous_cliffordPoint.comp continuous_subtype_val).isClosedEmbedding
        fun z w h => Subtype.ext (hinj z.2 w.2 h)
    exact h1.isEmbedding.comp (Topology.IsEmbedding.inclusion hQK)
  have hrange : range (fun z : ↥Q => cliffordPoint (z : ℂ)) = cliffordPoint '' Q := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hQc
    (by rwa [hQo.interior_eq]) (hK.isBounded.subset hQK)
  rw [hQo.interior_eq] at he
  exact ⟨((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm).trans
    ((e.image Q).trans (Homeomorph.setCongr he))⟩

/-- The closed interval of the angles on the side `s` of the two circles. -/
noncomputable def gridIcc (s : ℝ) : Set ℝ :=
  if s = 1 then Icc (-(1 / 4)) (1 / 4) else Icc (1 / 4) (2 * Real.pi - 1 / 4)

theorem gridInterval_subset_gridIcc (s : ℝ) : gridInterval s ⊆ gridIcc s := by
  unfold gridInterval gridIcc
  split_ifs <;> exact Ioo_subset_Icc_self

theorem isCompact_gridIcc (s : ℝ) : IsCompact (gridIcc s) := by
  unfold gridIcc
  split_ifs <;> exact isCompact_Icc

theorem abs_sub_lt_of_mem_gridIcc {s x y : ℝ} (hx : x ∈ gridIcc s) (hy : y ∈ gridIcc s) :
    |x - y| < 2 * Real.pi := by
  have hpi := Real.pi_gt_three
  unfold gridIcc at hx hy
  split_ifs at hx hy <;> exact abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- Every region of the grid is an open disc. -/
theorem nonempty_homeomorph_gridRegion {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    Nonempty (↥(gridRegion s t) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) := by
  rw [gridRegion_eq_image hs ht]
  refine nonempty_homeomorph_cliffordPoint_image_of_injOn (K := gridIcc s ×ℂ gridIcc t)
    (isOpen_gridRect s t) (convex_gridRect s t) (gridRect_nonempty s t)
    ((isCompact_gridIcc s).reProdIm (isCompact_gridIcc t))
    (fun z hz => ⟨gridInterval_subset_gridIcc s hz.1, gridInterval_subset_gridIcc t hz.2⟩) ?_
  intro z hz z' hz' h
  exact (eq_of_cliffordPoint_eq h.symm (abs_sub_lt_of_mem_gridIcc hz'.1 hz.1)
    (abs_sub_lt_of_mem_gridIcc hz'.2 hz.2)).symm

/-! ### Crossing charts -/

/-- The frame of the angle plane around the crossing point of the upper circle `j` with the
lower circle `i`: the similarity `z ↦ (gridAngle j, gridAngle i) + z / 4`. -/
noncomputable def gridFrame (j i : Fin 2) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (1 / 4 : ℂ) (by norm_num)).trans
    (Homeomorph.addLeft (⟨gridAngle j, gridAngle i⟩ : ℂ))

theorem gridFrame_apply (j i : Fin 2) (z : ℂ) :
    gridFrame j i z = (⟨gridAngle j, gridAngle i⟩ : ℂ) + 1 / 4 * z := rfl

theorem gridFrame_re (j i : Fin 2) (z : ℂ) : (gridFrame j i z).re = gridAngle j + z.re / 4 := by
  rw [gridFrame_apply]
  simp
  ring

theorem gridFrame_im (j i : Fin 2) (z : ℂ) : (gridFrame j i z).im = gridAngle i + z.im / 4 := by
  rw [gridFrame_apply]
  simp
  ring

theorem norm_gridFrame_lt (j i : Fin 2) {z : ℂ} (hz : ‖z‖ < 1) : ‖gridFrame j i z‖ < 1 := by
  rw [gridFrame_apply]
  have h1 : ‖(⟨gridAngle j, gridAngle i⟩ : ℂ)‖ ≤ 1 / 4 + 1 / 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_gridAngle, abs_gridAngle]
  have h2 : ‖(1 / 4 : ℂ) * z‖ = ‖z‖ / 4 := by
    rw [norm_mul]
    norm_num
    ring
  linarith [norm_add_le (⟨gridAngle j, gridAngle i⟩ : ℂ) (1 / 4 * z)]

/-- The chart of the Clifford torus around the crossing point of the upper circle `j` with the
lower circle `i`. -/
noncomputable def gridChart (j i : Fin 2) : OpenPartialHomeomorph ↥gridTorus ℂ :=
  cliffordChartComp (gridFrame j i)

theorem gridChart_symm_apply (j i : Fin 2) (z : ℂ) :
    (((gridChart j i).symm z :) : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) =
      cliffordPoint (gridFrame j i z) := rfl

/-- The charts of the grid are crossing charts of the lower and the upper circles. -/
theorem isCrossingChart_gridChart
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    (j i : Fin 2) :
    IsCrossingChart gridTorus (circleSet α) (circleSet β)
      (cliffordPoint ⟨gridAngle j, gridAngle i⟩) (gridChart j i) := by
  refine ⟨cliffordChartComp_target fun z hz =>
    mem_ball_zero_iff.2 (norm_gridFrame_lt j i (mem_ball_zero_iff.1 hz)), ?_, fun z hz => ?_⟩
  · rw [gridChart_symm_apply, gridFrame_apply, mul_zero, add_zero]
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hre : |z.re / 4| < 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_re_le_norm z]
    have him : |z.im / 4| < 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_im_le_norm z]
    rw [gridChart_symm_apply, mem_circleSet_grid_lower hα, mem_circleSet_grid_upper hβ,
      gridLevel_cliffordPoint_snd, gridLevel_cliffordPoint_fst, gridFrame_im, gridFrame_re,
      sub_eq_zero, sub_eq_zero, cos_gridAngle_add_eq_iff i him, cos_gridAngle_add_eq_iff j hre]
    exact ⟨⟨fun h => by linarith [h.2], fun h => ⟨cliffordPoint_mem _, by rw [h, zero_div]⟩⟩,
      ⟨fun h => by linarith [h.2], fun h => ⟨cliffordPoint_mem _, by rw [h, zero_div]⟩⟩⟩

/-! ### The corners of the regions -/

/-- Near an angle of the grid, on the side `ε` of it, the function `cos - cos (1 / 4)` has the
sign opposite to `ε` times the sign of the angle. -/
theorem pos_of_pos_mul_gridAngle (k : Fin 2) {ε r : ℝ} (hr : |r| < 1) (h : 0 < ε * r) :
    0 < -(4 * gridAngle k * ε) * (Real.cos (gridAngle k + r / 4) - Real.cos (1 / 4)) := by
  have hr4 : |r / 4| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hr0 : r / 4 ≠ 0 := by
    intro h0
    have : r = 0 := by linarith
    rw [this, mul_zero] at h
    exact lt_irrefl _ h
  have key := mul_cos_gridAngle_add_neg k hr4 hr0
  by_contra hcon
  rw [not_lt] at hcon
  have hε : ε ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact lt_irrefl _ h
  have h2 := mul_nonneg (neg_nonneg.2 hcon) h.le
  have h3 := mul_neg_of_pos_of_neg (mul_self_pos.2 hε) key
  linarith

/-- The quarter `m` of the chart of the grid at a crossing point lies in the region of the grid
whose signs are given by the signs of the two angles of the crossing point and by the
quarter. -/
theorem cornerSet_gridChart_subset (j i : Fin 2) (m : ZMod 4) :
    cornerSet (gridChart j i) m ⊆
      gridRegion (-(4 * gridAngle j * (-1) ^ ((m.val + 1) / 2)))
        (-(4 * gridAngle i * (-1) ^ (m.val / 2))) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz1, hre, him⟩ := (mem_sector_iff m z).1 hz
  change cliffordPoint (gridFrame j i z) ∈ _
  refine ⟨cliffordPoint_mem _, ?_, ?_⟩
  · rw [gridLevel_cliffordPoint_fst, gridFrame_re]
    exact pos_of_pos_mul_gridAngle j (lt_of_le_of_lt (abs_re_le_norm z) hz1) hre
  · rw [gridLevel_cliffordPoint_snd, gridFrame_im]
    exact pos_of_pos_mul_gridAngle i (lt_of_le_of_lt (abs_im_le_norm z) hz1) him

/-- Every pair of signs is the pair of signs of a quarter. -/
theorem exists_quarter_sign {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ m : ZMod 4, (-1 : ℝ) ^ ((m.val + 1) / 2) = a ∧ (-1 : ℝ) ^ (m.val / 2) = b := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num [h3], by norm_num [h3]⟩
  · exact ⟨1, by norm_num [h1], by norm_num [h1]⟩
  · exact ⟨2, by norm_num [h2], by norm_num [h2]⟩

/-- A quarter is determined by its pair of signs. -/
theorem quarter_eq_of_sign_eq {m m' : ZMod 4}
    (h : (-1 : ℝ) ^ ((m.val + 1) / 2) = (-1) ^ ((m'.val + 1) / 2))
    (h' : (-1 : ℝ) ^ (m.val / 2) = (-1) ^ (m'.val / 2)) : m = m' := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rcases quarter_cases m with rfl | rfl | rfl | rfl <;>
    rcases quarter_cases m' with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; revert h h'; norm_num [h1, h2, h3])

/-- At every crossing point of the grid, every region of the grid contains exactly one of the
four quarters: every region has one corner at every crossing point. -/
theorem existsUnique_cornerSet_gridChart_subset (j i : Fin 2) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) : ∃! m, cornerSet (gridChart j i) m ⊆ gridRegion s t := by
  have hsign : ∀ (k : Fin 2) {s : ℝ}, s = 1 ∨ s = -1 →
      (-(s * (4 * gridAngle k)) = 1 ∨ -(s * (4 * gridAngle k)) = -1) := by
    intro k s hs
    rcases hs with rfl | rfl <;> rcases gridAngle_cases k with h | h <;> rw [h] <;> norm_num
  obtain ⟨m, hm1, hm2⟩ := exists_quarter_sign (hsign j hs) (hsign i ht)
  refine ⟨m, ?_, fun m' hm' => ?_⟩
  · have h := cornerSet_gridChart_subset j i m
    rw [hm1, hm2] at h
    have e1 : -(4 * gridAngle j * -(s * (4 * gridAngle j))) = s := by
      linear_combination s * four_mul_gridAngle_mul_self j
    have e2 : -(4 * gridAngle i * -(t * (4 * gridAngle i))) = t := by
      linear_combination t * four_mul_gridAngle_mul_self i
    rwa [e1, e2] at h
  · obtain ⟨x, hx⟩ := cornerSet_nonempty (gridChart j i) m'
    have hreg : ∀ (k : Fin 2) (n : ℕ), -(4 * gridAngle k * (-1) ^ n) = 1 ∨
        -(4 * gridAngle k * (-1) ^ n) = -1 := by
      intro k n
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rcases gridAngle_cases k with h' | h' <;>
        rw [h, h'] <;> norm_num
    obtain ⟨e1, e2⟩ := eq_of_mem_gridRegion hs ht (hreg j _) (hreg i _) (hm' hx)
      (cornerSet_gridChart_subset j i m' hx)
    have hj := four_mul_gridAngle_mul_self j
    have hi := four_mul_gridAngle_mul_self i
    refine (quarter_eq_of_sign_eq ?_ ?_).symm
    · rw [hm1]
      have : (-1 : ℝ) ^ ((m'.val + 1) / 2) =
          4 * gridAngle j * (4 * gridAngle j) * (-1 : ℝ) ^ ((m'.val + 1) / 2) := by
        rw [hj, one_mul]
      rw [this, e1]
      ring
    · rw [hm2]
      have : (-1 : ℝ) ^ (m'.val / 2) =
          4 * gridAngle i * (4 * gridAngle i) * (-1 : ℝ) ^ (m'.val / 2) := by
        rw [hi, one_mul]
      rw [this, e2]
      ring

/-- If at every point common to `A` and `B` exactly one of the four quarters of the chart lies
in `R`, then `R` has as many corners as `A` and `B` have common points. -/
theorem encard_corner_of_existsUnique {M : Type*} [TopologicalSpace M] {S A B R : Set M}
    {c : (A ∩ B : Set M) → OpenPartialHomeomorph S ℂ}
    (h : ∀ p, ∃! m, cornerSet (c p) m ⊆ R) :
    {d : (A ∩ B : Set M) × ZMod 4 | cornerSet (c d.1) d.2 ⊆ R}.encard = (A ∩ B).encard := by
  choose m hm hu using h
  have hset : {d : (A ∩ B : Set M) × ZMod 4 | cornerSet (c d.1) d.2 ⊆ R} =
      (fun p => (p, m p)) '' univ := by
    ext ⟨p, k⟩
    constructor
    · intro hd
      exact ⟨p, mem_univ _, by rw [hu p k hd]⟩
    · rintro ⟨q, -, hq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      exact hm q
  rw [hset, Function.Injective.encard_image fun p q h => (Prod.mk.inj h).1, encard_univ]
  rfl

/-- The grid has four crossing points. -/
theorem encard_circleSet_inter_circleSet_grid
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2)) :
    (circleSet α ∩ circleSet β).encard = 4 := by
  have hpi := Real.pi_gt_three
  have hset : circleSet α ∩ circleSet β =
      (fun q : Fin 2 × Fin 2 => cliffordPoint ⟨gridAngle q.1, gridAngle q.2⟩) '' univ := by
    ext p
    rw [mem_circleSet_inter_circleSet_grid hα hβ]
    constructor
    · rintro ⟨j, i, rfl⟩
      exact ⟨(j, i), mem_univ _, rfl⟩
    · rintro ⟨⟨j, i⟩, -, rfl⟩
      exact ⟨j, i, rfl⟩
  have hlt : ∀ k k' : Fin 2, |gridAngle k - gridAngle k'| < 2 * Real.pi := by
    intro k k'
    have h1 := neg_abs_le (gridAngle k)
    have h2 := le_abs_self (gridAngle k)
    have h3 := neg_abs_le (gridAngle k')
    have h4 := le_abs_self (gridAngle k')
    rw [abs_gridAngle] at h1 h2 h3 h4
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hinj : Function.Injective
      fun q : Fin 2 × Fin 2 => cliffordPoint ⟨gridAngle q.1, gridAngle q.2⟩ := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    have e := eq_of_cliffordPoint_eq h (hlt _ _) (hlt _ _)
    exact Prod.ext (gridAngle_injective (congrArg Complex.re e))
      (gridAngle_injective (congrArg Complex.im e))
  rw [hset, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card]
  rfl

/-- Every region of the grid is a square: it is a polygon with `n` corners exactly for
`n = 4`. -/
theorem isPolygonRegion_gridRegion_iff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {n : ℕ} :
    IsPolygonRegion gridTorus (circleSet α) (circleSet β) n (gridRegion s t) ↔ n = 4 := by
  choose ja ia hq using fun p : ↥(circleSet α ∩ circleSet β) =>
    (mem_circleSet_inter_circleSet_grid hα hβ p).1 p.2
  have hchart : ∀ p : ↥(circleSet α ∩ circleSet β),
      IsCrossingChart gridTorus (circleSet α) (circleSet β) p (gridChart (ja p) (ia p)) := by
    intro p
    have h := isCrossingChart_gridChart hα hβ (ja p) (ia p)
    rwa [← hq p] at h
  have hcount : {d : ↥(circleSet α ∩ circleSet β) × ZMod 4 |
      cornerSet (gridChart (ja d.1) (ia d.1)) d.2 ⊆ gridRegion s t}.encard = 4 := by
    rw [encard_corner_of_existsUnique (c := fun p => gridChart (ja p) (ia p)) fun p =>
      existsUnique_cornerSet_gridChart_subset (ja p) (ia p) hs ht,
      encard_circleSet_inter_circleSet_grid hα hβ]
  obtain ⟨y, hy⟩ := gridRegion_nonempty hs ht
  constructor
  · rintro ⟨-, -, c, hc, hn⟩
    rw [encard_corner_eq ⟨y, (connectedComponentIn_grid hα hβ hs ht hy).symm⟩ hc hchart,
      hcount] at hn
    exact_mod_cast hn.symm
  · rintro rfl
    exact ⟨⟨y, gridRegion_subset hα hβ hy, (connectedComponentIn_grid hα hβ hs ht hy).symm⟩,
      nonempty_homeomorph_gridRegion hs ht, fun p => gridChart (ja p) (ia p), hchart, hcount⟩

/-! ### The diagram -/

/-- The point with the angles `(0, π)` lies in the region of the signs `(1, -1)`. -/
theorem cliffordPoint_zero_pi_mem_gridRegion :
    cliffordPoint ⟨0, Real.pi⟩ ∈ gridRegion 1 (-1) := by
  have hpi := Real.pi_gt_three
  rw [gridRegion_eq_image (Or.inl rfl) (Or.inr rfl)]
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · change (0 : ℝ) ∈ gridInterval 1
    rw [gridInterval_one]
    exact ⟨by norm_num, by norm_num⟩
  · change Real.pi ∈ gridInterval (-1)
    rw [gridInterval_neg_one]
    exact ⟨by linarith, by linarith⟩

/-- The point with the angles `(π, 0)` lies in the region of the signs `(-1, 1)`. -/
theorem cliffordPoint_pi_zero_mem_gridRegion :
    cliffordPoint ⟨Real.pi, 0⟩ ∈ gridRegion (-1) 1 := by
  have hpi := Real.pi_gt_three
  rw [gridRegion_eq_image (Or.inr rfl) (Or.inl rfl)]
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · change Real.pi ∈ gridInterval (-1)
    rw [gridInterval_neg_one]
    exact ⟨by linarith, by linarith⟩
  · change (0 : ℝ) ∈ gridInterval 1
    rw [gridInterval_one]
    exact ⟨by norm_num, by norm_num⟩

/-- The circles and the basepoints of the grid diagram exist: two lower circles, two upper
circles, a point in the region of the signs `(1, -1)` and a point in the region of the signs
`(-1, 1)`. -/
theorem exists_grid_circles_basepoints :
    ∃ (α β : Fin 2 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w : Fin 2 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      (∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2)) ∧
      (∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2)) ∧
      w 0 ∈ gridRegion 1 (-1) ∧ w 1 ∈ gridRegion (-1) 1 := by
  choose a ha using fun i : Fin 2 => exists_clifford_circle (Circle.exp (gridAngle i))
  choose b hb using fun j : Fin 2 => exists_clifford_circle_swap (Circle.exp (gridAngle j))
  exact ⟨fun i => a i 0, fun j => b j 0, ![cliffordPoint ⟨0, Real.pi⟩, cliffordPoint ⟨Real.pi, 0⟩],
    fun i u => ha i 0 u, fun j u => hb j 0 u, cliffordPoint_zero_pi_mem_gridRegion,
    cliffordPoint_pi_zero_mem_gridRegion⟩

/-- The two circles of one family of the grid have different second (or first) coordinates. -/
theorem circle_exp_gridAngle_injective :
    Function.Injective fun i : Fin 2 => Circle.exp (gridAngle i) := by
  have hpi := Real.pi_gt_three
  intro i i' h
  have h1 : Real.sin (gridAngle i) = Real.sin (gridAngle i') := by
    have := congrArg (fun c : Circle => (c : ℂ).im) h
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
  have hmem : ∀ k : Fin 2, gridAngle k ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun k =>
    ⟨by linarith [neg_abs_le (gridAngle k), abs_gridAngle k],
      by linarith [le_abs_self (gridAngle k), abs_gridAngle k]⟩
  exact gridAngle_injective (Real.injOn_sin (hmem i) (hmem i') h1)

/-- The grid diagram: on the Clifford torus, the two lower circles, the two upper circles, a
basepoint in the region of the signs `(1, -1)` and a basepoint in the region of the signs
`(-1, 1)` form a pointed Heegaard diagram of genus one with two basepoints. -/
theorem isPointedHeegaardDiagram_grid
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {w : Fin 2 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw0 : w 0 ∈ gridRegion 1 (-1)) (hw1 : w 1 ∈ gridRegion (-1) 1) :
    IsPointedHeegaardDiagram 1 2
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} α β w := by
  have hA := fun i => isAttachingCircles_clifford (Circle.exp (gridAngle i))
    (γ := fun _ : Fin 1 => α i) fun _ u => hα i u
  have hB := fun j => isAttachingCircles_clifford_swap (Circle.exp (gridAngle j))
    (β := fun _ : Fin 1 => β j) fun _ u => hβ j u
  refine ⟨isHeegaardSplitting_clifford, fun i => (hA i).1 0, fun j => (hB j).1 0,
    fun i => (hA i).2.1 0, fun j => ?_, fun i i' hii' => ?_, fun j j' hjj' => ?_,
    fun i => (hA i).2.2.2.1 0, fun j => (hB j).2.2.2.1 0, fun p hp => ?_, two_pos, ?_, ?_,
    fun x hx => existsUnique_mem_connectedComponentIn_grid_lower hα hw0 hw1 hx,
    fun x hx => existsUnique_mem_connectedComponentIn_grid_upper hβ hw0 hw1 hx⟩
  · have h := (hB j).2.1 0
    rwa [inter_comm] at h
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hii' (circle_exp_gridAngle_injective
      ((cliffordTorus_eq_iff (hα i' v) (hα i u)).1 hv).2).symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hjj' (circle_exp_gridAngle_injective
      ((cliffordTorus_eq_iff (hβ j' v) (hβ j u)).1 hv).1).symm
  · obtain ⟨j, i, rfl⟩ := (mem_circleSet_inter_circleSet_grid hα hβ p).1 hp
    exact ⟨gridChart j i, isCrossingChart_gridChart hα hβ j i⟩
  · intro i i' h
    match i, i', h with
    | 0, 0, _ => rfl
    | 1, 1, _ => rfl
    | 0, 1, h =>
      rw [← h] at hw1
      have := (eq_of_mem_gridRegion (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hw0
        hw1).1
      norm_num at this
    | 1, 0, h =>
      rw [h] at hw1
      have := (eq_of_mem_gridRegion (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hw0
        hw1).1
      norm_num at this
  · intro i
    match i with
    | 0 => exact gridRegion_subset hα hβ hw0
    | 1 => exact gridRegion_subset hα hβ hw1

/-- Every region of the grid diagram is a square: the region of a point of the torus off the
circles is a polygon with `n` corners exactly for `n = 4`. -/
theorem isPolygonRegion_connectedComponentIn_grid_iff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈ gridTorus \ (circleSet α ∪ circleSet β)) {n : ℕ} :
    IsPolygonRegion gridTorus (circleSet α) (circleSet β) n
      (connectedComponentIn (gridTorus \ (circleSet α ∪ circleSet β)) y) ↔ n = 4 := by
  obtain ⟨s, t, hs, ht, hyst⟩ := exists_mem_gridRegion hα hβ hy
  rw [connectedComponentIn_grid hα hβ hs ht hyst]
  exact isPolygonRegion_gridRegion_iff hα hβ hs ht

/-- The grid diagram is nice, for any set of basepoints: every region is a square. -/
theorem isNiceDiagram_grid
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (Circle.exp (gridAngle i) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((Circle.exp (gridAngle j) : ℂ) / √2, (u : ℂ) / √2))
    (b : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : IsNiceDiagram gridTorus α β b :=
  fun _ hy _ => Or.inr ((isPolygonRegion_connectedComponentIn_grid_iff hα hβ hy).2 rfl)

/-- With one basepoint in the region of the signs `(1, -1)` and one in the region of the signs
`(-1, 1)`, the region of the signs `(1, 1)` holds no basepoint. -/
theorem notMem_gridRegion_one_one {w : Fin 2 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw0 : w 0 ∈ gridRegion 1 (-1)) (hw1 : w 1 ∈ gridRegion (-1) 1) (i : Fin 2) :
    w i ∉ gridRegion 1 1 := by
  intro h
  match i, h with
  | 0, h =>
    have := (eq_of_mem_gridRegion (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) h hw0).2
    norm_num at this
  | 1, h =>
    have := (eq_of_mem_gridRegion (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) h hw1).1
    norm_num at this

end Manifold3
