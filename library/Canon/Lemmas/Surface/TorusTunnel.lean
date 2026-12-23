/-
A torus with a vertical tunnel: the torus of revolution with two caps removed and the wall of the
tunnel between their rims put in.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.HoledTorus
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Surface.TorusMeridians
import Canon.Lemmas.SingularHomology.LoopSimplex

/-!
# A torus with a vertical tunnel

The standard surface of genus one is the torus of revolution
`z² = (1 - x² - y²) (x² + y² - 1/9)`.  The vertical line through the point `(2/3, 0)` of the
plane meets it in two points, one on the upper and one on the lower sheet.  Remove from the torus
the two open caps that lie over the open disc of radius `1/6` about `(2/3, 0)`, and put in the
wall of the vertical tunnel between their rims: the part of the cylinder
`(x - 2/3)² + y² = 1/36` between the two sheets.  The result is the surface of a solid torus
with a tunnel drilled through it.

This file contains lemmas only, about this subset `Surface.TorusTunnel.carrier` of `ℝ³`:

* what is left of the torus has type `(1, 2, 0)` (`isOfType_torusSide`), it is compact
  (`isCompact_torusSide`) and its frontier consists of the two rims (`frontier_torusSide`); the
  wall has type `(0, 2, 0)` (`isOfType_wallSide`);
* each rim is an embedded circle (`isEmbedding_rimMap`) whose complement is connected
  (`isConnected_compl_rim`), and the two rims are homologous, being homotopic along the wall
  (`exists_homologous_loops`);
* a closed set whose frontier consists of the two rims is what is left of the torus, the wall,
  or the union of the rims (`eq_of_frontier_eq`), and that union is not connected
  (`not_isPreconnected_rims`).

The caps are discs of the torus (`exists_caps`), for every radius up to `1/5`, so that what is
left of the torus is connected also without one rim or without both
(`isConnected_torusPart_diff_rim`, `isConnected_torusPart_open`), as a union of complements of
larger caps.

On the torus itself, without the tunnel, the rims of the two caps are embedded circles
(`isEmbedding_capRimMap`) which are homologous, each being null-homotopic
(`exists_homologous_capRim_loops`), and they form the frontier of what is left of the torus
(`frontier_capsOutside`), but each of them separates the torus
(`not_isPreconnected_compl_capRim`).
-/

open Set Topology Metric AlgebraicTopology

noncomputable section

namespace Surface.TorusTunnel

/-- The profile of the torus of revolution: the standard surface of genus one is
`z² = profile x y`. -/
def profile (x y : ℝ) : ℝ := (1 - x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - 1 / 9)

/-- The square of the distance of a point of space from the axis of the tunnel, the vertical
line through `(2/3, 0)`. -/
def axisDist (q : EuclideanSpace ℝ (Fin 3)) : ℝ := (q 0 - 2 / 3) ^ 2 + q 1 ^ 2

/-- A point of space lies on the standard surface of genus one exactly when the square of its
height is the profile of its horizontal coordinates. -/
theorem mem_standard_one {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard 1 ↔ q 2 ^ 2 = profile (q 0) (q 1) :=
  mem_standard_one_iff

/-- Within distance `3/10` of the axis of the tunnel the profile is positive: the two sheets of
the torus are apart there. -/
theorem profile_pos {x y : ℝ} (h : (x - 2 / 3) ^ 2 + y ^ 2 < 9 / 100) : 0 < profile x y := by
  have hx1 : 11 / 30 < x := by nlinarith [sq_nonneg y]
  have hx2 : x < 29 / 30 := by nlinarith [sq_nonneg y]
  exact mul_pos (by nlinarith) (by nlinarith [sq_nonneg y])

/-- A point of the torus in the horizontal plane is far from the axis of the tunnel. -/
theorem le_axisDist_of_eq_zero {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard 1)
    (h : q 2 = 0) : 9 / 100 ≤ axisDist q := by
  by_contra hlt
  have hp := profile_pos (not_le.1 hlt)
  rw [mem_standard_one, h] at hq
  nlinarith

/-- Each coordinate is a continuous function on space. -/
theorem continuous_coord (i : Fin 3) : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i :=
  (EuclideanSpace.proj i).continuous

/-- The squared distance from the axis of the tunnel is a continuous function. -/
theorem continuous_axisDist : Continuous axisDist :=
  (((continuous_coord 0).sub continuous_const).pow 2).add ((continuous_coord 1).pow 2)

/-- The profile of two continuous functions is continuous. -/
theorem continuous_profile {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => profile (a x) (b x) :=
  ((continuous_const.sub (ha.pow 2)).sub (hb.pow 2)).mul
    (((ha.pow 2).add (hb.pow 2)).sub continuous_const)

/-! ### The caps -/

/-- The parametrization of the cap of radius `ρ` on the upper (`s = 1`) or lower (`s = -1`)
sheet of the torus by the plane. -/
def capParam (s ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (2 / 3 + ρ * v 0) (ρ * v 1) (s * √(profile (2 / 3 + ρ * v 0) (ρ * v 1)))

/-- The chart that inverts `capParam`: the vertical projection, rescaled. -/
def capChart (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint ((q 0 - 2 / 3) / ρ) (q 1 / ρ)

/-- The parametrization of a cap is continuous. -/
theorem continuous_capParam (s ρ : ℝ) : Continuous (capParam s ρ) := by
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have ha : Continuous fun v : EuclideanSpace ℝ (Fin 2) => 2 / 3 + ρ * v 0 :=
    continuous_const.add (continuous_const.mul h0)
  have hb : Continuous fun v : EuclideanSpace ℝ (Fin 2) => ρ * v 1 := continuous_const.mul h1
  exact continuous_point₃ ha hb (continuous_const.mul (continuous_profile ha hb).sqrt)

/-- The chart of a cap is continuous. -/
theorem continuous_capChart (ρ : ℝ) : Continuous (capChart ρ) :=
  continuous_planePoint (((continuous_coord 0).sub continuous_const).div_const ρ)
    ((continuous_coord 1).div_const ρ)

/-- For a positive radius the chart of a cap is a left inverse of its parametrization. -/
theorem capChart_capParam (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (v : EuclideanSpace ℝ (Fin 2)) :
    capChart ρ (capParam s ρ v) = v := by
  refine Eq.trans ?_ (planePoint_eta v)
  simp only [capChart, capParam, point₃_zero, point₃_one]
  congr 1
  · field_simp
    ring
  · field_simp

/-- The point of the cap of radius `ρ` with parameter `v` has squared distance `ρ² ‖v‖²` from the
axis of the tunnel. -/
theorem axisDist_capParam (s ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    axisDist (capParam s ρ v) = ρ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_fin_two]
  simp only [axisDist, capParam, point₃_zero, point₃_one]
  ring

/-- The caps of radius at most `1/5`, parametrized over the disc of radius `3/2`, lie on the
torus, on the sheet of sign `s`. -/
theorem capParam_mem {s ρ : ℝ} (hs : s * s = 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 5)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) :
    capParam s ρ v ∈ standard 1 ∩ {q | 0 < s * q 2} := by
  have hd : (2 / 3 + ρ * v 0 - 2 / 3) ^ 2 + (ρ * v 1) ^ 2 < 9 / 100 := by
    have h1 : (2 / 3 + ρ * v 0 - 2 / 3) ^ 2 + (ρ * v 1) ^ 2 = ρ ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_sq_fin_two]
      ring
    rw [h1]
    have h2 : ‖v‖ ^ 2 < 9 / 4 := by nlinarith [norm_nonneg v]
    have h3 : ρ ^ 2 ≤ 1 / 25 := by nlinarith
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ρ]
  have hp := profile_pos hd
  refine ⟨?_, ?_⟩
  · rw [mem_standard_one]
    simp only [capParam, point₃_zero, point₃_one, point₃_two]
    rw [mul_pow, Real.sq_sqrt hp.le, pow_two, hs, one_mul]
  · change 0 < s * capParam s ρ v 2
    simp only [capParam, point₃_two]
    rw [← mul_assoc, hs, one_mul]
    exact Real.sqrt_pos.2 hp

/-- On the sheet of sign `s` of the torus the parametrization of a cap is a left inverse of its
chart. -/
theorem capParam_capChart {s ρ : ℝ} (hs : s * s = 1) (hρ : 0 < ρ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard 1 ∩ {q | 0 < s * q 2}) :
    capParam s ρ (capChart ρ q) = q := by
  obtain ⟨hq1, hq2⟩ := hq
  have hq2' : 0 < s * q 2 := hq2
  refine Eq.trans ?_ (point₃_eta q)
  have e0 : 2 / 3 + ρ * ((q 0 - 2 / 3) / ρ) = q 0 := by
    field_simp
    ring
  have e1 : ρ * (q 1 / ρ) = q 1 := by field_simp
  simp only [capParam, capChart, planePoint_zero, planePoint_one]
  rw [e0, e1]
  congr 1
  rw [mem_standard_one] at hq1
  rw [← hq1]
  have h2 : (s * q 2) ^ 2 = q 2 ^ 2 := by rw [mul_pow, pow_two s, hs, one_mul]
  rw [← h2, Real.sqrt_sq hq2'.le, ← mul_assoc, hs, one_mul]

/-- For a radius `ρ ≤ 1/5`, the open cap of radius `ρ` on the sheet of sign `s` consists of the
points of the torus on that sheet at a distance less than `ρ` from the axis of the tunnel. -/
theorem mem_image_capParam_ball_iff {s ρ : ℝ} (hs : s * s = 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 5)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard 1) :
    q ∈ capParam s ρ '' ball 0 1 ↔ 0 < s * q 2 ∧ axisDist q < ρ ^ 2 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    refine ⟨(capParam_mem hs hρ hρ' (by linarith)).2, ?_⟩
    rw [axisDist_capParam]
    have : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
    nlinarith [sq_pos_of_pos hρ]
  · rintro ⟨h1, h2⟩
    have hc := capParam_capChart hs hρ ⟨hq, h1⟩
    refine ⟨capChart ρ q, ?_, hc⟩
    rw [mem_ball_zero_iff]
    have h3 : ρ ^ 2 * ‖capChart ρ q‖ ^ 2 < ρ ^ 2 := by
      rw [← axisDist_capParam s, hc]
      exact h2
    have h4 : ‖capChart ρ q‖ ^ 2 < 1 := by
      by_contra h
      nlinarith [sq_pos_of_pos hρ]
    nlinarith [norm_nonneg (capChart ρ q)]

/-- For a radius `ρ ≤ 1/5`, the closed cap of radius `ρ` on the sheet of sign `s` consists of the
points of the torus on that sheet at a distance at most `ρ` from the axis of the tunnel. -/
theorem mem_image_capParam_closedBall_iff {s ρ : ℝ} (hs : s * s = 1) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 5) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard 1) :
    q ∈ capParam s ρ '' closedBall 0 1 ↔ 0 < s * q 2 ∧ axisDist q ≤ ρ ^ 2 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    refine ⟨(capParam_mem hs hρ hρ' (by linarith)).2, ?_⟩
    rw [axisDist_capParam]
    have : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    nlinarith [sq_pos_of_pos hρ]
  · rintro ⟨h1, h2⟩
    have hc := capParam_capChart hs hρ ⟨hq, h1⟩
    refine ⟨capChart ρ q, ?_, hc⟩
    rw [mem_closedBall_zero_iff]
    have h3 : ρ ^ 2 * ‖capChart ρ q‖ ^ 2 ≤ ρ ^ 2 := by
      rw [← axisDist_capParam s, hc]
      exact h2
    have h4 : ‖capChart ρ q‖ ^ 2 ≤ 1 := by
      by_contra h
      nlinarith [sq_pos_of_pos hρ]
    nlinarith [norm_nonneg (capChart ρ q)]

/-- **The two caps as discs of the torus.**  For a sign `s` and radii `ρ₁`, `ρ₂` at most `1/5`
there are two open embeddings of the plane into the torus, with disjoint images of the closed
unit disc, such that the complement of the images of the open unit disc consists of the points
at distance at least `ρ₁` from the axis of the tunnel on the sheet of sign `s` and at least `ρ₂`
on the other sheet. -/
theorem exists_caps {s ρ₁ ρ₂ : ℝ} (hs : s * s = 1) (h₁ : 0 < ρ₁) (h₁' : ρ₁ ≤ 1 / 5)
    (h₂ : 0 < ρ₂) (h₂' : ρ₂ ≤ 1 / 5) :
    ∃ D : Fin 2 → EuclideanSpace ℝ (Fin 2) → standard 1,
      (∀ j, IsOpenEmbedding (D j)) ∧
      (Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      (⋃ j, D j '' ball 0 1)ᶜ = {q : standard 1 |
        (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → ρ₁ ^ 2 ≤ axisDist q) ∧
        (s * (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 → ρ₂ ^ 2 ≤ axisDist q)} := by
  have hs' : -s * -s = 1 := by rw [neg_mul_neg, hs]
  have hW : ∀ t : ℝ, IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < t * q 2} := fun t =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_coord 2))
  obtain ⟨D₁, hD₁, hb₁, hc₁⟩ := exists_isOpenEmbedding_of_chart (S := standard 1) (hW s)
    (continuous_capParam s ρ₁) (continuous_capChart ρ₁) (fun v hv => capParam_mem hs h₁ h₁' hv)
    (fun v _ => capChart_capParam s h₁ v) (fun q hq => capParam_capChart hs h₁ hq)
  obtain ⟨D₂, hD₂, hb₂, hc₂⟩ := exists_isOpenEmbedding_of_chart (S := standard 1) (hW (-s))
    (continuous_capParam (-s) ρ₂) (continuous_capChart ρ₂)
    (fun v hv => capParam_mem hs' h₂ h₂' hv)
    (fun v _ => capChart_capParam (-s) h₂ v) (fun q hq => capParam_capChart hs' h₂ hq)
  have hdisj : Disjoint (D₁ '' closedBall 0 1) (D₂ '' closedBall 0 1) := by
    rw [hc₁, hc₂, Set.disjoint_left]
    intro q hq1 hq2
    have a1 := ((mem_image_capParam_closedBall_iff hs h₁ h₁' q.2).1 hq1).1
    have a2 := ((mem_image_capParam_closedBall_iff hs' h₂ h₂' q.2).1 hq2).1
    linarith
  refine ⟨![D₁, D₂], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hD₁
    · exact hD₂
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  · ext q
    have hu : (q ∈ ⋃ j, ![D₁, D₂] j '' ball 0 1) ↔
        q ∈ D₁ '' ball 0 1 ∨ q ∈ D₂ '' ball 0 1 := by
      rw [Set.mem_iUnion, Fin.exists_fin_two]
      rfl
    rw [Set.mem_compl_iff, hu, hb₁, hb₂]
    change ¬ ((q : EuclideanSpace ℝ (Fin 3)) ∈ capParam s ρ₁ '' ball 0 1 ∨
      (q : EuclideanSpace ℝ (Fin 3)) ∈ capParam (-s) ρ₂ '' ball 0 1) ↔ _
    rw [mem_image_capParam_ball_iff hs h₁ h₁' q.2, mem_image_capParam_ball_iff hs' h₂ h₂' q.2]
    change _ ↔ (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → ρ₁ ^ 2 ≤ axisDist q) ∧
        (s * (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 → ρ₂ ^ 2 ≤ axisDist q)
    constructor
    · intro h
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · by_contra h2
        exact h (Or.inl ⟨h1, not_le.1 h2⟩)
      · by_contra h2
        exact h (Or.inr ⟨by linarith, not_le.1 h2⟩)
    · rintro ⟨ha, hb⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (ha h1) (not_le.2 h2)
      · exact absurd (hb (by linarith)) (not_le.2 h2)

/-! ### What is left of the torus -/

/-- The complement in the torus of two open caps, of radius `ρ₁` on the sheet of sign `s` and of
radius `ρ₂` on the other sheet. -/
def capsCompl (s ρ₁ ρ₂ : ℝ) : Set (standard 1) :=
  {q | (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → ρ₁ ^ 2 ≤ axisDist q) ∧
    (s * (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 → ρ₂ ^ 2 ≤ axisDist q)}

/-- A point of the torus in the horizontal plane, far from the tunnel. -/
def basePoint : standard 1 :=
  ⟨point₃ (-1) 0 0, by
    rw [mem_standard_one]
    simp [profile]⟩

/-- The base point of the torus lies outside the two open caps, whatever their radii. -/
theorem basePoint_mem_capsCompl (s ρ₁ ρ₂ : ℝ) : basePoint ∈ capsCompl s ρ₁ ρ₂ := by
  have h : s * (basePoint : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    change s * point₃ (-1) 0 0 2 = 0
    rw [point₃_two, mul_zero]
  exact ⟨fun h1 => absurd h1 (by rw [h]; exact lt_irrefl 0),
    fun h1 => absurd h1 (by rw [h]; exact lt_irrefl 0)⟩

/-- The torus stays connected when two caps of radius at most `1/5` are removed. -/
theorem isConnected_capsCompl {s ρ₁ ρ₂ : ℝ} (hs : s * s = 1) (h₁ : 0 < ρ₁) (h₁' : ρ₁ ≤ 1 / 5)
    (h₂ : 0 < ρ₂) (h₂' : ρ₂ ≤ 1 / 5) : IsConnected (capsCompl s ρ₁ ρ₂) := by
  obtain ⟨D, hD, hdisj, hcompl⟩ := exists_caps hs h₁ h₁' h₂ h₂'
  have h : IsConnected ((⋃ j, D j '' ball 0 1) ∪ ∅)ᶜ :=
    StandardModel.isConnected_compl_discs_union 1 D hD hdisj Set.finite_empty
      (fun j => Set.disjoint_empty _)
  rw [Set.union_empty, hcompl] at h
  exact h

/-- A radius between `1/6` and `1/5` whose square is at most a given number greater than
`1/36`. -/
theorem exists_radius {d : ℝ} (hd : 1 / 36 < d) :
    ∃ ρ : ℝ, 1 / 6 < ρ ∧ ρ ≤ 1 / 5 ∧ ρ ^ 2 ≤ d := by
  have hd0 : 0 ≤ d := by linarith
  refine ⟨min (√d) (1 / 5), lt_min ?_ (by norm_num), min_le_right _ _, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
    linarith
  · have h1 : min (√d) (1 / 5) ≤ √d := min_le_left _ _
    have h2 : (0 : ℝ) ≤ min (√d) (1 / 5) := le_min (Real.sqrt_nonneg d) (by norm_num)
    calc min (√d) (1 / 5) ^ 2 ≤ √d ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = d := Real.sq_sqrt hd0

/-- What is left of the torus, with the rim on the sheet of sign `s` removed, is connected. -/
theorem isConnected_torusPart_diff_rim {s : ℝ} (hs : s * s = 1) :
    IsConnected {q : standard 1 |
      (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → 1 / 36 < axisDist q) ∧
      (s * (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → 1 / 36 ≤ axisDist q)} := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hset : {q : standard 1 |
      (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → 1 / 36 < axisDist q) ∧
      (s * (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → 1 / 36 ≤ axisDist q)} =
      ⋃ ρ : Ioc (1 / 6 : ℝ) (1 / 5), capsCompl s ρ (1 / 6) := by
    ext q
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨ha, hb⟩
      by_cases h : 0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2
      · obtain ⟨ρ, h1, h2, h3⟩ := exists_radius (ha h)
        exact ⟨⟨ρ, h1, h2⟩, fun _ => h3, fun h' => absurd h (not_lt.2 h'.le)⟩
      · refine ⟨⟨1 / 5, by norm_num, le_rfl⟩, fun h' => absurd h' h, fun h' => ?_⟩
        have := hb h'.le
        norm_num
        linarith
    · rintro ⟨⟨ρ, h1, h2⟩, ha, hb⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := ha h
        have h3 : (ρ : ℝ) = ρ := rfl
        nlinarith
      · rcases h.lt_or_eq with h' | h'
        · have := hb h'
          norm_num at this
          linarith
        · have h0 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
            rcases mul_eq_zero.1 h' with h'' | h''
            · exact absurd h'' hs0
            · exact h''
          have := le_axisDist_of_eq_zero q.2 h0
          linarith
  rw [hset]
  exact ⟨⟨basePoint, Set.mem_iUnion.2 ⟨⟨1 / 5, by norm_num, le_rfl⟩,
    basePoint_mem_capsCompl _ _ _⟩⟩,
    isPreconnected_iUnion ⟨basePoint, Set.mem_iInter.2 fun ρ => basePoint_mem_capsCompl _ _ _⟩
      fun ρ => (isConnected_capsCompl hs (by linarith [ρ.2.1]) ρ.2.2 (by norm_num)
        (by norm_num)).isPreconnected⟩

/-- What is left of the torus, without the two rims, is connected. -/
theorem isConnected_torusPart_open :
    IsConnected {q : standard 1 | 1 / 36 < axisDist q} := by
  have hset : {q : standard 1 | 1 / 36 < axisDist q} =
      ⋃ ρ : Ioc (1 / 6 : ℝ) (1 / 5), capsCompl 1 ρ ρ := by
    ext q
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨ρ, h1, h2, h3⟩ := exists_radius h
      exact ⟨⟨ρ, h1, h2⟩, fun _ => h3, fun _ => h3⟩
    · rintro ⟨⟨ρ, h1, h2⟩, ha, hb⟩
      change 1 / 36 < axisDist q
      rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
      · have := hb (by rw [one_mul]; exact h)
        have h3 : (ρ : ℝ) = ρ := rfl
        nlinarith
      · have := le_axisDist_of_eq_zero q.2 h
        linarith
      · have := ha (by rw [one_mul]; exact h)
        have h3 : (ρ : ℝ) = ρ := rfl
        nlinarith
  rw [hset]
  exact ⟨⟨basePoint, Set.mem_iUnion.2 ⟨⟨1 / 5, by norm_num, le_rfl⟩,
    basePoint_mem_capsCompl _ _ _⟩⟩,
    isPreconnected_iUnion ⟨basePoint, Set.mem_iInter.2 fun ρ => basePoint_mem_capsCompl _ _ _⟩
      fun ρ => (isConnected_capsCompl (one_mul 1) (by linarith [ρ.2.1]) ρ.2.2
        (by linarith [ρ.2.1]) ρ.2.2).isPreconnected⟩

/-- **What is left of the torus has genus one and two boundary circles.**  The torus of
revolution without the two open caps over the disc of radius `1/6` is a surface of type
`(1, 2, 0)`. -/
theorem isOfType_torusPart_standard :
    IsOfType ↥{q : standard 1 | 1 / 36 ≤ axisDist q} 1 2 0 := by
  obtain ⟨D, hD, hdisj, hcompl⟩ := exists_caps (s := 1) (ρ₁ := 1 / 6) (ρ₂ := 1 / 6) (one_mul 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hset : ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard 1)) : Set (standard 1)))ᶜ =
      {q : standard 1 | 1 / 36 ≤ axisDist q} := by
    rw [Finset.coe_empty, Set.union_empty, hcompl]
    ext q
    constructor
    · rintro ⟨ha, hb⟩
      change 1 / 36 ≤ axisDist q
      rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
      · have := hb (by rw [one_mul]; exact h)
        norm_num at this
        linarith
      · have := le_axisDist_of_eq_zero q.2 h
        linarith
      · have := ha (by rw [one_mul]; exact h)
        norm_num at this
        linarith
    · intro h
      have h' : 1 / 36 ≤ axisDist q := h
      exact ⟨fun _ => by norm_num; linarith, fun _ => by norm_num; linarith⟩
  exact ⟨D, ∅, hD, hdisj, fun j => by simp, rfl, ⟨Homeomorph.setCongr hset.symm⟩⟩

/-! ### The torus with the tunnel -/

/-- What is left of the torus of revolution when the two open caps over the disc of radius
`1/6` about `(2/3, 0)` are removed. -/
def torusPart : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ standard 1 ∧ 1 / 36 ≤ (q 0 - 2 / 3) ^ 2 + q 1 ^ 2}

/-- The wall of the vertical tunnel: the part of the cylinder of radius `1/6` about the vertical
line through `(2/3, 0)` that lies between the two sheets of the torus. -/
def wall : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | (q 0 - 2 / 3) ^ 2 + q 1 ^ 2 = 1 / 36 ∧
    q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9)}

/-- The torus with a vertical tunnel: what is left of the torus together with the wall of the
tunnel. -/
def carrier : Set (EuclideanSpace ℝ (Fin 3)) := torusPart ∪ wall

/-- What is left of the torus consists of its points with squared distance at least `1/36` from the
axis of the tunnel. -/
theorem mem_torusPart {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ torusPart ↔ q ∈ standard 1 ∧ 1 / 36 ≤ axisDist q := Iff.rfl

/-- The wall of the tunnel consists of the points with squared distance `1/36` from the axis whose
squared height is at most the profile of their horizontal coordinates. -/
theorem mem_wall {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ wall ↔ axisDist q = 1 / 36 ∧ q 2 ^ 2 ≤ profile (q 0) (q 1) := Iff.rfl

/-- On the cylinder of radius `1/6` the profile is positive. -/
theorem profile_pos_of_axisDist {q : EuclideanSpace ℝ (Fin 3)} (h : axisDist q = 1 / 36) :
    0 < profile (q 0) (q 1) :=
  profile_pos (by
    have : (q 0 - 2 / 3) ^ 2 + q 1 ^ 2 = 1 / 36 := h
    rw [this]
    norm_num)

/-- Every point of the torus with the tunnel has squared distance at least `1/36` from the axis of
the tunnel. -/
theorem le_axisDist_of_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier) :
    1 / 36 ≤ axisDist q := by
  rcases hq with h | h
  · exact h.2
  · exact (mem_wall.1 h).1.ge

/-- A point of the torus with the tunnel with squared distance more than `1/36` from the axis lies
on the torus. -/
theorem mem_standard_of_lt {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier)
    (h : 1 / 36 < axisDist q) : q ∈ standard 1 := by
  rcases hq with h' | h'
  · exact h'.1
  · exact absurd (mem_wall.1 h').1 h.ne'

/-- A point of the torus with the tunnel with squared distance `1/36` from the axis lies on the wall
of the tunnel. -/
theorem mem_wall_of_axisDist {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier)
    (h : axisDist q = 1 / 36) : q ∈ wall := by
  rcases hq with h' | h'
  · exact mem_wall.2 ⟨h, (mem_standard_one.1 h'.1).le⟩
  · exact h'

/-- A point of the torus with the tunnel that is not on the torus has squared distance `1/36` from
the axis. -/
theorem axisDist_of_notMem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier)
    (h : q ∉ standard 1) : axisDist q = 1 / 36 := by
  rcases hq with h' | h'
  · exact absurd h'.1 h
  · exact (mem_wall.1 h').1

/-! ### The wall as a cylinder -/

/-- The parametrization of the wall of the tunnel by the circle and the height `t`, from `-1` on
the lower sheet of the torus to `1` on the upper sheet. -/
def wallParam (z : Circle) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (2 / 3 + (z : ℂ).re / 6) ((z : ℂ).im / 6)
    (t * √(profile (2 / 3 + (z : ℂ).re / 6) ((z : ℂ).im / 6)))

/-- The points `wallParam z t` have squared distance `1/36` from the axis of the tunnel. -/
theorem axisDist_wallParam (z : Circle) (t : ℝ) : axisDist (wallParam z t) = 1 / 36 := by
  simp only [axisDist, wallParam, point₃_zero, point₃_one]
  nlinarith [circle_re_sq_add_im_sq z]

/-- The profile is positive on the circle of radius `1/6` about `(2/3, 0)`. -/
theorem profile_wallParam_pos (z : Circle) :
    0 < profile (2 / 3 + (z : ℂ).re / 6) ((z : ℂ).im / 6) :=
  profile_pos_of_axisDist (q := wallParam z 0) (axisDist_wallParam z 0)

/-- The squared height of `wallParam z t` is `t²` times the profile of its horizontal
coordinates. -/
theorem wallParam_two_sq (z : Circle) (t : ℝ) :
    wallParam z t 2 ^ 2 = t ^ 2 * profile (wallParam z t 0) (wallParam z t 1) := by
  simp only [wallParam, point₃_zero, point₃_one, point₃_two]
  rw [mul_pow, Real.sq_sqrt (profile_wallParam_pos z).le]

/-- For `t² ≤ 1` the point `wallParam z t` lies on the wall of the tunnel. -/
theorem wallParam_mem_wall (z : Circle) {t : ℝ} (ht : t ^ 2 ≤ 1) : wallParam z t ∈ wall := by
  refine mem_wall.2 ⟨axisDist_wallParam z t, ?_⟩
  rw [wallParam_two_sq]
  have hp : 0 < profile (wallParam z t 0) (wallParam z t 1) := profile_wallParam_pos z
  nlinarith

/-- The point `wallParam z t` lies on the torus exactly when `t² = 1`. -/
theorem wallParam_mem_standard_iff (z : Circle) (t : ℝ) :
    wallParam z t ∈ standard 1 ↔ t ^ 2 = 1 := by
  rw [mem_standard_one, wallParam_two_sq]
  have hp : 0 < profile (wallParam z t 0) (wallParam z t 1) := profile_wallParam_pos z
  constructor
  · intro h
    have h1 : (t ^ 2 - 1) * profile (wallParam z t 0) (wallParam z t 1) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd h2 hp.ne'
  · intro h
    rw [h, one_mul]

/-- The parametrization of the wall of the tunnel is continuous in both variables. -/
theorem continuous_wallParam : Continuous fun p : Circle × ℝ => wallParam p.1 p.2 := by
  have hre : Continuous fun p : Circle × ℝ => 2 / 3 + (p.1 : ℂ).re / 6 :=
    continuous_const.add ((Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst)).div_const 6)
  have him : Continuous fun p : Circle × ℝ => (p.1 : ℂ).im / 6 :=
    (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)).div_const 6
  exact continuous_point₃ hre him (continuous_snd.mul (continuous_profile hre him).sqrt)

/-- The parametrization of the wall of the tunnel is injective. -/
theorem wallParam_injective {z z' : Circle} {t t' : ℝ} (h : wallParam z t = wallParam z' t') :
    z = z' ∧ t = t' := by
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  simp only [wallParam, point₃_zero, point₃_one, point₃_two] at h0 h1 h2
  have hz : z = z' := by
    apply Circle.ext
    apply Complex.ext
    · linarith
    · linarith
  subst hz
  exact ⟨rfl, mul_right_cancel₀ (Real.sqrt_pos.2 (profile_wallParam_pos z)).ne' h2⟩

/-- Every point of the wall is a value of the parametrization. -/
theorem exists_wallParam_eq {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ wall) :
    ∃ (z : Circle) (t : ℝ), t ^ 2 ≤ 1 ∧ wallParam z t = q := by
  obtain ⟨hd, hle⟩ := mem_wall.1 hq
  have hp := profile_pos_of_axisDist hd
  have hd' : (q 0 - 2 / 3) ^ 2 + q 1 ^ 2 = 1 / 36 := hd
  let z : Circle := ⟨((6 * (q 0 - 2 / 3) : ℝ) : ℂ) + ((6 * q 1 : ℝ) : ℂ) * Complex.I, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith⟩
  have hre : (z : ℂ).re = 6 * (q 0 - 2 / 3) := by simp [z]
  have him : (z : ℂ).im = 6 * q 1 := by simp [z]
  have e0 : 2 / 3 + (z : ℂ).re / 6 = q 0 := by rw [hre]; ring
  have e1 : (z : ℂ).im / 6 = q 1 := by rw [him]; ring
  have hs : 0 < √(profile (q 0) (q 1)) := Real.sqrt_pos.2 hp
  refine ⟨z, q 2 / √(profile (q 0) (q 1)), ?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt hp.le]
    exact (div_le_one hp).2 hle
  · refine Eq.trans ?_ (point₃_eta q)
    simp only [wallParam]
    rw [e0, e1]
    congr 1
    field_simp

/-! ### The two rims and the two sides -/

/-- In a subspace, the preimage of a connected subset of the subspace is connected. -/
theorem isConnected_preimage_val {α : Type*} [TopologicalSpace α] {C S : Set α} (hSC : S ⊆ C)
    (hS : IsConnected S) : IsConnected (Subtype.val ⁻¹' S : Set ↥C) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set ↥C) = S := by
    rw [Subtype.image_preimage_val]
    exact inter_eq_self_of_subset_right hSC
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hS.nonempty
    exact ⟨⟨x, hSC hx⟩, hx⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image, himg]
    exact hS.isPreconnected

/-- What is left of the torus, as a subset of the torus with the tunnel. -/
def torusSide : Set ↥carrier := {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1}

/-- The rim of the tunnel on the sheet of sign `s` of the torus. -/
def rim (s : ℝ) : Set ↥carrier :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧ axisDist q = 1 / 36 ∧
    0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2}

/-- The upper rim of the tunnel: the circle in which the wall meets the upper sheet. -/
def upperRim : Set ↥carrier :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧
    ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      1 / 36 ∧ 0 < (q : EuclideanSpace ℝ (Fin 3)) 2}

/-- The lower rim of the tunnel: the circle in which the wall meets the lower sheet. -/
def lowerRim : Set ↥carrier :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧
    ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      1 / 36 ∧ (q : EuclideanSpace ℝ (Fin 3)) 2 < 0}

/-- The rim of the tunnel on the sheet of sign `1` is the upper rim. -/
theorem rim_one : rim 1 = upperRim := by
  ext q
  simp [rim, upperRim, axisDist]

/-- The rim of the tunnel on the sheet of sign `-1` is the lower rim. -/
theorem rim_neg_one : rim (-1) = lowerRim := by
  ext q
  simp [rim, lowerRim, axisDist]

/-- The rim on the sheet of sign `s` is the circle at height `s` of the wall. -/
theorem mem_rim_iff_exists {s : ℝ} (hs : s * s = 1) (x : ↥carrier) :
    x ∈ rim s ↔ ∃ z : Circle, wallParam z s = x := by
  constructor
  · rintro ⟨hstd, hd, hpos⟩
    obtain ⟨z, t, -, hzt⟩ := exists_wallParam_eq (mem_wall_of_axisDist x.2 hd)
    rw [← hzt] at hstd hpos
    have ht : t ^ 2 = 1 := (wallParam_mem_standard_iff z t).1 hstd
    have hr : 0 < √(profile (2 / 3 + (z : ℂ).re / 6) ((z : ℂ).im / 6)) :=
      Real.sqrt_pos.2 (profile_wallParam_pos z)
    have hst : 0 < s * t := by
      simp only [wallParam, point₃_two] at hpos
      rw [← mul_assoc] at hpos
      exact (mul_pos_iff_of_pos_right hr).1 hpos
    have h0 : (t - s) * (t + s) = 0 := by nlinarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have hts : t = s := by linarith
      exact ⟨z, by rw [← hts]; exact hzt⟩
    · exfalso
      have hts : t = -s := by linarith
      rw [hts] at hst
      nlinarith
  · rintro ⟨z, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · have h : wallParam z s ∈ standard 1 := by rw [wallParam_mem_standard_iff, pow_two, hs]
      rwa [hz] at h
    · rw [← hz]
      exact axisDist_wallParam z s
    · rw [← hz]
      simp only [wallParam, point₃_two]
      rw [← mul_assoc, hs, one_mul]
      exact Real.sqrt_pos.2 (profile_wallParam_pos z)

/-- The rim on the sheet of sign `s` as a map of the circle. -/
def rimMap (s : ℝ) (hs : s * s = 1) : C(Circle, ↥carrier) :=
  ⟨fun z => ⟨wallParam z s, Or.inr (wallParam_mem_wall z (by rw [pow_two, hs]))⟩,
    (continuous_wallParam.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The rim of the tunnel on the sheet of sign `s` is parametrized injectively by the circle. -/
theorem rimMap_injective (s : ℝ) (hs : s * s = 1) : Function.Injective (rimMap s hs) :=
  fun _ _ h => (wallParam_injective (congrArg Subtype.val h)).1

/-- The image of `rimMap s hs` is the rim of the tunnel on the sheet of sign `s`. -/
theorem range_rimMap (s : ℝ) (hs : s * s = 1) : range (rimMap s hs) = rim s := by
  ext x
  rw [mem_rim_iff_exists hs]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

/-- Each rim is an embedded circle. -/
theorem isEmbedding_rimMap (s : ℝ) (hs : s * s = 1) : IsEmbedding (rimMap s hs) :=
  ((rimMap s hs).continuous.isClosedEmbedding (rimMap_injective s hs)).isEmbedding

/-- The upper and the lower rim of the tunnel are disjoint. -/
theorem disjoint_upperRim_lowerRim : Disjoint upperRim lowerRim :=
  Set.disjoint_left.2 fun _ h1 h2 => lt_asymm h1.2.2 h2.2.2

/-- What is left of the torus is compact. -/
theorem isCompact_torusSide : IsCompact torusSide := by
  rw [Subtype.isCompact_iff]
  have h : Subtype.val '' torusSide = standard 1 ∩ {q | 1 / 36 ≤ axisDist q} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, le_axisDist_of_mem x.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨q, Or.inl ⟨h1, h2⟩⟩, h1, rfl⟩
  rw [h]
  exact (isCompact_standard 1).inter_right (isClosed_le continuous_const continuous_axisDist)

/-- **What is left of the torus has genus one and two boundary circles.** -/
theorem isOfType_torusSide : IsOfType ↥torusSide 1 2 0 := by
  refine isOfType_torusPart_standard.of_homeomorph ?_
  exact
    { toFun := fun q => ⟨⟨q.1.1, Or.inl ⟨q.1.2, q.2⟩⟩, q.1.2⟩
      invFun := fun q => ⟨⟨q.1.1, q.2⟩, le_axisDist_of_mem q.1.2⟩
      left_inv := fun q => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- **The frontier of what is left of the torus consists of the two rims.** -/
theorem frontier_torusSide : frontier torusSide = upperRim ∪ lowerRim := by
  have hcl : IsClosed torusSide := (isClosed_standard 1).preimage continuous_subtype_val
  rw [← rim_one, ← rim_neg_one]
  apply Subset.antisymm
  · intro x hx
    have hxR : (x : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 := hcl.frontier_subset hx
    have hd : axisDist x = 1 / 36 := by
      by_contra hne
      have hlt : 1 / 36 < axisDist x := lt_of_le_of_ne (le_axisDist_of_mem x.2) (Ne.symm hne)
      have hopen : IsOpen {y : ↥carrier | 1 / 36 < axisDist y} :=
        isOpen_lt continuous_const (continuous_axisDist.comp continuous_subtype_val)
      exact hx.2 (mem_interior.2 ⟨_, fun y hy => mem_standard_of_lt y.2 hy, hopen, hlt⟩)
    have hp := profile_pos_of_axisDist hd
    have h2 := mem_standard_one.1 hxR
    rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
    · exact Or.inr ⟨hxR, hd, by linarith⟩
    · rw [h] at h2
      nlinarith
    · exact Or.inl ⟨hxR, hd, by linarith⟩
  · -- a point of a rim is a limit of points of the wall off the torus
    have key : ∀ s : ℝ, s * s = 1 → rim s ⊆ frontier torusSide := by
      intro s hs x hx
      obtain ⟨z, hz⟩ := (mem_rim_iff_exists hs x).1 hx
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure hx.1, ?_⟩
      have hcos : ∀ θ : ℝ, (s * Real.cos θ) ^ 2 = Real.cos θ ^ 2 := fun θ => by
        rw [mul_pow, pow_two s, hs, one_mul]
      let c : ℝ → ↥carrier := fun θ => ⟨wallParam z (s * Real.cos θ),
        Or.inr (wallParam_mem_wall z (by rw [hcos]; exact Real.cos_sq_le_one θ))⟩
      have hcc : Continuous c := (continuous_wallParam.comp (continuous_const.prodMk
        (continuous_const.mul Real.continuous_cos))).subtype_mk _
      have h0 : c 0 = x := Subtype.ext (by
        change wallParam z (s * Real.cos 0) = x
        rw [Real.cos_zero, mul_one]
        exact hz)
      have hmem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) Real.pi) := by
        rw [closure_Ioo Real.pi_pos.ne]
        exact ⟨le_rfl, Real.pi_pos.le⟩
      have h1 : c 0 ∈ closure (c '' Ioo (0 : ℝ) Real.pi) :=
        image_closure_subset_closure_image hcc ⟨0, hmem, rfl⟩
      rw [h0] at h1
      refine closure_mono ?_ h1
      rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      change ¬ wallParam z (s * Real.cos θ) ∈ standard 1
      rw [wallParam_mem_standard_iff, hcos]
      intro h
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    rintro x (hx | hx)
    · exact key 1 (one_mul 1) hx
    · exact key (-1) (by norm_num) hx

/-- **Neither rim separates.**  The complement of the rim on the sheet of sign `s` in the torus
with the tunnel is connected: it is the union of what is left of the torus and of the wall, each
without this rim, and these meet in the other rim. -/
theorem isConnected_compl_rim {s : ℝ} (hs : s * s = 1) : IsConnected (rim s)ᶜ := by
  have hA := (isConnected_torusPart_diff_rim hs).image (Subtype.val : standard 1 → _)
    continuous_subtype_val.continuousOn
  have hcont : Continuous fun p : Circle × ℝ => wallParam p.1 (s * p.2) :=
    continuous_wallParam.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hsq : ∀ τ : ℝ, (s * τ) ^ 2 = τ ^ 2 := fun τ => by rw [mul_pow, pow_two s, hs, one_mul]
  have hB : IsConnected ((fun p : Circle × ℝ => wallParam p.1 (s * p.2)) ''
      (univ ×ˢ Ico (-1 : ℝ) 1)) :=
    ⟨⟨_, (1, -1), ⟨mem_univ _, by norm_num⟩, rfl⟩,
      (isPreconnected_univ.prod isPreconnected_Ico).image _ hcont.continuousOn⟩
  have hr : ∀ z : Circle, 0 < √(profile (2 / 3 + (z : ℂ).re / 6) ((z : ℂ).im / 6)) := fun z =>
    Real.sqrt_pos.2 (profile_wallParam_pos z)
  have hAB : ((Subtype.val : standard 1 → _) '' {q : standard 1 |
      (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → 1 / 36 < axisDist q) ∧
      (s * (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → 1 / 36 ≤ axisDist q)} ∩
      (fun p : Circle × ℝ => wallParam p.1 (s * p.2)) '' (univ ×ˢ Ico (-1 : ℝ) 1)).Nonempty := by
    refine ⟨wallParam 1 (s * -1), ⟨⟨wallParam 1 (s * -1),
      (wallParam_mem_standard_iff _ _).2 (by rw [hsq]; norm_num)⟩, ⟨fun h => ?_, fun _ => ?_⟩,
      rfl⟩, (1, -1), ⟨mem_univ _, by norm_num⟩, rfl⟩
    · exfalso
      simp only [wallParam, point₃_two] at h
      rw [← mul_assoc, ← mul_assoc, hs, one_mul] at h
      nlinarith [hr 1]
    · rw [axisDist_wallParam]
  have hU := hA.union hAB hB
  have hpre : (rim s)ᶜ = Subtype.val ⁻¹' (Subtype.val '' {q : standard 1 |
      (0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2 → 1 / 36 < axisDist q) ∧
      (s * (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → 1 / 36 ≤ axisDist q)} ∪
      (fun p : Circle × ℝ => wallParam p.1 (s * p.2)) '' (univ ×ˢ Ico (-1 : ℝ) 1)) := by
    ext x
    constructor
    · intro hx
      by_cases hstd : (x : EuclideanSpace ℝ (Fin 3)) ∈ standard 1
      · exact Or.inl ⟨⟨x, hstd⟩, ⟨fun h => lt_of_le_of_ne (le_axisDist_of_mem x.2)
          fun heq => hx ⟨hstd, heq.symm, h⟩, fun _ => le_axisDist_of_mem x.2⟩, rfl⟩
      · obtain ⟨z, t, ht, hzt⟩ := exists_wallParam_eq
          (mem_wall_of_axisDist x.2 (axisDist_of_notMem x.2 hstd))
        have ht1 : t ^ 2 ≠ 1 := fun h => hstd (by
          rw [← hzt]
          exact (wallParam_mem_standard_iff z t).2 h)
        have ht2 : t ^ 2 < 1 := lt_of_le_of_ne ht ht1
        refine Or.inr ⟨(z, s * t), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · have := hsq t
          nlinarith
        · have := hsq t
          nlinarith
        · change wallParam z (s * (s * t)) = x
          rw [← mul_assoc, hs, one_mul]
          exact hzt
    · rintro (⟨q, ⟨ha, -⟩, hq⟩ | ⟨⟨z, τ⟩, ⟨-, hτ1, hτ2⟩, hp⟩) ⟨hstd, hd, hpos⟩
      · rw [← hq] at hd hpos
        exact absurd hd (ha hpos).ne'
      · have hp' : wallParam z (s * τ) = x := hp
        rw [← hp'] at hstd hpos
        have h1 : τ ^ 2 = 1 := by
          rw [← hsq]
          exact (wallParam_mem_standard_iff z _).1 hstd
        have h2 : τ = -1 := by
          have h0 : (τ - 1) * (τ + 1) = 0 := by nlinarith
          rcases mul_eq_zero.1 h0 with h3 | h3
          · exact absurd (by linarith : τ = 1) hτ2.ne
          · linarith
        simp only [wallParam, point₃_two] at hpos
        rw [← mul_assoc, ← mul_assoc, hs, one_mul, h2] at hpos
        nlinarith [hr z]
  rw [hpre]
  refine isConnected_preimage_val ?_ hU
  rintro q (⟨q', ⟨ha, hb⟩, rfl⟩ | ⟨⟨z, τ⟩, ⟨-, hτ1, hτ2⟩, rfl⟩)
  · refine Or.inl ⟨q'.2, ?_⟩
    by_cases h : 0 < s * (q' : EuclideanSpace ℝ (Fin 3)) 2
    · exact (ha h).le
    · exact hb (not_lt.1 h)
  · exact Or.inr (wallParam_mem_wall z (by rw [hsq]; nlinarith))

/-! ### The two rims are homologous -/

/-- The rim on the sheet of sign `s` as a map of the circle into the complement of the empty
subset of the torus with the tunnel. -/
def rimLoop (s : ℝ) (hs : s * s = 1) : C(Circle, ↥(∅ : Set ↥carrier)ᶜ) :=
  ⟨fun z => ⟨rimMap s hs z, Set.notMem_empty _⟩, (rimMap s hs).continuous.subtype_mk _⟩

/-- The rim of the tunnel on the sheet of sign `s`, as a map into the complement of the empty set,
is injective. -/
theorem rimLoop_injective (s : ℝ) (hs : s * s = 1) : Function.Injective (rimLoop s hs) :=
  fun _ _ h => rimMap_injective s hs (congrArg Subtype.val h)

/-- The image of `rimLoop s hs` is the rim of the tunnel on the sheet of sign `s`. -/
theorem range_rimLoop (s : ℝ) (hs : s * s = 1) :
    range (rimLoop s hs) = Subtype.val ⁻¹' rim s := by
  ext x
  rw [Set.mem_preimage, ← range_rimMap s hs]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

/-- The two rims are homotopic, through the horizontal circles of the wall. -/
theorem rimLoop_homotopic :
    (rimLoop 1 (one_mul 1)).Homotopic (rimLoop (-1) (by norm_num)) := by
  refine ⟨⟨⟨fun q => ⟨⟨wallParam q.2 (1 - 2 * (q.1 : ℝ)),
    Or.inr (wallParam_mem_wall q.2 (by nlinarith [q.1.2.1, q.1.2.2]))⟩, Set.notMem_empty _⟩,
    ?_⟩, ?_, ?_⟩⟩
  · exact ((continuous_wallParam.comp (continuous_snd.prodMk (continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))).subtype_mk
        _).subtype_mk _
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change wallParam z (1 - 2 * ((0 : unitInterval) : ℝ)) = wallParam z 1
    rw [Set.Icc.coe_zero, mul_zero, sub_zero]
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change wallParam z (1 - 2 * ((1 : unitInterval) : ℝ)) = wallParam z (-1)
    rw [Set.Icc.coe_one]
    norm_num

/-- **The two rims are homologous.**  There are singular one-simplices of the torus with the
tunnel running once around the upper and the lower rim (equal at the two vertices, injective
otherwise, with the rims as ranges) whose chains are homologous cycles. -/
theorem exists_homologous_loops :
    ∃ σ τ : C(stdSimplex ℝ (Fin 2), ↥(∅ : Set ↥carrier)ᶜ),
      (σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) ∧
        (∀ s t, σ s = σ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range σ = Subtype.val ⁻¹' upperRim) ∧
      (τ (stdSimplex.vertex 0) = τ (stdSimplex.vertex 1) ∧
        (∀ s t, τ s = τ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range τ = Subtype.val ⁻¹' lowerRim) ∧
      cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set ↥carrier)ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ) =
        cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set ↥carrier)ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 τ) := by
  refine ⟨(rimLoop 1 (one_mul 1)).comp Circle.loopSimplex,
    (rimLoop (-1) (by norm_num)).comp Circle.loopSimplex, ?_, ?_,
    Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ rimLoop_homotopic⟩
  · rw [← rim_one, ← range_rimLoop 1 (one_mul 1)]
    exact Circle.loopSimplex_comp_spec _ (rimLoop_injective 1 _)
  · rw [← rim_neg_one, ← range_rimLoop (-1) (by norm_num)]
    exact Circle.loopSimplex_comp_spec _ (rimLoop_injective (-1) _)

/-! ### The regions bounded by the two rims -/

/-- What is left of the torus is preconnected off the rims. -/
theorem isPreconnected_torusOpen : IsPreconnected {x : ↥carrier | 1 / 36 < axisDist x} := by
  have h : {x : ↥carrier | 1 / 36 < axisDist x} = Subtype.val ⁻¹'
      ((Subtype.val : standard 1 → EuclideanSpace ℝ (Fin 3)) ''
        {q : standard 1 | 1 / 36 < axisDist q}) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, mem_standard_of_lt x.2 hx⟩, hx, rfl⟩
    · rintro ⟨q, hq, hqx⟩
      change 1 / 36 < axisDist x
      rw [← hqx]
      exact hq
  rw [h]
  refine (isConnected_preimage_val ?_
    (isConnected_torusPart_open.image _ continuous_subtype_val.continuousOn)).isPreconnected
  rintro _ ⟨q, hq, rfl⟩
  exact Or.inl ⟨q.2, (show 1 / 36 < axisDist q from hq).le⟩

/-- The wall is preconnected off the rims. -/
theorem isPreconnected_compl_torusSide : IsPreconnected torusSideᶜ := by
  have h : torusSideᶜ = Subtype.val ⁻¹'
      ((fun p : Circle × ℝ => wallParam p.1 p.2) '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, t, ht, hzt⟩ := exists_wallParam_eq
        (mem_wall_of_axisDist x.2 (axisDist_of_notMem x.2 hx))
      have ht1 : t ^ 2 ≠ 1 := fun h => hx (by
        change (x : EuclideanSpace ℝ (Fin 3)) ∈ standard 1
        rw [← hzt]
        exact (wallParam_mem_standard_iff z t).2 h)
      have ht2 : t ^ 2 < 1 := lt_of_le_of_ne ht ht1
      exact ⟨(z, t), ⟨mem_univ _, by constructor <;> nlinarith⟩, hzt⟩
    · rintro ⟨⟨z, t⟩, ⟨-, ht1, ht2⟩, hp⟩ hx
      have hp' : wallParam z t = x := hp
      have hx' : (x : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 := hx
      rw [← hp', wallParam_mem_standard_iff] at hx'
      nlinarith
  have hW : IsConnected ((fun p : Circle × ℝ => wallParam p.1 p.2) ''
      (univ ×ˢ Ioo (-1 : ℝ) 1)) :=
    ⟨⟨_, (1, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩,
      (isPreconnected_univ.prod isPreconnected_Ioo).image _ continuous_wallParam.continuousOn⟩
  rw [h]
  refine (isConnected_preimage_val ?_ hW).isPreconnected
  rintro _ ⟨⟨z, t⟩, ⟨-, ht1, ht2⟩, rfl⟩
  exact Or.inr (wallParam_mem_wall z (by nlinarith))

/-- The wall of the tunnel, as a subset of the torus with the tunnel. -/
def wallSide : Set ↥carrier := {x | axisDist x = 1 / 36}

/-- **The wall of the tunnel is a cylinder**: a surface of genus zero with two boundary
circles. -/
theorem isOfType_wallSide : IsOfType ↥wallSide 0 2 0 := by
  let f : Circle × unitInterval → ↥wallSide := fun p =>
    ⟨⟨wallParam p.1 (2 * (p.2 : ℝ) - 1),
      Or.inr (wallParam_mem_wall p.1 (by nlinarith [p.2.2.1, p.2.2.2]))⟩, axisDist_wallParam _ _⟩
  have hf : Continuous f := ((continuous_wallParam.comp (continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      continuous_const))).subtype_mk _).subtype_mk _
  have hinj : Function.Injective f := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    obtain ⟨h1, h2⟩ := wallParam_injective
      (congrArg (fun x : ↥wallSide => ((x : ↥carrier) : EuclideanSpace ℝ (Fin 3))) h)
    exact Prod.ext h1 (Subtype.ext (by linarith))
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨z, t, ht, hzt⟩ := exists_wallParam_eq (mem_wall_of_axisDist x.2 hx)
    refine ⟨(z, ⟨(t + 1) / 2, by constructor <;> nlinarith⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change wallParam z (2 * ((t + 1) / 2) - 1) = x
    rw [← hzt]
    congr 1
    ring
  exact isOfType_cylinder.of_homeomorph
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf)

/-- The points of the two rims are the points of the torus at distance `1/6` from the axis of
the tunnel. -/
theorem mem_rims_iff (x : ↥carrier) : x ∈ upperRim ∪ lowerRim ↔
    (x : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧ axisDist x = 1 / 36 := by
  constructor
  · rintro (h | h)
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩
  · rintro ⟨h1, h2⟩
    have hp := profile_pos_of_axisDist h2
    have h3 := mem_standard_one.1 h1
    rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
    · exact Or.inr ⟨h1, h2, h⟩
    · rw [h] at h3
      nlinarith
    · exact Or.inl ⟨h1, h2, h⟩

/-- **The regions bounded by the two rims.**  A closed subset of the torus with the tunnel
whose frontier consists of the two rims is what is left of the torus, or the wall of the
tunnel, or the union of the two rims. -/
theorem eq_of_frontier_eq {R : Set ↥carrier} (hR : IsClosed R)
    (hf : frontier R = upperRim ∪ lowerRim) :
    R = torusSide ∨ R = wallSide ∨ R = upperRim ∪ lowerRim := by
  have hsub : upperRim ∪ lowerRim ⊆ R := by
    rw [← hf]
    exact hR.frontier_subset
  have h1 : Disjoint {x : ↥carrier | 1 / 36 < axisDist x} (frontier R) := by
    rw [hf]
    exact disjoint_left.2 fun x hx hx' => (ne_of_gt hx) ((mem_rims_iff x).1 hx').2
  have h2 : Disjoint torusSideᶜ (frontier R) := by
    rw [hf]
    exact disjoint_left.2 fun x hx hx' => hx ((mem_rims_iff x).1 hx').1
  have hlt : ∀ x : ↥carrier, axisDist x ≠ 1 / 36 → 1 / 36 < axisDist x := fun x hx =>
    lt_of_le_of_ne (le_axisDist_of_mem x.2) (Ne.symm hx)
  rcases TorusMeridian.subset_or_disjoint_of_disjoint_frontier isPreconnected_torusOpen h1
    with ha | ha <;>
  rcases TorusMeridian.subset_or_disjoint_of_disjoint_frontier isPreconnected_compl_torusSide h2
    with hb | hb
  · -- the whole space has empty frontier
    exfalso
    have huniv : R = univ := eq_univ_of_forall fun x => by
      by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ standard 1
      · by_cases hd : axisDist x = 1 / 36
        · exact hsub ((mem_rims_iff x).2 ⟨hx, hd⟩)
        · exact ha (hlt x hd)
      · exact hb hx
    have hne : (upperRim ∪ lowerRim).Nonempty := ⟨rimMap 1 (one_mul 1) 1, Or.inl (by
      rw [← rim_one, ← range_rimMap 1 (one_mul 1)]
      exact mem_range_self _)⟩
    rw [← hf, huniv, frontier_univ] at hne
    exact Set.not_nonempty_empty hne
  · -- what is left of the torus
    left
    ext x
    constructor
    · intro hx
      by_contra hn
      exact disjoint_left.1 hb hn hx
    · intro hx
      by_cases hd : axisDist x = 1 / 36
      · exact hsub ((mem_rims_iff x).2 ⟨hx, hd⟩)
      · exact ha (hlt x hd)
  · -- the wall
    right
    left
    ext x
    constructor
    · intro hx
      by_contra hn
      exact disjoint_left.1 ha (hlt x hn) hx
    · intro hx
      by_cases hstd : (x : EuclideanSpace ℝ (Fin 3)) ∈ standard 1
      · exact hsub ((mem_rims_iff x).2 ⟨hstd, hx⟩)
      · exact hb hstd
  · -- the two rims alone
    right
    right
    ext x
    constructor
    · intro hx
      rw [mem_rims_iff]
      refine ⟨?_, ?_⟩
      · by_contra hn
        exact disjoint_left.1 hb hn hx
      · by_contra hn
        exact disjoint_left.1 ha (hlt x hn) hx
    · exact fun hx => hsub hx

/-- The union of the two rims is not connected: the height is positive on one and negative on
the other. -/
theorem not_isPreconnected_rims : ¬ IsPreconnected (upperRim ∪ lowerRim) := by
  intro h
  have hcont : Continuous fun x : ↥carrier => (x : EuclideanSpace ℝ (Fin 3)) 2 :=
    (continuous_coord 2).comp continuous_subtype_val
  have himg := h.image _ hcont.continuousOn
  have ha : rimMap 1 (one_mul 1) 1 ∈ upperRim := by
    rw [← rim_one, ← range_rimMap 1 (one_mul 1)]
    exact mem_range_self _
  have hb : rimMap (-1) (by norm_num) 1 ∈ lowerRim := by
    rw [← rim_neg_one, ← range_rimMap (-1) (by norm_num)]
    exact mem_range_self _
  obtain ⟨x, hx, hx0⟩ := himg.Icc_subset ⟨_, Or.inr hb, rfl⟩ ⟨_, Or.inl ha, rfl⟩
    ⟨hb.2.2.le, ha.2.2.le⟩
  have hx0' : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := hx0
  rcases hx with hx | hx
  · exact absurd hx0' hx.2.2.ne'
  · exact absurd hx0' hx.2.2.ne

/-! ### The rims of the two caps on the torus itself -/

/-- The rim of the cap on the sheet of sign `s`, as a subset of the torus. -/
def capRim (s : ℝ) : Set ↥(standard 1) :=
  {q | axisDist q = 1 / 36 ∧ 0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2}

/-- The rim of the cap on the upper sheet is the set of the points of the torus of positive height
over the circle of radius `1/6` about `(2/3, 0)`. -/
theorem capRim_one : capRim 1 = {q : ↥(standard 1) |
    ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      1 / 36 ∧ 0 < (q : EuclideanSpace ℝ (Fin 3)) 2} := by
  ext q
  simp [capRim, axisDist]

/-- The rim of the cap on the lower sheet is the set of the points of the torus of negative height
over the circle of radius `1/6` about `(2/3, 0)`. -/
theorem capRim_neg_one : capRim (-1) = {q : ↥(standard 1) |
    ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      1 / 36 ∧ (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} := by
  ext q
  simp [capRim, axisDist]

/-- The point of the unit circle of the plane given by a point of `Circle`. -/
def circleVec (z : Circle) : EuclideanSpace ℝ (Fin 2) := planePoint (z : ℂ).re (z : ℂ).im

/-- The point of the plane given by a point of `Circle` has norm one. -/
theorem norm_circleVec (z : Circle) : ‖circleVec z‖ = 1 := by
  have h : ‖circleVec z‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]
    exact circle_re_sq_add_im_sq z
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The map `circleVec` of the circle into the plane is continuous. -/
theorem continuous_circleVec : Continuous circleVec :=
  continuous_planePoint (Complex.continuous_re.comp continuous_subtype_val)
    (Complex.continuous_im.comp continuous_subtype_val)

/-- The circle of radius `u / 6` about the centre of the cap on the sheet of sign `s`. -/
def capCircle (s u : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  capParam s (1 / 6) (u • circleVec z)

/-- The circles `capCircle s u` depend continuously on the radius parameter `u` and on the point of
the circle. -/
theorem continuous_capCircle (s : ℝ) :
    Continuous fun p : ℝ × Circle => capCircle s p.1 p.2 :=
  (continuous_capParam s (1 / 6)).comp
    (continuous_fst.smul (continuous_circleVec.comp continuous_snd))

/-- For `|u| ≤ 1` the circle `capCircle s u` lies on the sheet of sign `s` of the torus. -/
theorem capCircle_mem {s : ℝ} (hs : s * s = 1) {u : ℝ} (hu : |u| ≤ 1) (z : Circle) :
    capCircle s u z ∈ standard 1 ∩ {q | 0 < s * q 2} :=
  capParam_mem hs (by norm_num) (by norm_num) (by
    rw [norm_smul, norm_circleVec, mul_one, Real.norm_eq_abs]
    linarith)

/-- The points of the circle `capCircle s u` have squared distance `u² / 36` from the axis of the
tunnel. -/
theorem axisDist_capCircle (s u : ℝ) (z : Circle) :
    axisDist (capCircle s u z) = u ^ 2 / 36 := by
  rw [capCircle, axisDist_capParam, norm_smul, norm_circleVec, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The circle `capCircle s 1` is the rim of the wall of the tunnel at the height `s`. -/
theorem capCircle_one (s : ℝ) (z : Circle) : capCircle s 1 z = wallParam z s := by
  rw [capCircle, one_smul]
  simp only [capParam, wallParam, circleVec, planePoint_zero, planePoint_one]
  have h0 : 2 / 3 + 1 / 6 * (z : ℂ).re = 2 / 3 + (z : ℂ).re / 6 := by ring
  have h1 : 1 / 6 * (z : ℂ).im = (z : ℂ).im / 6 := by ring
  rw [h0, h1]

/-- The rim of the cap of sign `s` as a map of the circle into the torus. -/
def capRimMap (s : ℝ) (hs : s * s = 1) : C(Circle, ↥(standard 1)) :=
  ⟨fun z => ⟨wallParam z s, (wallParam_mem_standard_iff z s).2 (by rw [pow_two, hs])⟩,
    (continuous_wallParam.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The rim of the cap of sign `s` is parametrized injectively by the circle. -/
theorem capRimMap_injective (s : ℝ) (hs : s * s = 1) : Function.Injective (capRimMap s hs) :=
  fun _ _ h => (wallParam_injective (congrArg Subtype.val h)).1

/-- The image of `capRimMap s hs` is the rim of the cap of sign `s`. -/
theorem range_capRimMap (s : ℝ) (hs : s * s = 1) : range (capRimMap s hs) = capRim s := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨axisDist_wallParam z s, ?_⟩
    change 0 < s * wallParam z s 2
    simp only [wallParam, point₃_two]
    rw [← mul_assoc, hs, one_mul]
    exact Real.sqrt_pos.2 (profile_wallParam_pos z)
  · rintro ⟨hd, hpos⟩
    have hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ carrier := Or.inl ⟨x.2, hd.ge⟩
    obtain ⟨z, hz⟩ := (mem_rim_iff_exists hs ⟨x, hx⟩).1 ⟨x.2, hd, hpos⟩
    exact ⟨z, Subtype.ext hz⟩

/-- Each rim is an embedded circle of the torus. -/
theorem isEmbedding_capRimMap (s : ℝ) (hs : s * s = 1) : IsEmbedding (capRimMap s hs) :=
  ((capRimMap s hs).continuous.isClosedEmbedding (capRimMap_injective s hs)).isEmbedding

/-- The rims of the two caps are disjoint. -/
theorem disjoint_capRim : Disjoint (capRim 1) (capRim (-1)) :=
  Set.disjoint_left.2 fun q h1 h2 => by
    have a1 : 0 < 1 * (q : EuclideanSpace ℝ (Fin 3)) 2 := h1.2
    have a2 : 0 < -1 * (q : EuclideanSpace ℝ (Fin 3)) 2 := h2.2
    linarith

/-- **Each rim separates the torus.**  The complement of the rim of a cap is the union of the
open cap and of what is left of the torus without the closed cap, two disjoint non-empty open
sets. -/
theorem not_isPreconnected_compl_capRim {s : ℝ} (hs : s * s = 1) :
    ¬ IsPreconnected (capRim s)ᶜ := by
  intro h
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hcd : Continuous fun q : ↥(standard 1) => axisDist q :=
    continuous_axisDist.comp continuous_subtype_val
  have hc2 : Continuous fun q : ↥(standard 1) => s * (q : EuclideanSpace ℝ (Fin 3)) 2 :=
    continuous_const.mul ((continuous_coord 2).comp continuous_subtype_val)
  have hU : IsOpen {q : ↥(standard 1) | axisDist q < 1 / 36 ∧
      0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2} :=
    (isOpen_lt hcd continuous_const).inter (isOpen_lt continuous_const hc2)
  have hV : IsOpen {q : ↥(standard 1) | 1 / 36 < axisDist q ∨
      s * (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} :=
    (isOpen_lt continuous_const hcd).union (isOpen_lt hc2 continuous_const)
  have hcover : (capRim s)ᶜ ⊆ {q : ↥(standard 1) | axisDist q < 1 / 36 ∧
      0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2} ∪ {q : ↥(standard 1) | 1 / 36 < axisDist q ∨
      s * (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} := by
    intro q hq
    by_cases h1 : 0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2
    · rcases lt_trichotomy (axisDist q) (1 / 36) with h2 | h2 | h2
      · exact Or.inl ⟨h2, h1⟩
      · exact absurd ⟨h2, h1⟩ hq
      · exact Or.inr (Or.inl h2)
    · rcases (not_lt.1 h1).lt_or_eq with h2 | h2
      · exact Or.inr (Or.inr h2)
      · have h0 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact absurd h3 hs0
          · exact h3
        have := le_axisDist_of_eq_zero q.2 h0
        exact Or.inr (Or.inl (by linarith))
  have hcentre := capCircle_mem hs (u := 0) (by simp) 1
  have hcd0 : axisDist (capCircle s 0 1) = 0 := by
    rw [axisDist_capCircle]
    norm_num
  have hbase : axisDist (basePoint : EuclideanSpace ℝ (Fin 3)) = 25 / 9 := by
    change axisDist (point₃ (-1) 0 0) = 25 / 9
    simp only [axisDist, point₃_zero, point₃_one]
    norm_num
  obtain ⟨x, -, hxU, hxV⟩ := h _ _ hU hV hcover
    ⟨⟨capCircle s 0 1, hcentre.1⟩, fun hr => by
        have h3 : axisDist (capCircle s 0 1) = 1 / 36 := hr.1
        rw [hcd0] at h3
        norm_num at h3, by
        change axisDist (capCircle s 0 1) < 1 / 36
        rw [hcd0]
        norm_num, hcentre.2⟩
    ⟨basePoint, fun hr => by
        have h3 : axisDist (basePoint : EuclideanSpace ℝ (Fin 3)) = 1 / 36 := hr.1
        rw [hbase] at h3
        norm_num at h3, Or.inl (by
        rw [hbase]
        norm_num)⟩
  rcases hxV with h1 | h1
  · exact absurd hxU.1 (not_lt.2 h1.le)
  · exact absurd hxU.2 (not_lt.2 h1.le)

/-- What is left of the torus without the two open caps is compact. -/
theorem isCompact_capsOutside : IsCompact {q : ↥(standard 1) | 1 / 36 ≤ axisDist q} := by
  have : CompactSpace ↥(standard 1) := isCompact_iff_compactSpace.1 (isCompact_standard 1)
  exact (isClosed_le continuous_const
    (continuous_axisDist.comp continuous_subtype_val)).isCompact

/-- **The frontier of what is left of the torus, in the torus, consists of the two rims.** -/
theorem frontier_capsOutside :
    frontier {q : ↥(standard 1) | 1 / 36 ≤ axisDist q} = capRim 1 ∪ capRim (-1) := by
  have hcd : Continuous fun q : ↥(standard 1) => axisDist q :=
    continuous_axisDist.comp continuous_subtype_val
  have hcl : IsClosed {q : ↥(standard 1) | 1 / 36 ≤ axisDist q} :=
    isClosed_le continuous_const hcd
  apply Subset.antisymm
  · intro x hx
    have hxR : 1 / 36 ≤ axisDist x := hcl.frontier_subset hx
    have hd : axisDist x = 1 / 36 := by
      by_contra hne
      have hlt : 1 / 36 < axisDist x := lt_of_le_of_ne hxR (Ne.symm hne)
      exact hx.2 (mem_interior.2 ⟨{q : ↥(standard 1) | 1 / 36 < axisDist q},
        fun y (hy : 1 / 36 < axisDist y) => (hy.le : 1 / 36 ≤ axisDist y),
        isOpen_lt continuous_const hcd, hlt⟩)
    rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
    · exact Or.inr ⟨hd, by linarith⟩
    · have := le_axisDist_of_eq_zero x.2 h
      linarith
    · exact Or.inl ⟨hd, by linarith⟩
  · -- a point of a rim is a limit of points of the open cap
    have key : ∀ s : ℝ, s * s = 1 →
        capRim s ⊆ frontier {q : ↥(standard 1) | 1 / 36 ≤ axisDist q} := by
      intro s hs x hx
      obtain ⟨z, hz⟩ : ∃ z, capRimMap s hs z = x := by
        rw [← range_capRimMap s hs] at hx
        exact hx
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure hx.1.ge, ?_⟩
      let c : ℝ → ↥(standard 1) := fun θ => ⟨capCircle s (Real.cos θ) z,
        (capCircle_mem hs (Real.abs_cos_le_one θ) z).1⟩
      have hcc : Continuous c := ((continuous_capCircle s).comp
        (Real.continuous_cos.prodMk continuous_const)).subtype_mk _
      have h0 : c 0 = x := Subtype.ext (by
        change capCircle s (Real.cos 0) z = x
        rw [Real.cos_zero, capCircle_one]
        exact congrArg Subtype.val hz)
      have hmem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) Real.pi) := by
        rw [closure_Ioo Real.pi_pos.ne]
        exact ⟨le_rfl, Real.pi_pos.le⟩
      have h1 : c 0 ∈ closure (c '' Ioo (0 : ℝ) Real.pi) :=
        image_closure_subset_closure_image hcc ⟨0, hmem, rfl⟩
      rw [h0] at h1
      refine closure_mono ?_ h1
      rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      change ¬ (1 / 36 ≤ axisDist (capCircle s (Real.cos θ) z))
      rw [axisDist_capCircle]
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    rintro x (hx | hx)
    · exact key 1 (one_mul 1) hx
    · exact key (-1) (by norm_num) hx

/-! ### The two rims are homologous in the torus -/

/-- The rim of the cap of sign `s` as a map of the circle into the complement of the empty
subset of the torus. -/
def capRimLoop (s : ℝ) (hs : s * s = 1) : C(Circle, ↥(∅ : Set ↥(standard 1))ᶜ) :=
  ⟨fun z => ⟨capRimMap s hs z, Set.notMem_empty _⟩, (capRimMap s hs).continuous.subtype_mk _⟩

/-- The rim of the cap of sign `s`, as a map into the complement of the empty set, is injective. -/
theorem capRimLoop_injective (s : ℝ) (hs : s * s = 1) :
    Function.Injective (capRimLoop s hs) :=
  fun _ _ h => capRimMap_injective s hs (congrArg Subtype.val h)

/-- The image of `capRimLoop s hs` is the rim of the cap of sign `s`. -/
theorem range_capRimLoop (s : ℝ) (hs : s * s = 1) :
    range (capRimLoop s hs) = Subtype.val ⁻¹' capRim s := by
  ext x
  rw [Set.mem_preimage, ← range_capRimMap s hs]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

/-- For a point `t` of the unit interval, `|1 - t| ≤ 1`. -/
theorem abs_one_sub_le (t : unitInterval) : |1 - (t : ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

/-- The centre of the cap on the sheet of sign `s`. -/
def capCentre (s : ℝ) (hs : s * s = 1) : ↥(∅ : Set ↥(standard 1))ᶜ :=
  ⟨⟨capCircle s 0 1, (capCircle_mem hs (by simp) 1).1⟩, Set.notMem_empty _⟩

/-- Each rim is null-homotopic in the torus: it shrinks to the centre of its cap. -/
theorem capRimLoop_homotopic_const (s : ℝ) (hs : s * s = 1) :
    (capRimLoop s hs).Homotopic (ContinuousMap.const Circle (capCentre s hs)) := by
  refine ⟨⟨⟨fun q => ⟨⟨capCircle s (1 - (q.1 : ℝ)) q.2,
    (capCircle_mem hs (abs_one_sub_le q.1) q.2).1⟩, Set.notMem_empty _⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (((continuous_capCircle s).comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).subtype_mk
        _).subtype_mk _
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change capCircle s (1 - ((0 : unitInterval) : ℝ)) z = wallParam z s
    rw [Set.Icc.coe_zero, sub_zero, capCircle_one]
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change capCircle s (1 - ((1 : unitInterval) : ℝ)) z = capCircle s 0 1
    rw [Set.Icc.coe_one, sub_self]
    simp only [capCircle, zero_smul]

/-- The two rims are homotopic in the torus: each shrinks to a point, and the torus is
path-connected. -/
theorem capRimLoop_homotopic :
    (capRimLoop 1 (one_mul 1)).Homotopic (capRimLoop (-1) (by norm_num)) := by
  have h1 : PathConnectedSpace ↥(standard 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier 1)
  have h2 : PathConnectedSpace ↥(∅ : Set ↥(standard 1))ᶜ := by
    rw [← isPathConnected_iff_pathConnectedSpace, Set.compl_empty]
    exact isPathConnected_univ
  exact ((capRimLoop_homotopic_const 1 _).trans (ContinuousMap.homotopic_const_iff.2
    (PathConnectedSpace.joined _ _))).trans (capRimLoop_homotopic_const (-1) _).symm

/-- **The rims of the two caps are homologous in the torus.**  There are singular one-simplices
of the torus running once around the rim of the upper and of the lower cap (equal at the two
vertices, injective otherwise, with the rims as ranges) whose chains are homologous cycles. -/
theorem exists_homologous_capRim_loops :
    ∃ σ τ : C(stdSimplex ℝ (Fin 2), ↥(∅ : Set ↥(standard 1))ᶜ),
      (σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) ∧
        (∀ s t, σ s = σ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range σ = Subtype.val ⁻¹' capRim 1) ∧
      (τ (stdSimplex.vertex 0) = τ (stdSimplex.vertex 1) ∧
        (∀ s t, τ s = τ t → s = t ∨ (s = stdSimplex.vertex 0 ∧ t = stdSimplex.vertex 1) ∨
          (s = stdSimplex.vertex 1 ∧ t = stdSimplex.vertex 0)) ∧
        range τ = Subtype.val ⁻¹' capRim (-1)) ∧
      cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set ↥(standard 1))ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ) =
        cycleClass ℤ (singularChainComplexB ℤ ↥(∅ : Set ↥(standard 1))ᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 τ) := by
  refine ⟨(capRimLoop 1 (one_mul 1)).comp Circle.loopSimplex,
    (capRimLoop (-1) (by norm_num)).comp Circle.loopSimplex, ?_, ?_,
    Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ capRimLoop_homotopic⟩
  · rw [← range_capRimLoop 1 (one_mul 1)]
    exact Circle.loopSimplex_comp_spec _ (capRimLoop_injective 1 _)
  · rw [← range_capRimLoop (-1) (by norm_num)]
    exact Circle.loopSimplex_comp_spec _ (capRimLoop_injective (-1) _)

end Surface.TorusTunnel
