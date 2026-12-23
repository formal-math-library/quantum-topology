/-
The square formed by two faces of an ideal triangulation glued along an edge, as the image of a
plane square.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The square of two faces glued along an edge

Let `f₁ ≠ f₂` be two faces of an ideal triangulation `T` glued along the side `k₁` of `f₁` and
the side `k₂` of `f₂`.  The two faces form a square, which this file parametrises by the plane
square `[-1, 1] × [-1, 1]`, the closed unit ball of `ℝ × ℝ`, without its four corners: the
diagonal `x = y` is the common edge, the triangle `x ≤ y` is laid affinely on `f₁` and the
triangle `y ≤ x` on `f₂`.  The other sides of the two faces may be glued to each other, so the
parametrisation is a closed map with finite fibres, injective on the open square.

## Main definitions

* `Surface.SquareChart.Square`, `Surface.SquareChart.Punctured`: the closed plane square, and
  the square without its corners.
* `Surface.SquareChart.chart T f₁ k₁ f₂ k₂`: the parametrisation of the square of `f₁` and `f₂`.
* `Surface.SquareChart.inner`: the open square.

## Main statements

* `Surface.SquareChart.continuous_chart`, `Surface.SquareChart.isClosedMap_chart`,
  `Surface.SquareChart.finite_preimage_chart`: the parametrisation is a continuous closed map
  with finite fibres.
* `Surface.SquareChart.chart_injOn_inner`, `Surface.SquareChart.preimage_image_chart_inner`,
  `Surface.SquareChart.isOpen_image_inner`: it embeds the open square as an open subset.
* `Surface.SquareChart.edgeSet_eq_image`: the common edge is the image of the diagonal;
  `Surface.SquareChart.disjoint_image_inner_edgeSet`,
  `Surface.SquareChart.exists_mem_edgeSet_of_notMem_inner`: the other edges meet the square
  along its boundary only.
* `Surface.SquareChart.dense_inner`, `Surface.SquareChart.exists_isPreconnected_inter_inner`,
  `Surface.SquareChart.exists_isPreconnected_diff_corners`: the local connectedness of the plane
  square along its boundary and at its corners.
-/

open Topology Metric

namespace Surface

namespace SquareChart

open DiagonalExchange IdealTriangulation

/-! ### The plane square without its corners -/

/-- The closed plane square `[-1, 1] × [-1, 1]`: the closed unit ball of `ℝ × ℝ`. -/
abbrev Square : Type := closedBall (0 : ℝ × ℝ) 1

/-- The four corners of the plane square. -/
def corners : Set Square := {z | |(z : ℝ × ℝ).1| = 1 ∧ |(z : ℝ × ℝ).2| = 1}

/-- The plane square without its four corners. -/
abbrev Punctured : Type := ↥(cornersᶜ : Set Square)

/-- The first coordinate of a point of the square. -/
def px (z : Punctured) : ℝ := ((z : Square) : ℝ × ℝ).1

/-- The second coordinate of a point of the square. -/
def py (z : Punctured) : ℝ := ((z : Square) : ℝ × ℝ).2

/-- The coordinates of a point of the closed square are at most `1` in absolute value. -/
theorem abs_le_of_mem (w : Square) : |(w : ℝ × ℝ).1| ≤ 1 ∧ |(w : ℝ × ℝ).2| ≤ 1 := by
  have h := mem_closedBall_zero_iff.1 w.2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- The first coordinate is between `-1` and `1`. -/
theorem px_mem (z : Punctured) : -1 ≤ px z ∧ px z ≤ 1 :=
  abs_le.1 (abs_le_of_mem z.1).1

/-- The second coordinate is between `-1` and `1`. -/
theorem py_mem (z : Punctured) : -1 ≤ py z ∧ py z ≤ 1 :=
  abs_le.1 (abs_le_of_mem z.1).2

/-- A point of the square without corners is not a corner. -/
theorem not_corner (z : Punctured) : ¬(|px z| = 1 ∧ |py z| = 1) :=
  z.2

/-- The point of the square without corners with given coordinates. -/
def mk (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hc : ¬(|x| = 1 ∧ |y| = 1)) : Punctured :=
  ⟨⟨(x, y), by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hx hy⟩, hc⟩

/-- Two points of the square with the same coordinates are equal. -/
theorem ext {z z' : Punctured} (hx : px z = px z') (hy : py z = py z') : z = z' :=
  Subtype.ext (Subtype.ext (Prod.ext hx hy))

/-- The first coordinate is continuous. -/
theorem continuous_px : Continuous px :=
  (continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val

/-- The second coordinate is continuous. -/
theorem continuous_py : Continuous py :=
  (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val

/-- A point of the square depends continuously on its coordinates. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hx : ∀ t, |a t| ≤ 1) (hy : ∀ t, |b t| ≤ 1)
    (hc : ∀ t, ¬(|a t| = 1 ∧ |b t| = 1)) :
    Continuous fun t => mk (a t) (b t) (hx t) (hy t) (hc t) :=
  Continuous.subtype_mk (Continuous.subtype_mk (ha.prodMk hb) _) _

/-- The open square: the points with both coordinates less than `1` in absolute value. -/
def inner : Set Punctured := {z | |px z| < 1 ∧ |py z| < 1}

/-- The open square is open. -/
theorem isOpen_inner : IsOpen inner :=
  (isOpen_lt (continuous_abs.comp continuous_px) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_py) continuous_const)

/-- A point of the plane of norm less than `1`, as a point of the open square. -/
theorem exists_mem_inner_of_norm_lt {p : ℝ × ℝ} (hp : ‖p‖ < 1) :
    ∃ z : Punctured, z ∈ inner ∧ ((z : Square) : ℝ × ℝ) = p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hp
  exact ⟨mk p.1 p.2 hp.1.le hp.2.le fun h => hp.1.ne h.1, hp, rfl⟩

/-- The points of the open square are the points of norm less than `1`. -/
theorem mem_inner_iff_norm_lt {z : Punctured} : z ∈ inner ↔ ‖((z : Square) : ℝ × ℝ)‖ < 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
  rfl

/-- Every point of the square without corners has arbitrarily small neighbourhoods whose trace
on the open square is preconnected. -/
theorem exists_isPreconnected_inter_inner (z : Punctured) {V : Set Punctured} (hV : V ∈ 𝓝 z) :
    ∃ U ∈ 𝓝 z, U ⊆ V ∧ IsPreconnected (U ∩ inner) := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ball z ε, ball_mem_nhds z hε, hεV, ?_⟩
  have hind : IsInducing (fun w : Punctured => ((w : Square) : ℝ × ℝ)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  rw [← hind.isPreconnected_image]
  have h : (fun w : Punctured => ((w : Square) : ℝ × ℝ)) '' (ball z ε ∩ inner) =
      ball ((z : Square) : ℝ × ℝ) ε ∩ ball 0 1 := by
    ext p
    constructor
    · rintro ⟨w, ⟨hw, hwi⟩, rfl⟩
      exact ⟨hw, mem_ball_zero_iff.2 (mem_inner_iff_norm_lt.1 hwi)⟩
    · rintro ⟨hp, hp1⟩
      obtain ⟨w, hw, rfl⟩ := exists_mem_inner_of_norm_lt (mem_ball_zero_iff.1 hp1)
      exact ⟨w, ⟨hp, hw⟩, rfl⟩
  rw [h]
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

/-- Shrinking a point of the closed square towards the centre moves it by less than the
shrinking defect. -/
theorem dist_smul_lt (w : Square) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ dist (w : ℝ × ℝ) (r • (w : ℝ × ℝ)) < ε := by
  have hw : ‖(w : ℝ × ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  refine ⟨1 - min (ε / 2) (1 / 2), ?_, ?_, ?_⟩
  · have := min_le_right (ε / 2) (1 / 2)
    linarith
  · have : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    linarith
  · have h0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have h1 : (w : ℝ × ℝ) - (1 - min (ε / 2) (1 / 2)) • (w : ℝ × ℝ) =
        min (ε / 2) (1 / 2) • (w : ℝ × ℝ) := by
      rw [sub_smul, one_smul, sub_sub_cancel]
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg h0.le]
    calc min (ε / 2) (1 / 2) * ‖(w : ℝ × ℝ)‖ ≤ min (ε / 2) (1 / 2) * 1 :=
          mul_le_mul_of_nonneg_left hw h0.le
      _ ≤ ε / 2 := by rw [mul_one]; exact min_le_left _ _
      _ < ε := by linarith

/-- The open square is dense in the square without corners. -/
theorem dense_inner : Dense inner := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr0, hr1, hr⟩ := dist_smul_lt (z : Square) hε
  have hw : ‖((z : Square) : ℝ × ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (z : Square).2
  have hn : ‖r • ((z : Square) : ℝ × ℝ)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    calc r * ‖((z : Square) : ℝ × ℝ)‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hw hr0.le
      _ < 1 := by linarith
  obtain ⟨w, hw, hwz⟩ := exists_mem_inner_of_norm_lt hn
  refine ⟨w, hw, ?_⟩
  show dist ((z : Square) : ℝ × ℝ) ((w : Square) : ℝ × ℝ) < ε
  rw [hwz]
  exact hr

/-- The square has finitely many corners. -/
theorem finite_corners : corners.Finite := by
  have h : corners ⊆ (Subtype.val : Square → ℝ × ℝ) ⁻¹'
      {((1 : ℝ), (1 : ℝ)), (1, -1), (-1, 1), (-1, -1)} := by
    rintro ⟨⟨a, b⟩, hw⟩ ⟨h1, h2⟩
    rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h1 | h1 <;>
      rcases (abs_eq (zero_le_one' ℝ)).1 h2 with h2 | h2 <;>
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] <;>
      simp_all
  exact (Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _)).subset h

/-- The complement of the corners is dense in the closed square. -/
theorem dense_compl_corners : Dense (cornersᶜ : Set Square) := by
  intro w
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr0, hr1, hr⟩ := dist_smul_lt w hε
  have hw : ‖(w : ℝ × ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have hn : ‖r • (w : ℝ × ℝ)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    calc r * ‖(w : ℝ × ℝ)‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hw hr0.le
      _ < 1 := by linarith
  obtain ⟨z, -, hz⟩ := exists_mem_inner_of_norm_lt hn
  refine ⟨(z : Square), z.2, ?_⟩
  show dist (w : ℝ × ℝ) ((z : Square) : ℝ × ℝ) < ε
  rw [hz]
  exact hr

/-- Every corner of the closed square has arbitrarily small neighbourhoods which stay
preconnected when the corners are removed. -/
theorem exists_isPreconnected_diff_corners {b : Square} (hb : b ∈ corners) {V : Set Square}
    (hV : V ∈ 𝓝 b) : ∃ U ∈ 𝓝 b, U ⊆ V ∧ IsPreconnected (U \ corners) := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨ball b (min ε 1), ball_mem_nhds b hε',
    (ball_subset_ball (min_le_left _ _)).trans hεV, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have h : (Subtype.val : Square → ℝ × ℝ) '' (ball b (min ε 1) \ corners) =
      ball (b : ℝ × ℝ) (min ε 1) ∩ closedBall 0 1 ∩
        {p : ℝ × ℝ | (b : ℝ × ℝ).1 * p.1 + (b : ℝ × ℝ).2 * p.2 < 2} := by
    obtain ⟨hb1, hb2⟩ := hb
    ext p
    constructor
    · rintro ⟨w, ⟨hw, hwc⟩, rfl⟩
      refine ⟨⟨hw, w.2⟩, ?_⟩
      obtain ⟨h1, h2⟩ := abs_le_of_mem w
      have e1 : (b : ℝ × ℝ).1 * (w : ℝ × ℝ).1 ≤ 1 := by
        calc (b : ℝ × ℝ).1 * (w : ℝ × ℝ).1 ≤ |(b : ℝ × ℝ).1 * (w : ℝ × ℝ).1| := le_abs_self _
          _ = |(w : ℝ × ℝ).1| := by rw [abs_mul, hb1, one_mul]
          _ ≤ 1 := h1
      have e2 : (b : ℝ × ℝ).2 * (w : ℝ × ℝ).2 ≤ 1 := by
        calc (b : ℝ × ℝ).2 * (w : ℝ × ℝ).2 ≤ |(b : ℝ × ℝ).2 * (w : ℝ × ℝ).2| := le_abs_self _
          _ = |(w : ℝ × ℝ).2| := by rw [abs_mul, hb2, one_mul]
          _ ≤ 1 := h2
      by_contra hlt
      have hlt' : 2 ≤ (b : ℝ × ℝ).1 * (w : ℝ × ℝ).1 + (b : ℝ × ℝ).2 * (w : ℝ × ℝ).2 :=
        not_lt.1 hlt
      have e3 : (b : ℝ × ℝ).1 * (w : ℝ × ℝ).1 = 1 := by linarith
      have e4 : (b : ℝ × ℝ).2 * (w : ℝ × ℝ).2 = 1 := by linarith
      refine hwc ⟨?_, ?_⟩
      · have := congrArg abs e3
        rwa [abs_mul, hb1, one_mul, abs_one] at this
      · have := congrArg abs e4
        rwa [abs_mul, hb2, one_mul, abs_one] at this
    · rintro ⟨⟨hp, hp1⟩, hp2⟩
      refine ⟨⟨p, hp1⟩, ⟨hp, ?_⟩, rfl⟩
      rintro ⟨c1, c2⟩
      have hd : dist p (b : ℝ × ℝ) < 1 := lt_of_lt_of_le hp (min_le_right _ _)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hd
      have aux : ∀ β₁ β₂ q₁ q₂ : ℝ, |β₁| = 1 → |β₂| = 1 → |q₁| = 1 → |q₂| = 1 →
          -1 < q₁ - β₁ → q₁ - β₁ < 1 → -1 < q₂ - β₂ → q₂ - β₂ < 1 →
          β₁ * q₁ + β₂ * q₂ < 2 → False := by
        intro β₁ β₂ q₁ q₂ h1 h2 h3 h4 a1 a2 a3 a4 a5
        rcases (abs_eq (zero_le_one' ℝ)).1 h1 with rfl | rfl <;>
          rcases (abs_eq (zero_le_one' ℝ)).1 h2 with rfl | rfl <;>
          rcases (abs_eq (zero_le_one' ℝ)).1 h3 with rfl | rfl <;>
          rcases (abs_eq (zero_le_one' ℝ)).1 h4 with rfl | rfl <;> linarith
      exact aux _ _ _ _ hb1 hb2 c1 c2 hd.1.1 hd.1.2 hd.2.1 hd.2.2 hp2
  rw [h]
  have hlin : IsLinearMap ℝ fun p : ℝ × ℝ => (b : ℝ × ℝ).1 * p.1 + (b : ℝ × ℝ).2 * p.2 :=
    ⟨fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  exact (((convex_ball _ _).inter (convex_closedBall _ _)).inter
    (convex_halfSpace_lt hlin 2)).isPreconnected

/-! ### The two triangles of the square -/

/-- The point of the triangle `x ≤ y` of the square with barycentric coordinates `u`: the
vertices `k, k + 1, k + 2` are the corners `(-1, -1)`, `(1, 1)`, `(-1, 1)`. -/
def upper (k : Fin 3) (u : idealTriangle) : Punctured :=
  mk (2 * (u : Fin 3 → ℝ) (k + 1) - 1) (1 - 2 * (u : Fin 3 → ℝ) k)
    (by
      have h0 := idealTriangle_nonneg u.2 (k + 1)
      have h1 := idealTriangle_lt_one u.2 (k + 1)
      rw [abs_le]; constructor <;> linarith)
    (by
      have h0 := idealTriangle_nonneg u.2 k
      have h1 := idealTriangle_lt_one u.2 k
      rw [abs_le]; constructor <;> linarith)
    (by
      rintro ⟨h1, h2⟩
      have hs := idealTriangle_sum u.2 k
      have a0 := idealTriangle_nonneg u.2 k
      have a1 := idealTriangle_lt_one u.2 k
      have b0 := idealTriangle_nonneg u.2 (k + 1)
      have b1 := idealTriangle_lt_one u.2 (k + 1)
      have c1 := idealTriangle_lt_one u.2 (k + 2)
      rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;>
        rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h' | h' <;> linarith)

/-- The point of the triangle `y ≤ x` of the square with barycentric coordinates `u`: the
vertices `l, l + 1, l + 2` are the corners `(1, 1)`, `(-1, -1)`, `(1, -1)`. -/
def lower (l : Fin 3) (u : idealTriangle) : Punctured :=
  mk (1 - 2 * (u : Fin 3 → ℝ) (l + 1)) (2 * (u : Fin 3 → ℝ) l - 1)
    (by
      have h0 := idealTriangle_nonneg u.2 (l + 1)
      have h1 := idealTriangle_lt_one u.2 (l + 1)
      rw [abs_le]; constructor <;> linarith)
    (by
      have h0 := idealTriangle_nonneg u.2 l
      have h1 := idealTriangle_lt_one u.2 l
      rw [abs_le]; constructor <;> linarith)
    (by
      rintro ⟨h1, h2⟩
      have hs := idealTriangle_sum u.2 l
      have a0 := idealTriangle_nonneg u.2 l
      have a1 := idealTriangle_lt_one u.2 l
      have b0 := idealTriangle_nonneg u.2 (l + 1)
      have b1 := idealTriangle_lt_one u.2 (l + 1)
      have c1 := idealTriangle_lt_one u.2 (l + 2)
      rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;>
        rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h' | h' <;> linarith)

@[simp]
theorem px_upper (k : Fin 3) (u : idealTriangle) :
    px (upper k u) = 2 * (u : Fin 3 → ℝ) (k + 1) - 1 :=
  rfl

@[simp]
theorem py_upper (k : Fin 3) (u : idealTriangle) : py (upper k u) = 1 - 2 * (u : Fin 3 → ℝ) k :=
  rfl

@[simp]
theorem px_lower (l : Fin 3) (u : idealTriangle) :
    px (lower l u) = 1 - 2 * (u : Fin 3 → ℝ) (l + 1) :=
  rfl

@[simp]
theorem py_lower (l : Fin 3) (u : idealTriangle) : py (lower l u) = 2 * (u : Fin 3 → ℝ) l - 1 :=
  rfl

/-- The affine parametrisation of the triangle `x ≤ y` is continuous. -/
theorem continuous_upper (k : Fin 3) : Continuous (upper k) :=
  continuous_mk ((continuous_const.mul (continuous_coord (k + 1))).sub continuous_const)
    (continuous_const.sub (continuous_const.mul (continuous_coord k))) _ _ _

/-- The affine parametrisation of the triangle `y ≤ x` is continuous. -/
theorem continuous_lower (l : Fin 3) : Continuous (lower l) :=
  continuous_mk (continuous_const.sub (continuous_const.mul (continuous_coord (l + 1))))
    ((continuous_const.mul (continuous_coord l)).sub continuous_const) _ _ _

/-- The points of the triangle `x ≤ y` satisfy `x ≤ y`. -/
theorem px_upper_le (k : Fin 3) (u : idealTriangle) : px (upper k u) ≤ py (upper k u) := by
  have hs := idealTriangle_sum u.2 k
  have c0 := idealTriangle_nonneg u.2 (k + 2)
  rw [px_upper, py_upper]
  linarith

/-- The points of the triangle `y ≤ x` satisfy `y ≤ x`. -/
theorem py_lower_le (l : Fin 3) (u : idealTriangle) : py (lower l u) ≤ px (lower l u) := by
  have hs := idealTriangle_sum u.2 l
  have c0 := idealTriangle_nonneg u.2 (l + 2)
  rw [px_lower, py_lower]
  linarith

/-- The larger coordinate of a point of the square without corners is more than `-1`. -/
theorem neg_one_lt_max (z : Punctured) : -1 < max (px z) (py z) := by
  by_contra h
  rw [not_lt] at h
  have hx : px z = -1 := le_antisymm ((le_max_left _ _).trans h) (px_mem z).1
  have hy : py z = -1 := le_antisymm ((le_max_right _ _).trans h) (py_mem z).1
  exact not_corner z ⟨by rw [hx]; norm_num, by rw [hy]; norm_num⟩

/-- The smaller coordinate of a point of the square without corners is less than `1`. -/
theorem min_lt_one (z : Punctured) : min (px z) (py z) < 1 := by
  by_contra h
  rw [not_lt] at h
  have hx : px z = 1 := le_antisymm (px_mem z).2 (h.trans (min_le_left _ _))
  have hy : py z = 1 := le_antisymm (py_mem z).2 (h.trans (min_le_right _ _))
  exact not_corner z ⟨by rw [hx]; norm_num, by rw [hy]; norm_num⟩

/-- The two coordinates of a point of the square without corners differ by less than `2`. -/
theorem max_sub_min_lt_two (z : Punctured) : max (px z) (py z) - min (px z) (py z) < 2 := by
  by_contra h
  rw [not_lt] at h
  have hx := px_mem z
  have hy := py_mem z
  rcases le_total (px z) (py z) with hxy | hxy
  · rw [max_eq_right hxy, min_eq_left hxy] at h
    have h1 : px z = -1 := by linarith
    have h2 : py z = 1 := by linarith
    exact not_corner z ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩
  · rw [max_eq_left hxy, min_eq_right hxy] at h
    have h1 : px z = 1 := by linarith
    have h2 : py z = -1 := by linarith
    exact not_corner z ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

/-- The barycentric coordinates, in the triangle `x ≤ y`, of a point of the square; a point of
the other triangle is first reflected in the diagonal. -/
noncomputable def upperCoord (k : Fin 3) (z : Punctured) : idealTriangle :=
  ⟨tri k ((1 - max (px z) (py z)) / 2) ((1 + min (px z) (py z)) / 2)
      ((max (px z) (py z) - min (px z) (py z)) / 2), by
    have hx := px_mem z
    have hy := py_mem z
    have h1 := neg_one_lt_max z
    have h2 := min_lt_one z
    have h3 := max_sub_min_lt_two z
    have h4 : max (px z) (py z) ≤ 1 := max_le hx.2 hy.2
    have h5 : -1 ≤ min (px z) (py z) := le_min hx.1 hy.1
    have h6 : min (px z) (py z) ≤ max (px z) (py z) := min_le_max
    exact tri_mem k (by linarith) (by linarith) (by linarith) (by ring) (by linarith)
      (by linarith) (by linarith)⟩

/-- The barycentric coordinates, in the triangle `y ≤ x`, of a point of the square; a point of
the other triangle is first reflected in the diagonal. -/
noncomputable def lowerCoord (l : Fin 3) (z : Punctured) : idealTriangle :=
  ⟨tri l ((1 + min (px z) (py z)) / 2) ((1 - max (px z) (py z)) / 2)
      ((max (px z) (py z) - min (px z) (py z)) / 2), by
    have hx := px_mem z
    have hy := py_mem z
    have h1 := neg_one_lt_max z
    have h2 := min_lt_one z
    have h3 := max_sub_min_lt_two z
    have h4 : max (px z) (py z) ≤ 1 := max_le hx.2 hy.2
    have h5 : -1 ≤ min (px z) (py z) := le_min hx.1 hy.1
    have h6 : min (px z) (py z) ≤ max (px z) (py z) := min_le_max
    exact tri_mem l (by linarith) (by linarith) (by linarith) (by ring) (by linarith)
      (by linarith) (by linarith)⟩

/-- The barycentric coordinates in the triangle `x ≤ y` are continuous. -/
theorem continuous_upperCoord (k : Fin 3) : Continuous (upperCoord k) :=
  Continuous.subtype_mk (continuous_tri k
    ((continuous_const.sub (continuous_px.max continuous_py)).div_const 2)
    ((continuous_const.add (continuous_px.min continuous_py)).div_const 2)
    (((continuous_px.max continuous_py).sub (continuous_px.min continuous_py)).div_const 2)) _

/-- The barycentric coordinates in the triangle `y ≤ x` are continuous. -/
theorem continuous_lowerCoord (l : Fin 3) : Continuous (lowerCoord l) :=
  Continuous.subtype_mk (continuous_tri l
    ((continuous_const.add (continuous_px.min continuous_py)).div_const 2)
    ((continuous_const.sub (continuous_px.max continuous_py)).div_const 2)
    (((continuous_px.max continuous_py).sub (continuous_px.min continuous_py)).div_const 2)) _

/-- The coordinates of the point of the triangle `x ≤ y` with barycentric coordinates `u` are
`u`. -/
theorem upperCoord_upper (k : Fin 3) (u : idealTriangle) : upperCoord k (upper k u) = u := by
  have hs := idealTriangle_sum u.2 k
  have h := px_upper_le k u
  refine ext_at k ?_ ?_ ?_
  · show tri k _ _ _ k = _
    rw [tri_self, max_eq_right h, py_upper]
    ring
  · show tri k _ _ _ (k + 1) = _
    rw [tri_add_one, min_eq_left h, px_upper]
    ring
  · show tri k _ _ _ (k + 2) = _
    rw [tri_add_two, max_eq_right h, min_eq_left h, px_upper, py_upper]
    linarith

/-- A point of the triangle `x ≤ y` is the point with its barycentric coordinates. -/
theorem upper_upperCoord (k : Fin 3) {z : Punctured} (h : px z ≤ py z) :
    upper k (upperCoord k z) = z := by
  refine ext ?_ ?_
  · rw [px_upper]
    show 2 * tri k _ _ _ (k + 1) - 1 = _
    rw [tri_add_one, min_eq_left h]
    ring
  · rw [py_upper]
    show 1 - 2 * tri k _ _ _ k = _
    rw [tri_self, max_eq_right h]
    ring

/-- The coordinates of the point of the triangle `y ≤ x` with barycentric coordinates `u` are
`u`. -/
theorem lowerCoord_lower (l : Fin 3) (u : idealTriangle) : lowerCoord l (lower l u) = u := by
  have hs := idealTriangle_sum u.2 l
  have h := py_lower_le l u
  refine ext_at l ?_ ?_ ?_
  · show tri l _ _ _ l = _
    rw [tri_self, min_eq_right h, py_lower]
    ring
  · show tri l _ _ _ (l + 1) = _
    rw [tri_add_one, max_eq_left h, px_lower]
    ring
  · show tri l _ _ _ (l + 2) = _
    rw [tri_add_two, max_eq_left h, min_eq_right h, px_lower, py_lower]
    linarith

/-- A point of the triangle `y ≤ x` is the point with its barycentric coordinates. -/
theorem lower_lowerCoord (l : Fin 3) {z : Punctured} (h : py z ≤ px z) :
    lower l (lowerCoord l z) = z := by
  refine ext ?_ ?_
  · rw [px_lower]
    show 1 - 2 * tri l _ _ _ (l + 1) = _
    rw [tri_add_one, max_eq_left h]
    ring
  · rw [py_lower]
    show 2 * tri l _ _ _ l - 1 = _
    rw [tri_self, min_eq_right h]
    ring

/-! ### The parametrisation of the square of two faces -/

section Chart

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)
  (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)

/-- The parametrisation of the square formed by the faces `f₁` and `f₂` of an ideal
triangulation, glued along the side `k₁` of `f₁` and the side `k₂` of `f₂`: the triangle `x ≤ y`
of the plane square is laid on `f₁` and the triangle `y ≤ x` on `f₂`, the diagonal `x = y` on
the common edge. -/
noncomputable def chart (z : Punctured) : S :=
  if px z ≤ py z then T.faceMap f₁ (upperCoord k₁ z) else T.faceMap f₂ (lowerCoord k₂ z)

variable {T f₁ k₁ f₂ k₂}

/-- On the diagonal the two triangles are glued. -/
theorem faceMap_upperCoord_eq (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {z : Punctured}
    (h : px z = py z) : T.faceMap f₁ (upperCoord k₁ z) = T.faceMap f₂ (lowerCoord k₂ z) := by
  refine T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k₁, k₂, ?_, hd, ?_, ?_, ?_, ?_⟩)
  · intro h'
    exact hf (Prod.ext_iff.1 h').1
  · show tri k₁ _ _ _ (k₁ + 2) = 0
    rw [tri_add_two, h, max_self, min_self]
    ring
  · show tri k₂ _ _ _ (k₂ + 2) = 0
    rw [tri_add_two, h, max_self, min_self]
    ring
  · show tri k₂ _ _ _ k₂ = tri k₁ _ _ _ (k₁ + 1)
    rw [tri_self, tri_add_one]
  · show tri k₂ _ _ _ (k₂ + 1) = tri k₁ _ _ _ k₁
    rw [tri_self, tri_add_one]

/-- The parametrisation on the triangle `x ≤ y`. -/
theorem chart_of_le {z : Punctured} (h : px z ≤ py z) :
    chart T f₁ k₁ f₂ k₂ z = T.faceMap f₁ (upperCoord k₁ z) :=
  if_pos h

/-- The parametrisation on the triangle `y ≤ x`. -/
theorem chart_of_ge (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {z : Punctured}
    (h : py z ≤ px z) : chart T f₁ k₁ f₂ k₂ z = T.faceMap f₂ (lowerCoord k₂ z) := by
  by_cases h' : px z ≤ py z
  · rw [chart_of_le h', faceMap_upperCoord_eq hf hd (le_antisymm h' h)]
  · exact if_neg h'

/-- The parametrisation restricted to the triangle `x ≤ y` is the characteristic map of the
first face. -/
theorem chart_upper (u : idealTriangle) : chart T f₁ k₁ f₂ k₂ (upper k₁ u) = T.faceMap f₁ u := by
  rw [chart_of_le (px_upper_le k₁ u), upperCoord_upper]

/-- The parametrisation restricted to the triangle `y ≤ x` is the characteristic map of the
second face. -/
theorem chart_lower (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) (u : idealTriangle) :
    chart T f₁ k₁ f₂ k₂ (lower k₂ u) = T.faceMap f₂ u := by
  rw [chart_of_ge hf hd (py_lower_le k₂ u), lowerCoord_lower]

/-- The parametrisation of the square is continuous. -/
theorem continuous_chart (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    Continuous (chart T f₁ k₁ f₂ k₂) :=
  Continuous.if_le ((T.continuous_faceMap f₁).comp (continuous_upperCoord k₁))
    ((T.continuous_faceMap f₂).comp (continuous_lowerCoord k₂)) continuous_px continuous_py
    fun _ h => faceMap_upperCoord_eq hf hd h

/-- Every point of the square lies in one of the two triangles. -/
theorem exists_eq_upper_or_lower (z : Punctured) :
    (∃ u, z = upper k₁ u) ∨ ∃ u, z = lower k₂ u := by
  rcases le_total (px z) (py z) with h | h
  · exact Or.inl ⟨_, (upper_upperCoord k₁ h).symm⟩
  · exact Or.inr ⟨_, (lower_lowerCoord k₂ h).symm⟩

/-- The image of a set under the parametrisation of the square. -/
theorem image_chart (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) (C : Set Punctured) :
    chart T f₁ k₁ f₂ k₂ '' C =
      T.faceMap f₁ '' (upper k₁ ⁻¹' C) ∪ T.faceMap f₂ '' (lower k₂ ⁻¹' C) := by
  ext s
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases exists_eq_upper_or_lower (k₁ := k₁) (k₂ := k₂) z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ⟨u, hz, (chart_upper u).symm⟩
    · exact Or.inr ⟨u, hz, (chart_lower hf hd u).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨_, hu, chart_upper u⟩
    · exact ⟨_, hu, chart_lower hf hd u⟩

/-- The parametrisation of the square is a closed map. -/
theorem isClosedMap_chart (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    IsClosedMap (chart T f₁ k₁ f₂ k₂) := by
  intro C hC
  rw [image_chart hf hd]
  exact (T.isClosedMap_faceMap f₁ _ (hC.preimage (continuous_upper k₁))).union
    (T.isClosedMap_faceMap f₂ _ (hC.preimage (continuous_lower k₂)))

/-- The image of the parametrisation is the union of the two faces. -/
theorem range_chart (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    Set.range (chart T f₁ k₁ f₂ k₂) = T.faceSet f₁ ∪ T.faceSet f₂ := by
  rw [← Set.image_univ, image_chart hf hd, Set.preimage_univ, Set.preimage_univ, Set.image_univ,
    Set.image_univ]
  rfl

/-- The parametrisation of the square has finite fibres. -/
theorem finite_preimage_chart (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) (s : S) :
    (chart T f₁ k₁ f₂ k₂ ⁻¹' {s}).Finite := by
  refine (((T.finite_preimage_faceMap f₁ s).image (upper k₁)).union
    ((T.finite_preimage_faceMap f₂ s).image (lower k₂))).subset fun z hz => ?_
  rcases exists_eq_upper_or_lower (k₁ := k₁) (k₂ := k₂) z with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact Or.inl ⟨u, (chart_upper u).symm.trans hz, rfl⟩
  · exact Or.inr ⟨u, (chart_lower hf hd u).symm.trans hz, rfl⟩

/-! ### The open square -/

/-- The points of the open square in the triangle `x ≤ y`: those with positive coordinates at
the two ends of the diagonal. -/
theorem upper_mem_inner {k : Fin 3} {u : idealTriangle} :
    upper k u ∈ inner ↔ 0 < (u : Fin 3 → ℝ) k ∧ 0 < (u : Fin 3 → ℝ) (k + 1) := by
  have a1 := idealTriangle_lt_one u.2 k
  have b1 := idealTriangle_lt_one u.2 (k + 1)
  show |px (upper k u)| < 1 ∧ |py (upper k u)| < 1 ↔ _
  rw [px_upper, py_upper, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨h1, -⟩, -, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The points of the open square in the triangle `y ≤ x`: those with positive coordinates at
the two ends of the diagonal. -/
theorem lower_mem_inner {l : Fin 3} {u : idealTriangle} :
    lower l u ∈ inner ↔ 0 < (u : Fin 3 → ℝ) l ∧ 0 < (u : Fin 3 → ℝ) (l + 1) := by
  have a1 := idealTriangle_lt_one u.2 l
  have b1 := idealTriangle_lt_one u.2 (l + 1)
  show |px (lower l u)| < 1 ∧ |py (lower l u)| < 1 ↔ _
  rw [px_lower, py_lower, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨-, h1⟩, h2, -⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A side label other than the two sides of the common edge is not the common edge. -/
theorem side_ne (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {g : F} {l : Fin 3}
    (h₁ : (g, l) ≠ (f₁, k₁)) (h₂ : (g, l) ≠ (f₂, k₂)) : T.side g l ≠ T.side f₁ k₁ := by
  intro h
  rcases T.side_le_two (g, l) (f₁, k₁) (f₂, k₂) h hd with h' | h' | h'
  · exact h₁ h'
  · exact hf (Prod.ext_iff.1 h').1
  · exact h₂ h'

/-- A point of the first of two faces glued along an edge, with positive coordinates at the two
ends of that edge, has the same image in the surface as another point of the triangles only if
both lie on the common edge and are glued there. -/
theorem eq_or_glued_of_faceMap_eq {f f' : F} {k k' : Fin 3} (hf : f ≠ f')
    (hd : T.side f k = T.side f' k') {g : F} {u u' : idealTriangle}
    (h : T.faceMap f u = T.faceMap g u') (h0 : 0 < (u : Fin 3 → ℝ) k)
    (h1 : 0 < (u : Fin 3 → ℝ) (k + 1)) :
    (g = f ∧ u' = u) ∨ (g = f' ∧ (u : Fin 3 → ℝ) (k + 2) = 0 ∧ (u' : Fin 3 → ℝ) (k' + 2) = 0 ∧
      (u' : Fin 3 → ℝ) k' = (u : Fin 3 → ℝ) (k + 1) ∧
      (u' : Fin 3 → ℝ) (k' + 1) = (u : Fin 3 → ℝ) k) := by
  rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨κ, l, hne, hs, hu, hu', e1, e2⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have key : ∀ κ k : Fin 3, κ ≠ k → κ + 2 = k ∨ κ + 2 = k + 1 := by decide
    have hκ : κ = k := by
      by_contra hκ
      rcases key κ k hκ with h' | h'
      · rw [h'] at hu
        exact h0.ne' hu
      · rw [h'] at hu
        exact h1.ne' hu
    subst hκ
    rcases T.side_le_two (f, κ) (f', k') (g, l) hd (hd.symm.trans hs) with h' | h' | h'
    · exact absurd (Prod.ext_iff.1 h').1 hf
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
      exact Or.inr ⟨rfl, hu, hu', e1, e2⟩
    · exact absurd h' hne

/-- A point of the open square has the same image as no other point of the square. -/
theorem eq_of_chart_eq (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {z z' : Punctured}
    (hz : z ∈ inner) (h : chart T f₁ k₁ f₂ k₂ z = chart T f₁ k₁ f₂ k₂ z') : z = z' := by
  rcases exists_eq_upper_or_lower (k₁ := k₁) (k₂ := k₂) z with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
    rcases exists_eq_upper_or_lower (k₁ := k₁) (k₂ := k₂) z' with ⟨u', rfl⟩ | ⟨u', rfl⟩
  · rw [chart_upper, chart_upper] at h
    obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
    rcases eq_or_glued_of_faceMap_eq hf hd h h0 h1 with ⟨-, rfl⟩ | ⟨h', -⟩
    · rfl
    · exact absurd h' hf
  · rw [chart_upper, chart_lower hf hd] at h
    obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
    rcases eq_or_glued_of_faceMap_eq hf hd h h0 h1 with ⟨h', -⟩ | ⟨-, hu, -, e1, e2⟩
    · exact absurd h'.symm hf
    · have hs := idealTriangle_sum u.2 k₁
      refine ext ?_ ?_
      · rw [px_upper, px_lower, e2]
        linarith
      · rw [py_upper, py_lower, e1]
        linarith
  · rw [chart_lower hf hd, chart_upper] at h
    obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
    rcases eq_or_glued_of_faceMap_eq hf.symm hd.symm h h0 h1 with ⟨h', -⟩ | ⟨-, hu, -, e1, e2⟩
    · exact absurd h' hf
    · have hs := idealTriangle_sum u.2 k₂
      refine ext ?_ ?_
      · rw [px_upper, px_lower, e2]
        linarith
      · rw [py_upper, py_lower, e1]
        linarith
  · rw [chart_lower hf hd, chart_lower hf hd] at h
    obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
    rcases eq_or_glued_of_faceMap_eq hf.symm hd.symm h h0 h1 with ⟨-, rfl⟩ | ⟨h', -⟩
    · rfl
    · exact absurd h'.symm hf

/-- The parametrisation of the square is injective on the open square. -/
theorem chart_injOn_inner (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    Set.InjOn (chart T f₁ k₁ f₂ k₂) inner :=
  fun _ hz _ _ h => eq_of_chart_eq hf hd hz h

/-- The open square is the full preimage of its image. -/
theorem preimage_image_chart_inner (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    chart T f₁ k₁ f₂ k₂ ⁻¹' (chart T f₁ k₁ f₂ k₂ '' inner) = inner := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro z' ⟨z, hz, h⟩
  rw [← eq_of_chart_eq hf hd hz h]
  exact hz

/-- The points of an open set at which a fixed proposition holds form an open set. -/
theorem isOpen_setOf_and {X : Type*} [TopologicalSpace X] (P : Prop) {A : Set X}
    (hA : IsOpen A) : IsOpen {y | P ∧ y ∈ A} := by
  by_cases hP : P
  · have : {y | P ∧ y ∈ A} = A := by
      ext y
      exact ⟨fun h => h.2, fun h => ⟨hP, h⟩⟩
    rw [this]
    exact hA
  · have : {y | P ∧ y ∈ A} = ∅ := by
      ext y
      exact ⟨fun h => hP h.1, fun h => h.elim⟩
    rw [this]
    exact isOpen_empty

/-- The image of the open square is open in the surface. -/
theorem isOpen_image_inner (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    IsOpen (chart T f₁ k₁ f₂ k₂ '' inner) := by
  rw [T.isOpen_iff_faceMap]
  intro g
  have h : {u : idealTriangle | T.faceMap g u ∈ chart T f₁ k₁ f₂ k₂ '' inner} =
      {u | g = f₁ ∧ u ∈ upper k₁ ⁻¹' inner} ∪ {u | g = f₂ ∧ u ∈ lower k₂ ⁻¹' inner} := by
    ext u
    constructor
    · rintro ⟨z, hz, hzu⟩
      have hg : g = f₁ ∨ g = f₂ := by
        rcases exists_eq_upper_or_lower (k₁ := k₁) (k₂ := k₂) z with ⟨u₀, rfl⟩ | ⟨u₀, rfl⟩
        · rw [chart_upper] at hzu
          obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
          rcases eq_or_glued_of_faceMap_eq hf hd hzu h0 h1 with ⟨h', -⟩ | ⟨h', -⟩
          · exact Or.inl h'
          · exact Or.inr h'
        · rw [chart_lower hf hd] at hzu
          obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
          rcases eq_or_glued_of_faceMap_eq hf.symm hd.symm hzu h0 h1 with ⟨h', -⟩ | ⟨h', -⟩
          · exact Or.inr h'
          · exact Or.inl h'
      rcases hg with rfl | rfl
      · refine Or.inl ⟨rfl, ?_⟩
        have := eq_of_chart_eq hf hd hz (hzu.trans (chart_upper (k₂ := k₂) (f₂ := f₂) u).symm)
        show upper k₁ u ∈ inner
        rw [← this]
        exact hz
      · refine Or.inr ⟨rfl, ?_⟩
        have := eq_of_chart_eq hf hd hz (hzu.trans (chart_lower hf hd u).symm)
        show lower k₂ u ∈ inner
        rw [← this]
        exact hz
    · rintro (⟨rfl, hu⟩ | ⟨rfl, hu⟩)
      · exact ⟨_, hu, chart_upper u⟩
      · exact ⟨_, hu, chart_lower hf hd u⟩
  rw [h]
  exact (isOpen_setOf_and _ (isOpen_inner.preimage (continuous_upper k₁))).union
    (isOpen_setOf_and _ (isOpen_inner.preimage (continuous_lower k₂)))

/-! ### The edges in the square -/

/-- The common edge of the two faces is the image of the diagonal of the open square. -/
theorem edgeSet_eq_image (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    T.edgeSet (T.side f₁ k₁) = chart T f₁ k₁ f₂ k₂ '' {z | z ∈ inner ∧ px z = py z} := by
  ext s
  constructor
  · rintro ⟨g, l, u, hgl, hu, rfl⟩
    obtain ⟨u0, u1⟩ := idealTriangle_pos_of_side u.2 hu
    have hs := idealTriangle_sum u.2 l
    by_cases h₁ : (g, l) = (f₁, k₁)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁
      refine ⟨upper l u, ⟨upper_mem_inner.2 ⟨u0, u1⟩, ?_⟩, chart_upper u⟩
      rw [px_upper, py_upper]
      linarith
    · by_cases h₂ : (g, l) = (f₂, k₂)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₂
        refine ⟨lower l u, ⟨lower_mem_inner.2 ⟨u0, u1⟩, ?_⟩, chart_lower hf hd u⟩
        rw [px_lower, py_lower]
        linarith
      · exact absurd hgl (side_ne hf hd h₁ h₂)
  · rintro ⟨z, ⟨-, hz⟩, rfl⟩
    rw [chart_of_le hz.le]
    refine T.faceMap_mem_edgeSet ?_
    show tri k₁ _ _ _ (k₁ + 2) = 0
    rw [tri_add_two, hz, max_self, min_self]
    ring

/-- A triple of numbers is positive if it is at `k`, `k + 1` and `k + 2`. -/
theorem pos_of_cyclic {u : Fin 3 → ℝ} (k : Fin 3) (h0 : 0 < u k) (h1 : 0 < u (k + 1))
    (h2 : 0 < u (k + 2)) (i : Fin 3) : 0 < u i := by
  have key : ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  rcases key i k with rfl | rfl | rfl <;> assumption

/-- The image of the open square meets no edge other than the common edge of the two faces. -/
theorem disjoint_image_inner_edgeSet (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {e : E}
    (he : e ≠ T.side f₁ k₁) : Disjoint (chart T f₁ k₁ f₂ k₂ '' inner) (T.edgeSet e) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hs
  have hx := abs_lt.1 hz.1
  have hy := abs_lt.1 hz.2
  rcases lt_trichotomy (px z) (py z) with h | h | h
  · rw [chart_of_le h.le] at hs
    refine T.faceMap_notMem_edgeSet_of_pos (pos_of_cyclic k₁ ?_ ?_ ?_) e hs
    · show 0 < tri k₁ _ _ _ k₁
      rw [tri_self, max_eq_right h.le]
      linarith
    · show 0 < tri k₁ _ _ _ (k₁ + 1)
      rw [tri_add_one, min_eq_left h.le]
      linarith
    · show 0 < tri k₁ _ _ _ (k₁ + 2)
      rw [tri_add_two, max_eq_right h.le, min_eq_left h.le]
      linarith
  · have h' : chart T f₁ k₁ f₂ k₂ z ∈ T.edgeSet (T.side f₁ k₁) := by
      rw [edgeSet_eq_image hf hd]
      exact ⟨z, ⟨hz, h⟩, rfl⟩
    exact Set.disjoint_left.1 (T.edgeSet_disjoint he) hs h'
  · rw [chart_of_ge hf hd h.le] at hs
    refine T.faceMap_notMem_edgeSet_of_pos (pos_of_cyclic k₂ ?_ ?_ ?_) e hs
    · show 0 < tri k₂ _ _ _ k₂
      rw [tri_self, min_eq_right h.le]
      linarith
    · show 0 < tri k₂ _ _ _ (k₂ + 1)
      rw [tri_add_one, max_eq_left h.le]
      linarith
    · show 0 < tri k₂ _ _ _ (k₂ + 2)
      rw [tri_add_two, max_eq_left h.le, min_eq_right h.le]
      linarith

/-- The image of a point of the boundary of the square lies on an edge other than the common
edge of the two faces. -/
theorem exists_mem_edgeSet_of_notMem_inner (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {z : Punctured} (hz : z ∉ inner) :
    ∃ e, e ≠ T.side f₁ k₁ ∧ chart T f₁ k₁ f₂ k₂ z ∈ T.edgeSet e := by
  have key1 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have key2 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
  have key3 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have key4 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  rcases exists_eq_upper_or_lower (k₁ := k₁) (k₂ := k₂) z with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [upper_mem_inner, not_and_or] at hz
    rw [chart_upper]
    rcases hz with h | h
    · have h0 : (u : Fin 3 → ℝ) k₁ = 0 :=
        le_antisymm (not_lt.1 h) (idealTriangle_nonneg u.2 _)
      refine ⟨T.side f₁ (k₁ + 1), side_ne hf hd ?_ ?_, T.faceMap_mem_edgeSet ?_⟩
      · exact fun h' => key3 k₁ (Prod.ext_iff.1 h').2
      · exact fun h' => hf (Prod.ext_iff.1 h').1
      · rw [key1]
        exact h0
    · have h0 : (u : Fin 3 → ℝ) (k₁ + 1) = 0 :=
        le_antisymm (not_lt.1 h) (idealTriangle_nonneg u.2 _)
      refine ⟨T.side f₁ (k₁ + 2), side_ne hf hd ?_ ?_, T.faceMap_mem_edgeSet ?_⟩
      · exact fun h' => key4 k₁ (Prod.ext_iff.1 h').2
      · exact fun h' => hf (Prod.ext_iff.1 h').1
      · rw [key2]
        exact h0
  · rw [lower_mem_inner, not_and_or] at hz
    rw [chart_lower hf hd]
    rcases hz with h | h
    · have h0 : (u : Fin 3 → ℝ) k₂ = 0 :=
        le_antisymm (not_lt.1 h) (idealTriangle_nonneg u.2 _)
      refine ⟨T.side f₂ (k₂ + 1), side_ne hf hd ?_ ?_, T.faceMap_mem_edgeSet ?_⟩
      · exact fun h' => hf (Prod.ext_iff.1 h').1.symm
      · exact fun h' => key3 k₂ (Prod.ext_iff.1 h').2
      · rw [key1]
        exact h0
    · have h0 : (u : Fin 3 → ℝ) (k₂ + 1) = 0 :=
        le_antisymm (not_lt.1 h) (idealTriangle_nonneg u.2 _)
      refine ⟨T.side f₂ (k₂ + 2), side_ne hf hd ?_ ?_, T.faceMap_mem_edgeSet ?_⟩
      · exact fun h' => hf (Prod.ext_iff.1 h').1.symm
      · exact fun h' => key4 k₂ (Prod.ext_iff.1 h').2
      · rw [key2]
        exact h0

end Chart

end SquareChart

end Surface
