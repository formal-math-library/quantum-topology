/-
Arcs on the cut standard surface: the hole circles and the sheets over vertical segments.
-/
import Canon.Lemmas.Surface.StandardCutChart
import Canon.Lemmas.Surface.ChordHomotopy
import Canon.Lemmas.Surface.ChordTransport
import Canon.Lemmas.FundamentalGroup.CircleLift
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Arcs and crossing charts on the cut standard surface

The cut standard surface of genus `g` carries, for each hole `k`, the crossing chart
`Surface.StandardCut.chart g k` around the top point of the boundary circle of the hole.  This
file adds two arcs outside the closed disc of the chart and proves that charts and arcs form
an arc system whose two loops are the expected ones
(`Surface.StandardCut.exists_isArcSystem`).

* `Surface.StandardCut.circleLift g k`: the boundary circle of the hole by the angle.
* `Surface.StandardCut.sheetLift g k s hs`: the lift to a sheet of the vertical segment from the
  top point `(c, r)` of the hole circle to the unit circle.
* `Surface.StandardCut.arcA g k`: the part of the hole circle outside the chart.
* `Surface.StandardCut.arcB g k`: the lower and then the upper lift of the part of the vertical
  segment outside the chart.
* `Surface.StandardCut.isArcSystem_chart`: charts and arcs form an arc system.
* `Surface.StandardCut.exists_representsLoop_chordLoopA`: the loop of the horizontal chord and
  of the arc `a` is the inverse of a class that represents the hole circle.
* `Surface.StandardCut.exists_homotopic_chordLoopB`: the loop of the vertical chord and of the
  arc `b` is homotopic to a conjugate of the sheet loop of the vertical segment.

The loops are compared inside the chart, where every path is homotopic to the chord between its
ends (`Surface.homotopic_chordPath_of_forall_mem_range`), and along the real line, where paths
with the same ends are homotopic: the circle and the two lifts are images of the real line.
-/

open Set Metric

noncomputable section

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- The images of two consecutive segments of the real line under a continuous map concatenate
to a path homotopic to the image of the whole segment. -/
theorem Homotopic.map_segment_trans (f : C(ℝ, X)) (a m b : ℝ) :
    (((Path.segment a m).map f.continuous).trans ((Path.segment m b).map f.continuous)).Homotopic
      ((Path.segment a b).map f.continuous) := by
  rw [← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map f

/-- A point of a segment of the real line run downwards lies between the two ends. -/
theorem segment_mem_Icc {a b : ℝ} (hab : b ≤ a) (t : unitInterval) :
    b ≤ Path.segment a b t ∧ Path.segment a b t ≤ a := by
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
  constructor <;> nlinarith

open CategoryTheory in
/-- An identity between composites in a groupoid, behind `Path.Homotopic.trans_trans_symm`. -/
theorem _root_.CategoryTheory.Groupoid.comp_inv_comp_comp_inv {C : Type*} [Groupoid C]
    {a b c d : C} (p : a ⟶ c) (f : c ⟶ d) (l : b ⟶ c) (m : c ⟶ d) :
    ((p ≫ f) ≫ Groupoid.inv (l ≫ m)) ≫ l ≫ Groupoid.inv p =
      p ≫ (f ≫ Groupoid.inv m) ≫ Groupoid.inv p := by
  simp

/-- Let `o`, `o'` be paths from `a` and from `b` to a point `c`, and `f`, `f'` two paths from
`c` to `d`.  If a path `χ` from `a` to `b` is homotopic to `o f` followed by the inverse of
`o' f'`, then `χ o' o⁻¹` is homotopic to `o (f f'⁻¹) o⁻¹`.  (Here `o f` and `o' f'` are given
as paths `i`, `i'` homotopic to these concatenations.) -/
theorem Homotopic.trans_trans_symm {a b c d : X} (χ : Path a b) (o : Path a c) (o' : Path b c)
    (f f' : Path c d) (i : Path a d) (i' : Path b d) (hχ : χ.Homotopic (i.trans i'.symm))
    (hi : (o.trans f).Homotopic i) (hi' : (o'.trans f').Homotopic i') :
    (χ.trans (o'.trans o.symm)).Homotopic (o.trans ((f.trans f'.symm).trans o.symm)) := by
  have key := CategoryTheory.Groupoid.comp_inv_comp_comp_inv (C := FundamentalGroupoid X)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) (Path.Homotopic.Quotient.mk o)
    (Path.Homotopic.Quotient.mk f) (Path.Homotopic.Quotient.mk o')
    (Path.Homotopic.Quotient.mk f')
  rw [← Path.Homotopic.Quotient.eq] at hχ hi hi' ⊢
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, hχ,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← hi, ← hi',
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
  exact key

/-- The statement of `Path.Homotopic.trans_trans_symm` for paths whose ends agree only up to
given equalities of points. -/
theorem Homotopic.trans_trans_symm_cast {a₀ b₀ a b c c' d d' : X} (χ : Path a₀ b₀) (ha : a₀ = a)
    (hb : b₀ = b) (o : Path a c) (o' : Path b c') (f : Path c d) (f' : Path c' d')
    (i : Path a d) (i' : Path b d') (hc : c' = c) (hd : d = d')
    (hχ : χ.Homotopic ((i.trans (i'.symm.cast hd rfl)).cast ha hb))
    (hi : (o.trans f).Homotopic i) (hi' : (o'.trans f').Homotopic i') :
    (χ.trans ((o'.trans (o.symm.cast hc rfl)).cast hb ha)).Homotopic
      ((o.cast ha rfl).trans ((f.trans (f'.symm.cast hd hc.symm)).trans (o.cast ha rfl).symm)) := by
  subst ha hb hc hd
  exact Homotopic.trans_trans_symm χ o o' f f' i i' hχ hi hi'

/-- Concatenation is compatible with homotopies also when the ends of the paths agree only up
to given equalities of points: if `χ` is homotopic to `i` and `i ψ` to `j`, then `χ ψ` is
homotopic to `j`. -/
theorem Homotopic.trans_cast {a₀ b₀ c₀ a b c : X} (χ : Path a₀ b₀) (ψ : Path b c) (i : Path a b)
    (j : Path a c) (ha : a₀ = a) (hb : b₀ = b) (hc : c₀ = c)
    (hχ : χ.Homotopic (i.cast ha hb)) (hij : (i.trans ψ).Homotopic j) :
    (χ.trans (ψ.cast hb hc)).Homotopic (j.cast ha hc) := by
  subst ha hb hc
  exact (hχ.hcomp (Path.Homotopic.refl ψ)).trans hij

end Path

namespace Surface.StandardCut

open StandardModel

variable {g : ℕ}

/-! ### The hole circle by the angle -/

/-- The boundary circle of the hole `k`, parametrised by the angle: `θ` goes to the point
`(c + r cos θ, r sin θ, 0)`. -/
def circleLift (g : ℕ) (k : Fin g) : C(ℝ, ↥(carrier g)) := (holeCircle g k).comp Circle.exp

/-- The abscissa of the point of the hole circle at the angle `θ`. -/
theorem circleLift_zero (k : Fin g) (θ : ℝ) :
    (circleLift g k θ : EuclideanSpace ℝ (Fin 3)) 0 =
      holeCentre g k + holeRadius g * Real.cos θ := by
  change holeCentre g k + holeRadius g * ((Circle.exp θ : Circle) : ℂ).re = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The ordinate of the point of the hole circle at the angle `θ`. -/
theorem circleLift_one (k : Fin g) (θ : ℝ) :
    (circleLift g k θ : EuclideanSpace ℝ (Fin 3)) 1 = holeRadius g * Real.sin θ := by
  change holeRadius g * ((Circle.exp θ : Circle) : ℂ).im = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The hole circle lies in the plane `z = 0`. -/
theorem circleLift_two (k : Fin g) (θ : ℝ) :
    (circleLift g k θ : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl

/-- The parametrisation of the hole circle by the angle has the period `2 π`. -/
theorem circleLift_add_two_pi (k : Fin g) (θ : ℝ) :
    circleLift g k (θ + 2 * Real.pi) = circleLift g k θ := by
  change holeCircle g k (Circle.exp (θ + 2 * Real.pi)) = holeCircle g k (Circle.exp θ)
  rw [Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The factor of the hole `k` vanishes on its boundary circle. -/
theorem hole_circleLift (k : Fin g) (θ : ℝ) :
    hole g k ((circleLift g k θ : EuclideanSpace ℝ (Fin 3)) 0)
      ((circleLift g k θ : EuclideanSpace ℝ (Fin 3)) 1) = 0 := by
  rw [hole_eq, circleLift_zero, circleLift_one]
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination holeRadius g ^ 2 * h

/-- The upper half of the hole circle lies in the set `chartDomain g k`. -/
theorem circleLift_mem_chartDomain (k : Fin g) {θ : ℝ} (h : 0 < Real.sin θ) :
    (circleLift g k θ : EuclideanSpace ℝ (Fin 3)) ∈ chartDomain g k := by
  have hr := holeRadius_pos k
  refine ⟨?_, cofactor_pos ?_⟩
  · rw [circleLift_one]
    positivity
  · rw [hole_circleLift]
    positivity

/-- The chart coordinates of the point of the hole circle at the angle `θ` are
`(4 cos θ, 0)`. -/
theorem chartInv_circleLift (k : Fin g) (θ : ℝ) :
    chartInv g k (circleLift g k θ) = planePoint (4 * Real.cos θ) 0 := by
  have hr := holeRadius_pos k
  unfold chartInv
  rw [circleLift_zero, circleLift_two, zero_div, zero_div, add_sub_cancel_left]
  congr 1
  unfold chartScale
  field_simp

/-- The angle `arccos (1 / 4)` at which the hole circle leaves the closed disc of the crossing
chart. -/
def chartAngle : ℝ := Real.arccos (1 / 4)

/-- The cosine of the angle `chartAngle`. -/
theorem cos_chartAngle : Real.cos chartAngle = 1 / 4 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- The angle `chartAngle` is positive. -/
theorem chartAngle_pos : 0 < chartAngle := Real.arccos_pos.2 (by norm_num)

/-- The angle `chartAngle` is less than a right angle. -/
theorem chartAngle_lt : chartAngle < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)

/-- The point `(1, 0)` of the plane is the axis point of index `2`. -/
theorem planePoint_one_zero : planePoint 1 0 = axisPoints 2 := by
  ext i
  fin_cases i <;> simp [planePoint, axisPoints]

/-- The point `(-1, 0)` of the plane is the axis point of index `0`. -/
theorem planePoint_neg_one_zero : planePoint (-1) 0 = axisPoints 0 := by
  ext i
  fin_cases i <;> simp [planePoint, axisPoints]

/-- The point `(0, 1)` of the plane is the axis point of index `1`. -/
theorem planePoint_zero_one : planePoint 0 1 = axisPoints 1 := by
  ext i
  fin_cases i <;> simp [planePoint, axisPoints]

/-- The point `(0, -1)` of the plane is the axis point of index `3`. -/
theorem planePoint_zero_neg_one : planePoint 0 (-1) = axisPoints 3 := by
  ext i
  fin_cases i <;> simp [planePoint, axisPoints]

/-- The norm of an axis point is `1`. -/
theorem norm_axisPoints (i : Fin 4) : ‖axisPoints i‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (axisPoints_mem_sphere i)

/-- The crossing chart sends the axis point `(1, 0)` to the point of the hole circle at the
angle `chartAngle`. -/
theorem chart_axisPoints_two (k : Fin g) :
    chart g k (axisPoints 2) = circleLift g k chartAngle := by
  refine chart_eq_of_chartInv_eq k (norm_axisPoints 2) (circleLift_mem_chartDomain k ?_) ?_
  · exact Real.sin_pos_of_pos_of_lt_pi chartAngle_pos
      (chartAngle_lt.trans (by linarith [Real.pi_pos]))
  · rw [chartInv_circleLift, cos_chartAngle, ← planePoint_one_zero]
    norm_num

/-- The crossing chart sends the axis point `(-1, 0)` to the point of the hole circle at the
angle `π - chartAngle`. -/
theorem chart_axisPoints_zero (k : Fin g) :
    chart g k (axisPoints 0) = circleLift g k (Real.pi - chartAngle) := by
  refine chart_eq_of_chartInv_eq k (norm_axisPoints 0) (circleLift_mem_chartDomain k ?_) ?_
  · rw [Real.sin_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi chartAngle_pos
      (chartAngle_lt.trans (by linarith [Real.pi_pos]))
  · rw [chartInv_circleLift, Real.cos_pi_sub, cos_chartAngle, ← planePoint_neg_one_zero]
    norm_num

/-! ### The sheets over the vertical segment above the hole -/

/-- The height `√(1 - c²)` at which the vertical line through the centre `(c, 0)` of the hole
`k` meets the unit circle. -/
def topHeight (g : ℕ) (k : Fin g) : ℝ := √(1 - holeCentre g k ^ 2)

/-- The height `√(r² + (r / 4)²)` at which the section of the surface by the plane `x = c`
leaves the closed disc of the crossing chart. -/
def edgeHeight (g : ℕ) : ℝ := √(holeRadius g ^ 2 + chartScale g ^ 2)

/-- The square of the height `edgeHeight g`. -/
theorem edgeHeight_sq (g : ℕ) : edgeHeight g ^ 2 = holeRadius g ^ 2 + chartScale g ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The square of the centre of a hole is less than `(1 - 2 r)²`. -/
theorem holeCentre_sq_lt (k : Fin g) : holeCentre g k ^ 2 < (1 - 2 * holeRadius g) ^ 2 := by
  have h1 := neg_one_lt_centre_sub_two_radius k
  have h2 := centre_add_two_radius_lt_one k
  exact sq_lt_sq' (by linarith) (by linarith)

/-- The radius of the holes is less than `1 / 2`. -/
theorem holeRadius_lt_half (k : Fin g) : holeRadius g < 1 / 2 := by
  have h1 := neg_one_lt_centre_sub_two_radius k
  have h2 := centre_add_two_radius_lt_one k
  linarith

/-- The square of the height `topHeight g k`. -/
theorem topHeight_sq (k : Fin g) : topHeight g k ^ 2 = 1 - holeCentre g k ^ 2 := by
  have h := holeCentre_sq_lt k
  have hr := holeRadius_pos k
  have hr2 := holeRadius_lt_half k
  exact Real.sq_sqrt (by nlinarith)

/-- The radius of the holes is less than the height `edgeHeight g`. -/
theorem holeRadius_lt_edgeHeight (k : Fin g) : holeRadius g < edgeHeight g := by
  have hr := holeRadius_pos k
  have he := chartScale_pos k
  refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
  rw [edgeHeight_sq]
  nlinarith

/-- The height `edgeHeight g` is less than the height `topHeight g k`. -/
theorem edgeHeight_lt_topHeight (k : Fin g) : edgeHeight g < topHeight g k := by
  have h := holeCentre_sq_lt k
  have hr := holeRadius_pos k
  have hr2 := holeRadius_lt_half k
  refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
  rw [edgeHeight_sq, topHeight_sq]
  unfold chartScale
  nlinarith

/-- A height `y` clamped to the interval from the radius of the holes to `topHeight g k`. -/
def clampHeight (g : ℕ) (k : Fin g) (y : ℝ) : ℝ := max (holeRadius g) (min y (topHeight g k))

/-- Clamping does not change the heights between the radius and `topHeight g k`. -/
theorem clampHeight_of_mem (k : Fin g) {y : ℝ} (h1 : holeRadius g ≤ y) (h2 : y ≤ topHeight g k) :
    clampHeight g k y = y := by
  rw [clampHeight, min_eq_left h2, max_eq_right h1]

/-- A clamped height is at least the radius of the holes. -/
theorem le_clampHeight (k : Fin g) (y : ℝ) : holeRadius g ≤ clampHeight g k y :=
  le_max_left _ _

/-- A clamped height is at most `topHeight g k`. -/
theorem clampHeight_le (k : Fin g) (y : ℝ) : clampHeight g k y ≤ topHeight g k :=
  max_le ((holeRadius_lt_edgeHeight k).trans (edgeHeight_lt_topHeight k)).le (min_le_right _ _)

/-- Clamping is continuous. -/
theorem continuous_clampHeight (g : ℕ) (k : Fin g) : Continuous (clampHeight g k) := by
  unfold clampHeight
  fun_prop

/-- The factor of the hole `l` on the vertical line through the centre of the hole `k`, at a
height at least the radius, is non-negative. -/
theorem hole_holeCentre_nonneg (k l : Fin g) {y : ℝ} (h1 : holeRadius g ≤ y) :
    0 ≤ hole g l (holeCentre g k) y := by
  have hr := holeRadius_pos k
  rw [hole_eq]
  nlinarith [sq_nonneg (holeCentre g k - holeCentre g l)]

/-- The vertical segment from `(c, r)` to the unit circle lies in the holed disc. -/
theorem profile_holeCentre_nonneg (k : Fin g) {y : ℝ} (h1 : holeRadius g ≤ y)
    (h2 : y ≤ topHeight g k) : 0 ≤ profile g (holeCentre g k) y := by
  have hr := holeRadius_pos k
  refine profile_nonneg_iff.2 ⟨?_, fun l => hole_holeCentre_nonneg k l h1⟩
  have h3 := topHeight_sq k
  nlinarith

/-- The point `(c, y)` of the cut holed disc on the vertical line through the centre `(c, 0)`
of the hole `k`, for a height `y` from the radius of the hole to the unit circle; other heights
are clamped to this interval. -/
def vert (g : ℕ) (k : Fin g) : C(ℝ, ↥(disc g)) :=
  ⟨fun y => ⟨⟨holeCentre g k, clampHeight g k y⟩,
      profile_holeCentre_nonneg k (le_clampHeight k y) (clampHeight_le k y), by
        have h := holeCentre_add_holeRadius_lt_level k
        have hr := holeRadius_pos k
        change holeCentre g k ≤ level g
        linarith⟩,
    Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk (continuous_clampHeight g k))) _⟩

/-- The real part of the point `vert g k y`. -/
theorem vert_re (k : Fin g) (y : ℝ) : (vert g k y : ℂ).re = holeCentre g k := rfl

/-- The imaginary part of the point `vert g k y`. -/
theorem vert_im (k : Fin g) (y : ℝ) : (vert g k y : ℂ).im = clampHeight g k y := rfl

/-- The lift of the vertical segment above the hole `k` to a sheet of the cut surface: the
upper sheet for `s = 1` and the lower sheet for `s = -1`. -/
def sheetLift (g : ℕ) (k : Fin g) (s : ℝ) (hs : s ^ 2 = 1) : C(ℝ, ↥(carrier g)) :=
  (sheetMap g s hs).comp (vert g k)

/-- The abscissa of a point of the lifted vertical segment. -/
theorem sheetLift_zero (k : Fin g) (s : ℝ) (hs : s ^ 2 = 1) (y : ℝ) :
    (sheetLift g k s hs y : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g k := rfl

/-- The ordinate of a point of the lifted vertical segment. -/
theorem sheetLift_one (k : Fin g) (s : ℝ) (hs : s ^ 2 = 1) (y : ℝ) :
    (sheetLift g k s hs y : EuclideanSpace ℝ (Fin 3)) 1 = clampHeight g k y := rfl

/-- The height of a point of the lifted vertical segment. -/
theorem sheetLift_two (k : Fin g) (s : ℝ) (hs : s ^ 2 = 1) (y : ℝ) :
    (sheetLift g k s hs y : EuclideanSpace ℝ (Fin 3)) 2 =
      s * √(profile g (holeCentre g k) (clampHeight g k y)) := rfl

/-- The two lifts agree at the height `topHeight g k`, over the unit circle. -/
theorem sheetLift_topHeight (k : Fin g) :
    sheetLift g k (-1) (by norm_num) (topHeight g k) =
      sheetLift g k 1 (by norm_num) (topHeight g k) := by
  refine (sheetMap_eq_of_profile_eq_zero ?_).symm
  rw [vert_re, vert_im, clampHeight_of_mem k
    ((holeRadius_lt_edgeHeight k).trans (edgeHeight_lt_topHeight k)).le le_rfl]
  refine profile_eq_zero_iff.2 (Or.inl ?_)
  rw [topHeight_sq]
  ring

/-- The two lifts agree at the height `r`, over the boundary circle of the hole. -/
theorem sheetLift_holeRadius (k : Fin g) :
    sheetLift g k (-1) (by norm_num) (holeRadius g) =
      sheetLift g k 1 (by norm_num) (holeRadius g) := by
  refine (sheetMap_eq_of_profile_eq_zero ?_).symm
  rw [vert_re, vert_im, clampHeight_of_mem k le_rfl
    ((holeRadius_lt_edgeHeight k).trans (edgeHeight_lt_topHeight k)).le]
  refine profile_eq_zero_iff.2 (Or.inr ⟨k, ?_⟩)
  rw [hole_eq]
  ring

/-- The crossing chart sends the axis points `(0, 1)` and `(0, -1)` to the points of the upper
and of the lower sheet at the height `edgeHeight g` on the vertical line. -/
theorem chart_eq_sheetLift (k : Fin g) (s : ℝ) (hs : s ^ 2 = 1) :
    chart g k (planePoint 0 s) = sheetLift g k s hs (edgeHeight g) := by
  have hr := holeRadius_pos k
  have he := chartScale_pos k
  have hy := holeRadius_lt_edgeHeight k
  have hc : clampHeight g k (edgeHeight g) = edgeHeight g :=
    clampHeight_of_mem k hy.le (edgeHeight_lt_topHeight k).le
  have hh : hole g k (holeCentre g k) (edgeHeight g) = chartScale g ^ 2 := by
    rw [hole_eq, edgeHeight_sq]
    ring
  have hcof : 0 < cofactor g k (holeCentre g k) (edgeHeight g) := by
    refine cofactor_pos ?_
    rw [hh]
    unfold chartScale
    nlinarith
  have hn : ‖planePoint 0 s‖ = 1 := by
    have h := norm_sq_fin_two (planePoint 0 s)
    rw [planePoint_zero, planePoint_one, hs] at h
    have h0 := norm_nonneg (planePoint 0 s)
    nlinarith
  refine chart_eq_of_chartInv_eq k hn ⟨?_, ?_⟩ ?_
  · rw [sheetLift_one, hc]
    linarith
  · rw [sheetLift_zero, sheetLift_one, hc]
    exact hcof
  · unfold chartInv
    rw [sheetLift_zero, sheetLift_one, sheetLift_two, hc, profile_eq_hole_mul_cofactor k, hh,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he.le, sub_self, zero_div]
    congr 1
    have hs' := Real.sqrt_pos.2 hcof
    field_simp

/-- The crossing chart sends the axis point `(0, 1)` to the point of the upper sheet at the
height `edgeHeight g` on the vertical line. -/
theorem chart_axisPoints_one (k : Fin g) :
    chart g k (axisPoints 1) = sheetLift g k 1 (by norm_num) (edgeHeight g) := by
  rw [← planePoint_zero_one]
  exact chart_eq_sheetLift k 1 (by norm_num)

/-- The crossing chart sends the axis point `(0, -1)` to the point of the lower sheet at the
height `edgeHeight g` on the vertical line. -/
theorem chart_axisPoints_three (k : Fin g) :
    chart g k (axisPoints 3) = sheetLift g k (-1) (by norm_num) (edgeHeight g) := by
  rw [← planePoint_zero_neg_one]
  exact chart_eq_sheetLift k (-1) (by norm_num)

/-! ### The arcs -/

/-- The crossing chart sends the axis point `(-1, 0)` to the point of the hole circle at the
angle `-π - chartAngle`. -/
theorem chart_axisPoints_zero' (k : Fin g) :
    chart g k (axisPoints 0) = circleLift g k (-Real.pi - chartAngle) := by
  rw [chart_axisPoints_zero, ← circleLift_add_two_pi k (-Real.pi - chartAngle)]
  congr 1
  ring

/-- **The arc `a` of the hole `k`**: the part of the boundary circle of the hole outside the
crossing chart, from the image of `(1, 0)` through the bottom point of the circle to the image
of `(-1, 0)`. -/
def arcA (g : ℕ) (k : Fin g) : Path (chart g k (axisPoints 2)) (chart g k (axisPoints 0)) :=
  ((Path.segment chartAngle (-Real.pi - chartAngle)).map (circleLift g k).continuous).cast
    (chart_axisPoints_two k) (chart_axisPoints_zero' k)

/-- The arc `a` by the angle. -/
theorem arcA_apply (k : Fin g) (t : unitInterval) :
    arcA g k t = circleLift g k (chartAngle - t * (Real.pi + 2 * chartAngle)) := by
  change circleLift g k (Path.segment chartAngle (-Real.pi - chartAngle) t) = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
  congr 1
  ring

/-- **The arc `b` of the hole `k`**: from the image of `(0, -1)` under the crossing chart along
the lower sheet over the vertical segment up to the unit circle, and back along the upper sheet
to the image of `(0, 1)`. -/
def arcB (g : ℕ) (k : Fin g) : Path (chart g k (axisPoints 3)) (chart g k (axisPoints 1)) :=
  (((Path.segment (edgeHeight g) (topHeight g k)).map
      (sheetLift g k (-1) (by norm_num)).continuous).trans
    (((Path.segment (edgeHeight g) (topHeight g k)).map
      (sheetLift g k 1 (by norm_num)).continuous).symm.cast (sheetLift_topHeight k) rfl)).cast
    (chart_axisPoints_three k) (chart_axisPoints_one k)

/-- The points of the arc `b` lie over the vertical line through the centre of the hole, at
heights between `edgeHeight g` and `topHeight g k`, and the height `edgeHeight g` is taken only
at the two ends. -/
theorem exists_arcB_eq (k : Fin g) (t : unitInterval) :
    ∃ y, edgeHeight g ≤ y ∧ y ≤ topHeight g k ∧
      (arcB g k t : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g k ∧
      (arcB g k t : EuclideanSpace ℝ (Fin 3)) 1 = y ∧ (y = edgeHeight g → t = 0 ∨ t = 1) := by
  have h1 := edgeHeight_lt_topHeight k
  have h0 := holeRadius_lt_edgeHeight k
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  by_cases h : (t : ℝ) ≤ 1 / 2
  · have hv : arcB g k t = sheetLift g k (-1) (by norm_num)
        (edgeHeight g + 2 * t * (topHeight g k - edgeHeight g)) := by
      change ((Path.segment (edgeHeight g) (topHeight g k)).map _).trans _ t = _
      rw [Path.trans_apply, dif_pos h]
      change sheetLift g k (-1) (by norm_num) (Path.segment (edgeHeight g) (topHeight g k) _) = _
      rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
      congr 1
      ring
    have hy1 : edgeHeight g ≤ edgeHeight g + 2 * t * (topHeight g k - edgeHeight g) := by
      nlinarith
    have hy2 : edgeHeight g + 2 * t * (topHeight g k - edgeHeight g) ≤ topHeight g k := by
      nlinarith
    refine ⟨_, hy1, hy2, ?_, ?_, fun he => Or.inl (Subtype.ext ?_)⟩
    · rw [hv, sheetLift_zero]
    · rw [hv, sheetLift_one, clampHeight_of_mem k (h0.le.trans hy1) hy2]
    · have h2 : 2 * (t : ℝ) * (topHeight g k - edgeHeight g) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · change (t : ℝ) = 0
        linarith
      · linarith
  · rw [not_le] at h
    have hv : arcB g k t = sheetLift g k 1 (by norm_num)
        (topHeight g k + (2 * t - 1) * (edgeHeight g - topHeight g k)) := by
      change ((Path.segment (edgeHeight g) (topHeight g k)).map _).trans _ t = _
      rw [Path.trans_apply, dif_neg (not_le.2 h)]
      change sheetLift g k 1 (by norm_num)
        (Path.segment (edgeHeight g) (topHeight g k) (unitInterval.symm _)) = _
      rw [Path.segment_apply, AffineMap.lineMap_apply_ring', unitInterval.coe_symm_eq]
      congr 1
      ring
    have hy1 : edgeHeight g ≤ topHeight g k + (2 * t - 1) * (edgeHeight g - topHeight g k) := by
      nlinarith
    have hy2 : topHeight g k + (2 * t - 1) * (edgeHeight g - topHeight g k) ≤ topHeight g k := by
      nlinarith
    refine ⟨_, hy1, hy2, ?_, ?_, fun he => Or.inr (Subtype.ext ?_)⟩
    · rw [hv, sheetLift_zero]
    · rw [hv, sheetLift_one, clampHeight_of_mem k (h0.le.trans hy1) hy2]
    · have h2 : (2 * (t : ℝ) - 2) * (edgeHeight g - topHeight g k) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · change (t : ℝ) = 1
        linarith
      · linarith

/-- A point of the cut surface to the left of the level of the cut has a neighbourhood
homeomorphic to an open subset of the plane. -/
theorem isPlanarAt_of_lt_level {q : ↥(carrier g)}
    (h : (q : EuclideanSpace ℝ (Fin 3)) 0 < level g) : IsPlanarAt q := by
  by_contra hq
  exact h.ne ((not_isPlanarAt_carrier_iff q).1 hq)

/-- On the arc `a`, outside its two ends, the point of the hole circle does not lie in the upper
part `|cos θ| ≤ 1 / 4`, `sin θ > 0` of the circle. -/
theorem eq_zero_or_eq_one_of_cos_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : 0 < Real.sin (chartAngle - t * (Real.pi + 2 * chartAngle)))
    (hc : Real.cos (chartAngle - t * (Real.pi + 2 * chartAngle)) ^ 2 ≤ 1 / 16) :
    t = 0 ∨ t = 1 := by
  have hp := Real.pi_pos
  have ha := chartAngle_pos
  have hb := chartAngle_lt
  have hcos := cos_chartAngle
  set θ := chartAngle - t * (Real.pi + 2 * chartAngle) with hθ
  have hθ1 : θ ≤ chartAngle := by nlinarith
  have hθ2 : -Real.pi - chartAngle ≤ θ := by nlinarith
  rcases le_or_gt 0 θ with h0 | h0
  · -- the angle lies between `0` and `chartAngle`
    left
    rcases eq_or_lt_of_le hθ1 with h1 | h1
    · have h2 : t * (Real.pi + 2 * chartAngle) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact h3
      · linarith
    · exfalso
      have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) h1
      rw [hcos] at h2
      nlinarith
  · rcases le_or_gt (-Real.pi) θ with h1 | h1
    · -- the angle lies in the lower half of the circle
      exfalso
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le h1) (not_le.2 hs)
    · -- the angle lies between `-π - chartAngle` and `-π`
      right
      have h2 : Real.cos θ = -Real.cos (-θ - Real.pi) := by
        rw [Real.cos_sub_pi, neg_neg, Real.cos_neg]
      rcases eq_or_lt_of_le hθ2 with h3 | h3
      · have h4 : (t - 1) * (Real.pi + 2 * chartAngle) = 0 := by linarith
        rcases mul_eq_zero.1 h4 with h5 | h5
        · linarith
        · linarith
      · exfalso
        have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := -θ - Real.pi) (y := chartAngle)
          (by linarith) (by linarith) (by linarith)
        rw [hcos] at h4
        rw [h2] at hc
        nlinarith

/-- A point at most one radius to the side of the centre of a hole is more than two radii away
from the centre of any other hole. -/
theorem four_radius_sq_lt {k l : Fin g} (hkl : k ≠ l) {a : ℝ} (h1 : -holeRadius g ≤ a)
    (h2 : a ≤ holeRadius g) :
    4 * holeRadius g ^ 2 < (holeCentre g k + a - holeCentre g l) ^ 2 := by
  have hr := holeRadius_pos k
  rcases lt_abs.1 (three_radius_lt_abs_holeCentre_sub hkl) with h | h
  · nlinarith
  · nlinarith

/-- **The arcs form an arc system.**  The arcs `a` and `b` of the holes run through planar
points of the cut standard surface, meet the closed discs of the crossing charts only at their
ends, and are pairwise disjoint. -/
theorem isArcSystem_chart (g : ℕ) :
    IsArcSystem (chart g) (fun _ => axisPoints) (arcA g) (arcB g) := by
  refine ⟨fun k t => ?_, fun k t => ?_, fun k l t ht => ?_, fun k l t ht => ?_,
    fun k l t t' h => ?_, fun k l hkl t t' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- the arc `a` lies to the left of the cut
    have hr := holeRadius_pos k
    have hl := holeCentre_add_holeRadius_lt_level k
    refine isPlanarAt_of_lt_level ?_
    rw [arcA_apply, circleLift_zero]
    nlinarith [Real.cos_le_one (chartAngle - t * (Real.pi + 2 * chartAngle))]
  · -- the arc `b` lies to the left of the cut
    have hr := holeRadius_pos k
    have hl := holeCentre_add_holeRadius_lt_level k
    obtain ⟨y, -, -, hx, -, -⟩ := exists_arcB_eq k t
    refine isPlanarAt_of_lt_level ?_
    rw [hx]
    linarith
  · -- the arc `a` meets the closed discs only at its ends
    have hr := holeRadius_pos k
    obtain ⟨hy, hle⟩ := (mem_image_chart_closedBall_iff l _).1 ht
    rw [arcA_apply, circleLift_one] at hy
    rw [arcA_apply, circleLift_zero, circleLift_one] at hle
    set θ := chartAngle - t * (Real.pi + 2 * chartAngle) with hθ
    have hlk : l = k := by
      by_contra hne
      have h4 := four_radius_sq_lt (Ne.symm hne) (a := holeRadius g * Real.cos θ)
        (by nlinarith [Real.neg_one_le_cos θ]) (by nlinarith [Real.cos_le_one θ])
      unfold chartScale at hle
      nlinarith [sq_nonneg (holeRadius g * Real.sin θ)]
    subst hlk
    refine ⟨rfl, ?_⟩
    have hs : 0 < Real.sin θ := (mul_pos_iff_of_pos_left hr).1 hy
    have hc : Real.cos θ ^ 2 ≤ 1 / 16 := by
      by_contra h7
      rw [not_le] at h7
      unfold chartScale at hle
      nlinarith [mul_pos (sq_pos_of_pos hr) (sub_pos.2 h7), Real.sin_sq_add_cos_sq θ]
    rcases eq_zero_or_eq_one_of_cos_sq_le t.2.1 t.2.2 hs hc with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · -- the arc `b` meets the closed discs only at its ends
    have hr := holeRadius_pos k
    obtain ⟨y, hy1, hy2, hx, hyy, hend⟩ := exists_arcB_eq k t
    obtain ⟨hy, hle⟩ := (mem_image_chart_closedBall_iff l _).1 ht
    rw [hx, hyy] at hle
    have hlk : l = k := by
      by_contra hne
      have h4 := four_radius_sq_lt (Ne.symm hne) (a := 0) (by linarith) (by linarith)
      rw [add_zero] at h4
      unfold chartScale at hle
      nlinarith [sq_nonneg y]
    subst hlk
    refine ⟨rfl, hend (le_antisymm ?_ hy1)⟩
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  · -- the arcs `a` and `b` are disjoint
    have hr := holeRadius_pos k
    have h1 := congrArg (fun q : ↥(carrier g) => (q : EuclideanSpace ℝ (Fin 3)) 1) h
    obtain ⟨y, hy1, -, -, hyy, -⟩ := exists_arcB_eq l t'
    have h0 := holeRadius_lt_edgeHeight k
    simp only [arcA_apply, circleLift_one, hyy] at h1
    nlinarith [Real.sin_le_one (chartAngle - t * (Real.pi + 2 * chartAngle))]
  · -- the arcs `a` of different holes are disjoint
    have hr := holeRadius_pos k
    have h1 := congrArg (fun q : ↥(carrier g) => (q : EuclideanSpace ℝ (Fin 3)) 0) h
    simp only [arcA_apply, circleLift_zero] at h1
    set θ := chartAngle - t * (Real.pi + 2 * chartAngle) with hθ
    set θ' := chartAngle - t' * (Real.pi + 2 * chartAngle) with hθ'
    have h4 := four_radius_sq_lt hkl (a := holeRadius g * Real.cos θ)
      (by nlinarith [Real.neg_one_le_cos θ]) (by nlinarith [Real.cos_le_one θ])
    have h5 : holeCentre g k + holeRadius g * Real.cos θ - holeCentre g l =
        holeRadius g * Real.cos θ' := by linarith
    rw [h5] at h4
    nlinarith [Real.cos_sq_le_one θ', sq_pos_of_pos hr]
  · -- the arcs `b` of different holes are disjoint
    have hr := holeRadius_pos k
    have h1 := congrArg (fun q : ↥(carrier g) => (q : EuclideanSpace ℝ (Fin 3)) 0) h
    obtain ⟨y, -, -, hx, -, -⟩ := exists_arcB_eq k t
    obtain ⟨y', -, -, hx', -, -⟩ := exists_arcB_eq l t'
    simp only [hx, hx'] at h1
    have h4 := four_radius_sq_lt hkl (a := 0) (by linarith) (by linarith)
    rw [add_zero, h1, sub_self] at h4
    nlinarith [sq_pos_of_pos hr]

/-! ### The loop of the arc `b` -/

/-- The points of the two sheets over the vertical line at the heights from the radius of the
hole to `edgeHeight g` lie in the image of the crossing chart. -/
theorem sheetLift_mem_range_chart (k : Fin g) (s : ℝ) (hs : s ^ 2 = 1) {y : ℝ}
    (h1 : holeRadius g ≤ y) (h2 : y ≤ edgeHeight g) :
    sheetLift g k s hs y ∈ range (chart g k) := by
  have hr := holeRadius_pos k
  have he := chartScale_pos k
  have h3 := edgeHeight_sq g
  have h4 := edgeHeight_lt_topHeight k
  rw [mem_range_chart_iff, sheetLift_zero, sheetLift_one,
    clampHeight_of_mem k h1 (h2.trans h4.le)]
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- **The loop of the arc `b`.**  The loop made of the chord of the crossing chart of the hole
`k` from `(0, 1)` to `(0, -1)` and of the arc `b` is homotopic to a conjugate of the sheet loop
of the vertical segment from the unit circle down to the boundary circle of the hole. -/
theorem exists_homotopic_chordLoopB (k : Fin g) :
    ∃ (u v : ↥(disc g)) (hu : 1 - (u : ℂ).re ^ 2 - (u : ℂ).im ^ 2 = 0)
      (hv : hole g k (v : ℂ).re (v : ℂ).im = 0) (δ : Path u v)
      (e : Path (chart g k (axisPoints 1)) (sheetMap g 1 (by norm_num) u)),
      (chordLoopB (chart g) (fun k => (isOpenEmbedding_chart g k).continuous)
          (fun _ => axisPoints) (arcB g) k).Homotopic
        (e.trans ((sheetLoop δ (profile_eq_zero_iff.2 (Or.inl hu))
          (profile_eq_zero_iff.2 (Or.inr ⟨k, hv⟩))).trans e.symm)) := by
  have h0 := holeRadius_lt_edgeHeight k
  have h1 := edgeHeight_lt_topHeight k
  have hu : 1 - (vert g k (topHeight g k) : ℂ).re ^ 2 - (vert g k (topHeight g k) : ℂ).im ^ 2 =
      0 := by
    rw [vert_re, vert_im, clampHeight_of_mem k (h0.trans h1).le le_rfl, topHeight_sq]
    ring
  have hv : hole g k (vert g k (holeRadius g) : ℂ).re (vert g k (holeRadius g) : ℂ).im = 0 := by
    rw [vert_re, vert_im, clampHeight_of_mem k le_rfl (h0.trans h1).le, hole_eq]
    ring
  refine ⟨vert g k (topHeight g k), vert g k (holeRadius g), hu, hv,
    (Path.segment (topHeight g k) (holeRadius g)).map (vert g k).continuous,
    ((Path.segment (edgeHeight g) (topHeight g k)).map
      (sheetLift g k 1 (by norm_num)).continuous).cast (chart_axisPoints_one k) rfl, ?_⟩
  refine Path.Homotopic.trans_trans_symm_cast
    (Surface.chordPath (chart g k) (isOpenEmbedding_chart g k).continuous (axisPoints 1)
      (axisPoints 3))
    (chart_axisPoints_one k) (chart_axisPoints_three k)
    ((Path.segment (edgeHeight g) (topHeight g k)).map
      (sheetLift g k 1 (by norm_num)).continuous)
    ((Path.segment (edgeHeight g) (topHeight g k)).map
      (sheetLift g k (-1) (by norm_num)).continuous)
    ((Path.segment (topHeight g k) (holeRadius g)).map
      (sheetLift g k 1 (by norm_num)).continuous)
    ((Path.segment (topHeight g k) (holeRadius g)).map
      (sheetLift g k (-1) (by norm_num)).continuous)
    ((Path.segment (edgeHeight g) (holeRadius g)).map
      (sheetLift g k 1 (by norm_num)).continuous)
    ((Path.segment (edgeHeight g) (holeRadius g)).map
      (sheetLift g k (-1) (by norm_num)).continuous)
    (sheetLift_topHeight k) (sheetLift_holeRadius k).symm ?_
    (Path.Homotopic.map_segment_trans _ _ _ _) (Path.Homotopic.map_segment_trans _ _ _ _)
  refine (homotopic_chordPath_of_forall_mem_range (isOpenEmbedding_chart g k).isEmbedding _
    fun t => ?_).symm
  rw [Path.cast_coe, Path.trans_apply]
  split_ifs with h
  · exact sheetLift_mem_range_chart k 1 (by norm_num)
      (y := Path.segment (edgeHeight g) (holeRadius g) _)
      (Path.segment_mem_Icc h0.le _).1 (Path.segment_mem_Icc h0.le _).2
  · exact sheetLift_mem_range_chart k (-1) (by norm_num)
      (y := Path.segment (edgeHeight g) (holeRadius g) (unitInterval.symm _))
      (Path.segment_mem_Icc h0.le _).1 (Path.segment_mem_Icc h0.le _).2

/-! ### The loop of the arc `a` -/

/-- The points of the hole circle at the angles between `chartAngle` and `π - chartAngle` lie in
the image of the crossing chart. -/
theorem circleLift_mem_range_chart (k : Fin g) {θ : ℝ} (h1 : chartAngle ≤ θ)
    (h2 : θ ≤ Real.pi - chartAngle) : circleLift g k θ ∈ range (chart g k) := by
  have hr := holeRadius_pos k
  have hp := Real.pi_pos
  have ha := chartAngle_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc1 : Real.cos θ ≤ 1 / 4 := by
    rw [← cos_chartAngle]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith) h1
  have hc2 : -(1 / 4) ≤ Real.cos θ := by
    rw [← cos_chartAngle, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
  have hc : Real.cos θ ^ 2 ≤ 1 / 16 := by nlinarith
  rw [mem_range_chart_iff, circleLift_zero, circleLift_one]
  refine ⟨by positivity, ?_⟩
  unfold chartScale
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_le_mul_of_nonneg_left hc (sq_nonneg (holeRadius g)),
    sq_pos_of_pos hr]

/-- **The loop of the arc `a`.**  The loop made of the chord of the crossing chart of the hole
`k` from `(-1, 0)` to `(1, 0)` and of the arc `a` is the inverse of a class that represents the
boundary circle of the hole. -/
theorem exists_representsLoop_chordLoopA (k : Fin g) :
    ∃ γ : FundamentalGroup ↥(carrier g) (chart g k (axisPoints 0)),
      FundamentalGroup.RepresentsLoop γ (holeCircle g k) ∧
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (chordLoopA (chart g) (fun k => (isOpenEmbedding_chart g k).continuous)
            (fun _ => axisPoints) (arcA g) k)) = γ ∨
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (chordLoopA (chart g) (fun k => (isOpenEmbedding_chart g k).continuous)
            (fun _ => axisPoints) (arcA g) k)) = γ⁻¹) := by
  have hp := Real.pi_pos
  have ha := chartAngle_pos
  have hb := chartAngle_lt
  -- the loop once around the hole circle in the negative direction
  let ℓ : Path (chart g k (axisPoints 0)) (chart g k (axisPoints 0)) :=
    ((Path.segment (Real.pi - chartAngle) (-Real.pi - chartAngle)).map
      (circleLift g k).continuous).cast (chart_axisPoints_zero k) (chart_axisPoints_zero' k)
  have hℓ : FundamentalGroup.RepresentsLoop
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))⁻¹ (holeCircle g k) := by
    refine (FundamentalGroup.representsLoop_of_lift (holeCircle g k)
      ⟨Path.segment (Real.pi - chartAngle) (-Real.pi - chartAngle), Path.continuous _⟩ ℓ
      fun t => rfl).2 ?_
    change Path.segment (Real.pi - chartAngle) (-Real.pi - chartAngle) 1 =
      Path.segment (Real.pi - chartAngle) (-Real.pi - chartAngle) 0 - 2 * Real.pi
    rw [Path.target, Path.source]
    ring
  have hhom : (chordLoopA (chart g) (fun k => (isOpenEmbedding_chart g k).continuous)
      (fun _ => axisPoints) (arcA g) k).Homotopic ℓ := by
    refine Path.Homotopic.trans_cast _ _
      ((Path.segment (Real.pi - chartAngle) chartAngle).map (circleLift g k).continuous) _
      (chart_axisPoints_zero k) (chart_axisPoints_two k) (chart_axisPoints_zero' k) ?_
      (Path.Homotopic.map_segment_trans _ _ _ _)
    refine (homotopic_chordPath_of_forall_mem_range (isOpenEmbedding_chart g k).isEmbedding _
      fun t => ?_).symm
    obtain ⟨h2, h3⟩ := Path.segment_mem_Icc (a := Real.pi - chartAngle) (b := chartAngle)
      (by linarith) t
    exact circleLift_mem_range_chart k h2 h3
  refine ⟨(FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))⁻¹, hℓ, Or.inr ?_⟩
  rw [inv_inv, Path.Homotopic.Quotient.eq.2 hhom]

/-! ### The arc system of the model -/

/-- **Arcs and crossing charts on the cut standard surface.**  The cut standard surface of genus
`g` carries open embeddings `W k` of the plane, one for each hole, with pairwise disjoint closed
unit discs, and arcs `ca k` from `W k (1, 0)` to `W k (-1, 0)` and `cb k` from `W k (0, -1)` to
`W k (0, 1)` that form an arc system, such that the loop made of the horizontal chord and of
`ca k` represents the boundary circle of the hole `k` or its inverse, and the loop made of the
vertical chord and of `cb k` is homotopic to a conjugate of the sheet loop of a path of the cut
holed disc from the unit circle to the boundary circle of the hole `k`. -/
theorem exists_isArcSystem (g : ℕ) :
    ∃ (W : Fin g → EuclideanSpace ℝ (Fin 2) → ↥(carrier g))
      (hW : ∀ k, Topology.IsOpenEmbedding (W k)),
      Pairwise (fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1)) ∧
      ∃ (ca : ∀ k, Path (W k (axisPoints 2)) (W k (axisPoints 0)))
        (cb : ∀ k, Path (W k (axisPoints 3)) (W k (axisPoints 1))),
        IsArcSystem W (fun _ => axisPoints) ca cb ∧
        (∀ k, ∃ γ : FundamentalGroup ↥(carrier g) (W k (axisPoints 0)),
          FundamentalGroup.RepresentsLoop γ (holeCircle g k) ∧
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (chordLoopA W (fun k => (hW k).continuous) (fun _ => axisPoints) ca k)) = γ ∨
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (chordLoopA W (fun k => (hW k).continuous) (fun _ => axisPoints) ca k)) = γ⁻¹)) ∧
        ∀ k, ∃ (u v : ↥(disc g)) (hu : 1 - (u : ℂ).re ^ 2 - (u : ℂ).im ^ 2 = 0)
          (hv : hole g k (v : ℂ).re (v : ℂ).im = 0) (δ : Path u v)
          (e : Path (W k (axisPoints 1)) (sheetMap g 1 (by norm_num) u)),
          (chordLoopB W (fun k => (hW k).continuous) (fun _ => axisPoints) cb k).Homotopic
            (e.trans ((sheetLoop δ (profile_eq_zero_iff.2 (Or.inl hu))
              (profile_eq_zero_iff.2 (Or.inr ⟨k, hv⟩))).trans e.symm)) :=
  ⟨chart g, isOpenEmbedding_chart g, fun _ _ hkl => disjoint_image_chart_closedBall hkl,
    arcA g, arcB g, isArcSystem_chart g, exists_representsLoop_chordLoopA,
    exists_homotopic_chordLoopB⟩

end Surface.StandardCut
