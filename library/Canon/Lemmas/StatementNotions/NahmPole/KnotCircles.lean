/-
Circles in the boundary of the half space and charts straightening them.
-/
import Canon.Gauge.NahmPole.Knot.IteratedEdge
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Circles in the boundary of the half space

The circle of radius `r` in the plane `x² = y = 0` is compact and connected, lies in the boundary,
and over each of four arcs that cover it the coordinate transverse to the arc can be straightened
to a chart in which the circle is the axis `x¹ = x² = y = 0`.  The axis itself is straight in the
standard chart.
-/

noncomputable section

namespace KapustinWitten.KnotCircles

open Set Filter HalfSpace
open scoped Manifold ContDiff Topology

/-- The coordinates of a point of the half space. -/
abbrev co (q : Half) : Coord := coords chart q

/-- The point with coordinates `z`, for `0 ≤ z 3`. -/
abbrev pt (z : Coord) : Half := param chart z

theorem co_pt {z : Coord} (hz : 0 ≤ z 3) : co (pt z) = z :=
  coords_param (mem_domain_chart.2 hz)

theorem pt_co (q : Half) : pt (co q) = q :=
  param_coords (mem_source_chart q)

theorem co_three_nonneg (q : Half) : 0 ≤ co q 3 :=
  nonneg_of_mem_domain (coords_mem_domain (mem_source_chart q))

theorem continuous_co : Continuous co :=
  continuousOn_univ.1 ((contMDiffOn_coords chart_mem_maximalAtlas).continuousOn.mono
    fun q _ => mem_source_chart q)

/-- The circle of radius `r` in the boundary plane `x² = y = 0`. -/
def circle (r : ℝ) : Set Half :=
  {q | co q 0 ^ 2 + co q 1 ^ 2 = r ^ 2 ∧ co q 2 = 0 ∧ co q 3 = 0}

theorem circle_eq_range {r : ℝ} (hr : 0 < r) :
    circle r = range fun ζ : Circle => pt ![r * (ζ : ℂ).re, r * (ζ : ℂ).im, 0, 0] := by
  ext q
  constructor
  · rintro ⟨h, h2, h3⟩
    have hn : (⟨co q 0 / r, co q 1 / r⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, Metric.mem_sphere,
        dist_zero_right, Complex.norm_def, Complex.normSq_mk]
      rw [show co q 0 / r * (co q 0 / r) + co q 1 / r * (co q 1 / r) = 1 by
        field_simp; linarith]
      exact Real.sqrt_one
    refine ⟨⟨_, hn⟩, ?_⟩
    refine (congrArg (param chart) (funext fun μ => ?_)).trans (pt_co q)
    fin_cases μ
    · change r * (co q 0 / r) = co q 0
      exact mul_div_cancel₀ _ hr.ne'
    · change r * (co q 1 / r) = co q 1
      exact mul_div_cancel₀ _ hr.ne'
    · exact h2.symm
    · exact h3.symm
  · rintro ⟨ζ, rfl⟩
    have h : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simp only [circle, mem_ofPred_eq, co_pt (z := ![r * (ζ : ℂ).re, r * (ζ : ℂ).im, 0, 0])
      (by simp)]
    exact ⟨by simp; linear_combination r ^ 2 * h, rfl, rfl⟩

theorem isCompact_circle {r : ℝ} (hr : 0 < r) : IsCompact (circle r) ∧ IsConnected (circle r) := by
  have hc : Continuous fun ζ : Circle => pt ![r * (ζ : ℂ).re, r * (ζ : ℂ).im, 0, 0] :=
    (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
      (continuous_pi fun μ => by fin_cases μ <;> simp <;> fun_prop)
      fun ζ => mem_domain_chart.2 (by simp)
  rw [circle_eq_range hr]
  exact ⟨isCompact_range hc, isConnected_range hc⟩

theorem circle_subset_boundary (r : ℝ) : circle r ⊆ (𝓡∂ 4).boundary Half := fun q hq => by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, ← pt_co q,
    param_mem_interior_iff chart_mem_maximalAtlas (coords_mem_domain (mem_source_chart q)),
    show coords chart q 3 = 0 from hq.2.2]
  exact lt_irrefl 0

/-! ### The charts straightening a circle -/

variable (r : ℝ) (σ : Bool) (s : ℝ)

/-- The half circle in the graph of which a coordinate is straightened. -/
def height (t : ℝ) : ℝ := s * Real.sqrt (r ^ 2 - t ^ 2)

/-- Exchange of `x⁰` and `x¹`, or nothing. -/
def exchange (z : Coord) : Coord := cond σ ![z 1, z 0, z 2, z 3] z

/-- The straightening of the half circle. -/
def straighten (z : Coord) : Coord :=
  ![exchange σ z 0, exchange σ z 1 - height r s (exchange σ z 0), z 2, z 3]

/-- Its inverse. -/
def bend (w : Coord) : Coord :=
  exchange σ ![w 0, w 1 + height r s (w 0), w 2, w 3]

theorem bend_straighten (z : Coord) : bend r σ s (straighten r σ s z) = z := by
  cases σ <;> funext μ <;> fin_cases μ <;> simp [bend, straighten, exchange]

theorem straighten_bend (w : Coord) : straighten r σ s (bend r σ s w) = w := by
  cases σ <;> funext μ <;> fin_cases μ <;> simp [bend, straighten, exchange]

theorem straighten_three (z : Coord) : straighten r σ s z 3 = z 3 := by
  simp [straighten]

theorem bend_three (w : Coord) : bend r σ s w 3 = w 3 := by
  cases σ <;> simp [bend, exchange]

theorem continuous_straighten : Continuous (straighten r σ s) :=
  continuous_pi fun μ => by
    cases σ <;> fin_cases μ <;> simp [straighten, exchange, height] <;> fun_prop

theorem continuous_bend : Continuous (bend r σ s) :=
  continuous_pi fun μ => by
    cases σ <;> fin_cases μ <;> simp [bend, exchange, height] <;> fun_prop

theorem contDiffAt_straighten {z : Coord} (hz : exchange σ z 0 ^ 2 < r ^ 2) :
    ContDiffAt ℝ ∞ (straighten r σ s) z := by
  have h : r ^ 2 - exchange σ z 0 ^ 2 ≠ 0 := (sub_pos.2 hz).ne'
  refine contDiffAt_pi.2 fun μ => ?_
  cases σ <;> fin_cases μ <;> simp [straighten, exchange, height] at h ⊢ <;>
    fun_prop (disch := assumption)

theorem contDiffAt_bend {w : Coord} (hw : w 0 ^ 2 < r ^ 2) :
    ContDiffAt ℝ ∞ (bend r σ s) w := by
  have h : r ^ 2 - w 0 ^ 2 ≠ 0 := (sub_pos.2 hw).ne'
  refine contDiffAt_pi.2 fun μ => ?_
  cases σ <;> fin_cases μ <;> simp [bend, exchange, height] <;>
    fun_prop (disch := assumption)

/-- The straightening as a homeomorphism of the half space. -/
def straightenModel : Half ≃ₜ Half where
  toFun q := pt (straighten r σ s (co q))
  invFun q := pt (bend r σ s (co q))
  left_inv q := by
    dsimp only
    rw [co_pt (by simpa [straighten_three] using co_three_nonneg q), bend_straighten, pt_co]
  right_inv q := by
    dsimp only
    rw [co_pt (by simpa [bend_three] using co_three_nonneg q), straighten_bend, pt_co]
  continuous_toFun := (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
    ((continuous_straighten r σ s).comp continuous_co)
    fun q => mem_domain_chart.2 (by simpa [straighten_three] using co_three_nonneg q)
  continuous_invFun := (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
    ((continuous_bend r σ s).comp continuous_co)
    fun q => mem_domain_chart.2 (by simpa [bend_three] using co_three_nonneg q)

/-- The part of the half space over which the half circle is a graph. -/
def graphSet : Set Half :=
  {q | |exchange σ (co q) 0| < 4 / 5 * r ∧ r / 2 < s * exchange σ (co q) 1 ∧
    |exchange σ (co q) 1| < 6 / 5 * r ∧ |co q 2| < r ∧ co q 3 < r}

theorem isOpen_graphSet : IsOpen (graphSet r σ s) := by
  have h : ∀ μ, Continuous fun q => exchange σ (co q) μ := fun μ => by
    cases σ <;> fin_cases μ <;> simp [exchange] <;>
      exact (continuous_apply _).comp continuous_co
  exact (isOpen_lt (h 0).abs continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.mul (h 1))).inter
      ((isOpen_lt (h 1).abs continuous_const).inter
        ((isOpen_lt ((continuous_apply 2).comp continuous_co).abs continuous_const).inter
          (isOpen_lt ((continuous_apply 3).comp continuous_co) continuous_const))))

/-- The chart straightening a half circle. -/
def circleChart : OpenPartialHomeomorph Half (EuclideanHalfSpace 4) :=
  (straightenModel r σ s).toOpenPartialHomeomorph.restrOpen (graphSet r σ s) (isOpen_graphSet r σ s)

theorem source_circleChart : (circleChart r σ s).source = graphSet r σ s := by
  simp [circleChart]

theorem coords_circleChart (q : Half) :
    coords (circleChart r σ s) q = straighten r σ s (co q) := by
  change co (straightenModel r σ s q) = _
  exact co_pt (by simpa [straighten_three] using co_three_nonneg q)

variable {r}

theorem sq_lt_sq_of_mem_graphSet (hr : 0 < r) {q : Half} (hq : q ∈ graphSet r σ s) :
    exchange σ (co q) 0 ^ 2 < r ^ 2 :=
  sq_lt_sq.2 (hq.1.trans_le (by rw [abs_of_pos hr]; linarith))

theorem circleChart_mem_maximalAtlas (hr : 0 < r) :
    circleChart r σ s ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half := by
  have hco := contMDiffOn_coords chart_mem_maximalAtlas
  have hpt := contMDiffOn_param chart_mem_maximalAtlas
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · intro q hq
    rw [source_circleChart] at hq
    have h1 : ContMDiffWithinAt (𝓡∂ 4) 𝓘(ℝ, Coord) ∞ (straighten r σ s ∘ co)
        (circleChart r σ s).source q :=
      ((contDiffAt_straighten r σ s (sq_lt_sq_of_mem_graphSet σ s hr hq)).contMDiffAt
        ).comp_contMDiffWithinAt q ((hco q (mem_source_chart q)).mono fun y _ => mem_source_chart y)
    exact (hpt _ (mem_domain_chart.2 (by simpa [straighten_three] using co_three_nonneg q))).comp q
      h1 fun y _ => mem_domain_chart.2 (by simpa [straighten_three] using co_three_nonneg y)
  · intro q hq
    have hq' : (straightenModel r σ s).symm q ∈ graphSet r σ s := by
      simpa [circleChart] using hq
    have hw : co q 0 ^ 2 < r ^ 2 := by
      have h := sq_lt_sq_of_mem_graphSet σ s hr hq'
      rw [show co ((straightenModel r σ s).symm q) = bend r σ s (co q) from
        co_pt (by simpa [bend_three] using co_three_nonneg q)] at h
      cases σ <;> simpa [bend, exchange] using h
    have h1 : ContMDiffWithinAt (𝓡∂ 4) 𝓘(ℝ, Coord) ∞ (bend r σ s ∘ co)
        (circleChart r σ s).target q :=
      ((contDiffAt_bend r σ s hw).contMDiffAt).comp_contMDiffWithinAt q
        ((hco q (mem_source_chart q)).mono fun y _ => mem_source_chart y)
    exact (hpt _ (mem_domain_chart.2 (by simpa [bend_three] using co_three_nonneg q))).comp q
      h1 fun y _ => mem_domain_chart.2 (by simpa [bend_three] using co_three_nonneg y)

theorem isStraightAlong_circleChart (hr : 0 < r) (hs : s = 1 ∨ s = -1) :
    IsStraightAlong (circleChart r σ s) (circle r) := by
  intro q hq
  rw [source_circleChart] at hq
  have hc : exchange σ (co q) 0 ^ 2 < r ^ 2 := sq_lt_sq_of_mem_graphSet σ s hr hq
  have hsum : co q 0 ^ 2 + co q 1 ^ 2 =
      exchange σ (co q) 0 ^ 2 + exchange σ (co q) 1 ^ 2 := by
    cases σ <;> simp [exchange, add_comm]
  rw [coords_circleChart]
  simp only [circle, mem_ofPred_eq, straighten, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_zero, sub_eq_zero, height]
  rw [hsum]
  set a := exchange σ (co q) 0
  set b := exchange σ (co q) 1
  have hb : 0 < s * b := (half_pos hr).trans hq.2.1
  have hd : 0 ≤ r ^ 2 - a ^ 2 := (sub_pos.2 hc).le
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [show r ^ 2 - a ^ 2 = (s * b) ^ 2 by rcases hs with rfl | rfl <;> linarith,
      Real.sqrt_sq hb.le]
    rcases hs with rfl | rfl <;> ring
  · rw [h, mul_pow, Real.sq_sqrt hd]
    rcases hs with rfl | rfl <;> ring

theorem exists_circleChart (hr : 0 < r) {q : Half} (hq : q ∈ circle r) :
    ∃ (σ : Bool) (s : ℝ), (s = 1 ∨ s = -1) ∧ q ∈ (circleChart r σ s).source := by
  obtain ⟨h, h2, h3⟩ := hq
  have h23 : |co q 2| < r ∧ co q 3 < r := ⟨by rw [h2, abs_zero]; exact hr, by rw [h3]; exact hr⟩
  have key : ∀ σ : Bool, |exchange σ (co q) 0| < 4 / 5 * r →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ q ∈ (circleChart r σ s).source := by
    intro σ h0
    have hsum : exchange σ (co q) 0 ^ 2 + exchange σ (co q) 1 ^ 2 = r ^ 2 := by
      cases σ <;> simp [exchange] <;> linarith
    have hne : exchange σ (co q) 1 ≠ 0 := fun h1 => by
      nlinarith [abs_nonneg (exchange σ (co q) 0), sq_abs (exchange σ (co q) 0)]
    have hlt : |exchange σ (co q) 1| < 6 / 5 * r := by
      nlinarith [abs_nonneg (exchange σ (co q) 1), sq_abs (exchange σ (co q) 1),
        sq_nonneg (exchange σ (co q) 0)]
    have hbig : r / 2 < |exchange σ (co q) 1| := by
      nlinarith [abs_nonneg (exchange σ (co q) 0), sq_abs (exchange σ (co q) 0),
        abs_nonneg (exchange σ (co q) 1), sq_abs (exchange σ (co q) 1)]
    rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [abs_of_neg h1] at hbig
      exact ⟨-1, Or.inr rfl, by rw [source_circleChart]; exact ⟨h0, by linarith, hlt, h23⟩⟩
    · rw [abs_of_pos h1] at hbig
      exact ⟨1, Or.inl rfl, by rw [source_circleChart]; exact ⟨h0, by linarith, hlt, h23⟩⟩
  by_cases h0 : |co q 0| < 4 / 5 * r
  · obtain ⟨s, hs, h'⟩ := key false (by simpa [exchange] using h0)
    exact ⟨false, s, hs, h'⟩
  · obtain ⟨s, hs, h'⟩ := key true (by
      simp only [exchange, cond_true, Matrix.cons_val_zero]
      nlinarith [abs_nonneg (co q 0), sq_abs (co q 0), abs_nonneg (co q 1), sq_abs (co q 1),
        not_lt.1 h0])
    exact ⟨true, s, hs, h'⟩

/-- A chart of the smaller circle misses the larger one, and conversely. -/
theorem disjoint_circleChart {r' : ℝ} (hr : 0 < r)
    (h : r' ^ 2 * 4 ≤ r ^ 2 ∨ (3 * r) ^ 2 ≤ r' ^ 2 * 4)
    (hs : s = 1 ∨ s = -1) : Disjoint (circleChart r σ s).source (circle r') := by
  refine disjoint_left.2 fun q hq hq' => ?_
  rw [source_circleChart] at hq
  obtain ⟨ha, hb, hb2, -⟩ := hq
  have hsum : exchange σ (co q) 0 ^ 2 + exchange σ (co q) 1 ^ 2 = r' ^ 2 := by
    rw [← hq'.1]
    cases σ <;> simp [exchange, add_comm]
  have h1 : exchange σ (co q) 0 ^ 2 < (4 / 5 * r) ^ 2 :=
    sq_lt_sq.2 (by rwa [abs_of_pos (by linarith : (0 : ℝ) < 4 / 5 * r)])
  have h2 : exchange σ (co q) 1 ^ 2 < (6 / 5 * r) ^ 2 :=
    sq_lt_sq.2 (by rwa [abs_of_pos (by linarith : (0 : ℝ) < 6 / 5 * r)])
  rcases h with h | h
  · rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (exchange σ (co q) 0)]
  · nlinarith

/-- The axis `x¹ = x² = y = 0`. -/
def axis : Set Half := {q | co q 1 = 0 ∧ co q 2 = 0 ∧ co q 3 = 0}

/-- A whole axis satisfies the other conditions. -/
theorem isStraightAlong_axis : IsStraightAlong chart axis := fun _ _ => Iff.rfl

/-- The point `(1, 0, 0, 0)`, on the unit circle. -/
def marked : Half := pt ![1, 0, 0, 0]

theorem marked_mem : marked ∈ circle 1 := by
  simp [marked, circle, co_pt (z := ![1, 0, 0, 0]) (by simp)]

/-- The distance to the unit circle, in coordinates. -/
def radial (z : Coord) : ℝ :=
  Real.sqrt ((Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 + z 2 ^ 2 + z 3 ^ 2)

/-- The distance to the unit circle. -/
def circleDist (q : Half) : ℝ := radial (co q)

/-- In the chart straightening an arc of the unit circle the distance to the circle is between an
eighth of the distance to the axis and that distance, and less than two. -/
theorem circleDist_bounds (σ : Bool) (s : ℝ) (hs : s = 1 ∨ s = -1) {w : Coord}
    (hw : w ∈ domain (circleChart 1 σ s)) :
    1 / 8 * Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) ≤ circleDist (param (circleChart 1 σ s) w) ∧
      circleDist (param (circleChart 1 σ s) w) ≤ Real.sqrt (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) ∧
      circleDist (param (circleChart 1 σ s) w) < 2 := by
  set p := param (circleChart 1 σ s) w
  have hp : p ∈ graphSet 1 σ s := by
    rw [← source_circleChart]; exact param_mem_source hw
  have hwz : w = straighten 1 σ s (co p) := by
    rw [← coords_circleChart, coords_param hw]
  obtain ⟨ha, hb, hb2, hz2, hz3⟩ := hp
  set a := exchange σ (co p) 0 with hadef
  set b := exchange σ (co p) 1 with hbdef
  have hsum : co p 0 ^ 2 + co p 1 ^ 2 = a ^ 2 + b ^ 2 := by
    cases σ <;> simp [hadef, hbdef, exchange, add_comm]
  rw [hwz]
  simp only [circleDist, radial, straighten, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_zero, height, hsum, one_pow]
  rw [← hadef, ← hbdef]
  set c := Real.sqrt (1 - a ^ 2) with hcdef
  set R := Real.sqrt (a ^ 2 + b ^ 2) with hRdef
  have ha' : a ^ 2 < (4 / 5) ^ 2 := by
    nlinarith [sq_abs a, abs_nonneg a]
  have hc : 3 / 5 ≤ c := by
    rw [hcdef]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hc1 : c ≤ 1 := by
    rw [hcdef]; exact Real.sqrt_le_one.2 (by nlinarith)
  have hc2 : c ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hB : |b| ≤ R := Real.abs_le_sqrt (by nlinarith)
  have hR3 : R ≤ 3 := by nlinarith [sq_abs b, abs_nonneg b]
  have hkey : |R - 1| * (R + 1) = |b - s * c| * (|b| + c) := by
    have hbs : |b| + c = |b + s * c| := by
      rcases hs with rfl | rfl
      · rw [abs_of_pos (by linarith : (0 : ℝ) < b), one_mul, abs_of_nonneg (by linarith)]
      · rw [abs_of_neg (by linarith : b < 0), neg_one_mul, abs_of_neg (by linarith)]
        ring
    rw [hbs, ← abs_of_nonneg (by linarith : (0 : ℝ) ≤ R + 1), ← abs_mul, ← abs_mul]
    congr 1
    rcases hs with rfl | rfl <;> nlinarith
  have hle : |R - 1| ≤ |b - s * c| := by
    nlinarith [abs_nonneg (R - 1), abs_nonneg (b - s * c)]
  have hge : 1 / 8 * |b - s * c| ≤ |R - 1| := by
    nlinarith [abs_nonneg (R - 1), abs_nonneg (b - s * c), abs_nonneg b]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 / 8 : ℝ) = Real.sqrt ((1 / 8) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have h5 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) hge 2
    rw [mul_pow, sq_abs, sq_abs] at h5
    linarith [sq_nonneg (co p 2), sq_nonneg (co p 3)]
  · refine Real.sqrt_le_sqrt ?_
    have h5 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs, sq_abs] at h5
    linarith
  · rw [Real.sqrt_lt' two_pos]
    have h6 : co p 2 ^ 2 < 1 := by nlinarith [abs_nonneg (co p 2), sq_abs (co p 2)]
    have h7 : co p 3 ^ 2 < 1 := by nlinarith [co_three_nonneg p]
    have h9 : b ^ 2 < (6 / 5) ^ 2 :=
      sq_lt_sq.2 (by rwa [mul_one, ← abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at hb2)
    have h10 : R ≤ 2 := abs_le_of_sq_le_sq' (by linarith) zero_le_two |>.2
    have h8 : (R - 1) ^ 2 ≤ 1 :=
      sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith

end KapustinWitten.KnotCircles

end
