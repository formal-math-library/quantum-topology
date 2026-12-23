/-
The theta graph of three meridian halves between the poles of the sphere.
-/
import Canon.Lemmas.Surface.GreatCircle
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fin.Rev

/-!
# Three arcs between the poles

Three halves of great circles run from pole to pole, through the points `(1, 0, 0)`, `(0, 1, 0)`
and `(-1, 0, 0)`.  An end of an arc is a pair `(v, k)` of a pole, `true` the north one, and the
number of the arc.  Seen from outside the arcs follow each other anticlockwise in the order
`0, 1, 2` at the north pole and `0, 2, 1` at the south pole.  They cut the sphere into three
regions; the one between the arcs `0` and `1` is the open quarter `x > 0`, `y > 0`.
-/

noncomputable section

open Set Metric Real

namespace Surface.SphereTheta

open EmbeddedSphereGraphExamples

/-- The sign of the height of a pole. -/
def sign (v : Bool) : ℝ := if v then 1 else -1

theorem sign_sq (v : Bool) : sign v ^ 2 = 1 := by cases v <;> simp [sign]

/-- The first coordinate of the middle of an arc. -/
def midX (k : Fin 3) : ℝ := ![1, 0, -1] k

/-- The second coordinate of the middle of an arc. -/
def midY (k : Fin 3) : ℝ := ![0, 1, 0] k

theorem midX_sq_add_midY_sq (k : Fin 3) : midX k ^ 2 + midY k ^ 2 = 1 := by
  fin_cases k <;> simp [midX, midY]

/-- The disc about a pole. -/
def chart (v : Bool) : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if v then northChart else southChart

theorem chart_val (v : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (chart v w : EuclideanSpace ℝ (Fin 3)) =
      vec (w.re / 2) (sign v * (w.im / 2)) (sign v * height w) := by
  cases v
  · show halfTurn (northChart w : EuclideanSpace ℝ (Fin 3)) = _
    rw [halfTurn_vec, northChart_val hw]
    simp [vec, sign]
  · simp [chart, sign, northChart_val hw]

theorem contDiffOn_chart (v : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (chart v w : EuclideanSpace ℝ (Fin 3))) (ball 0 1) := by
  cases v
  · exact contDiffOn_southChart
  · exact fun w hw => ((contDiffAt_vec_height hw).congr_of_eventuallyEq
      (eventuallyEq_northChart hw)).contDiffWithinAt

theorem injOn_chart (v : Bool) : InjOn (chart v) (ball (0 : ℂ) 1) := by
  cases v
  · exact injOn_southChart
  · exact injOn_northChart

theorem det_chart_pos (v : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < Matrix.det (Matrix.of ![⇑(chart v w : EuclideanSpace ℝ (Fin 3)),
      ⇑(fderiv ℝ (fun z => (chart v z : EuclideanSpace ℝ (Fin 3))) w 1),
      ⇑(fderiv ℝ (fun z => (chart v z : EuclideanSpace ℝ (Fin 3))) w Complex.I)]) := by
  cases v
  · exact det_southChart_pos hw
  · exact det_northChart_pos hw

theorem disjoint_chart :
    Pairwise fun v v' => Disjoint (chart v '' ball 0 1) (chart v' '' ball 0 1) := by
  intro v v' h
  cases v <;> cases v' <;> first | exact absurd rfl h | skip
  · exact disjoint_northChart_southChart.symm
  · exact disjoint_northChart_southChart

/-- The arc `k`, run from the pole `v`. -/
def arc (d : Bool × Fin 3) (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  point (midX d.2 * sin (π * t)) (midY d.2 * sin (π * t)) (sign d.1 * cos (π * t)) (by
    linear_combination sin (π * t) ^ 2 * midX_sq_add_midY_sq d.2 +
      cos (π * t) ^ 2 * sign_sq d.1 + sin_sq_add_cos_sq (π * t))

theorem arc_val (d : Bool × Fin 3) (t : ℝ) : (arc d t : EuclideanSpace ℝ (Fin 3)) =
    vec (midX d.2 * sin (π * t)) (midY d.2 * sin (π * t)) (sign d.1 * cos (π * t)) := rfl

/-- The other end of the same arc. -/
def flip : Equiv.Perm (Bool × Fin 3) := Equiv.prodCongr Equiv.boolNot (Equiv.refl _)

theorem flip_apply (d : Bool × Fin 3) : flip d = (!d.1, d.2) := rfl

/-- The next arc anticlockwise at the same pole. -/
def rotation : Equiv.Perm (Bool × Fin 3) where
  toFun d := (d.1, if d.1 then d.2 + 1 else d.2 - 1)
  invFun d := (d.1, if d.1 then d.2 - 1 else d.2 + 1)
  left_inv := by decide
  right_inv := by decide

/-- The direction in which an arc leaves a pole, in the disc about it. -/
def direction (d : Bool × Fin 3) : Circle :=
  Circle.exp (![0, sign d.1 * (π / 2), π] d.2)

theorem direction_re (d : Bool × Fin 3) : (direction d : ℂ).re = midX d.2 := by
  obtain ⟨v, k⟩ := d
  fin_cases k <;> cases v <;>
    simp [direction, Circle.coe_exp, midX, sign]

theorem direction_im (d : Bool × Fin 3) : (direction d : ℂ).im = sign d.1 * midY d.2 := by
  obtain ⟨v, k⟩ := d
  fin_cases k <;> cases v <;>
    simp [direction, Circle.coe_exp, midY, sign]

theorem eq_of_mid_eq {i j : Fin 3} (h1 : midX i = midX j) (h2 : midY i = midY j) : i = j := by
  revert h1 h2
  fin_cases i <;> fin_cases j <;> simp [midX, midY] <;> norm_num

theorem direction_injective {d e : Bool × Fin 3} (hv : d.1 = e.1)
    (h : direction d = direction e) : d = e := by
  refine Prod.ext hv (eq_of_mid_eq ?_ ?_)
  · rw [← direction_re, ← direction_re, h]
  · have := congrArg (fun z : Circle => (z : ℂ).im) h
    simp only [direction_im, hv] at this
    exact mul_left_cancel₀ (by cases e.1 <;> simp [sign]) this

/-- The angle from an arc to the next one anticlockwise. -/
def turn (d : Bool × Fin 3) : ℝ :=
  if d.1 then ![π / 2, π / 2, π] d.2 else ![π, π / 2, π / 2] d.2

theorem exists_turn (d : Bool × Fin 3) : ∃ θ ∈ Ioc 0 (2 * π),
    direction (rotation d) = Circle.exp θ * direction d ∧
      ∀ e : Bool × Fin 3, e.1 = d.1 → ∀ φ ∈ Ioo 0 θ, direction e ≠ Circle.exp φ * direction d := by
  refine ⟨turn d, ?_, Circle.ext (Complex.ext ?_ ?_), ?_⟩
  · obtain ⟨v, k⟩ := d
    fin_cases k <;> cases v <;> simp [turn] <;> constructor <;> linarith [pi_pos]
  · rw [Circle.coe_mul, Complex.mul_re, direction_re, direction_re, direction_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    obtain ⟨v, k⟩ := d
    fin_cases k <;> cases v <;> simp [turn, rotation, midX, midY, sign]
  · rw [Circle.coe_mul, Complex.mul_im, direction_re, direction_im, direction_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    obtain ⟨v, k⟩ := d
    fin_cases k <;> cases v <;> simp [turn, rotation, midX, midY, sign]
  · rintro ⟨v', j⟩ hv φ hφ h
    have hre := congrArg (fun z : Circle => (z : ℂ).re) h
    have him := congrArg (fun z : Circle => (z : ℂ).im) h
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im, direction_re, direction_im,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    obtain ⟨v, k⟩ := d
    simp only at hv
    subst hv
    have hlt : turn (v', k) ≤ π := by
      fin_cases k <;> cases v' <;> simp [turn] <;> linarith [pi_pos]
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2])
    have hc : φ < π / 2 → 0 < cos φ := fun h' =>
      cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], h'⟩
    have h2 := hφ.2
    fin_cases k <;> fin_cases j <;> cases v' <;> simp [turn, midX, midY, sign] at hre him h2 <;>
      first
        | linarith
        | linarith [hc h2]

theorem continuousOn_arc (d : Bool × Fin 3) : ContinuousOn (arc d) (Icc 0 1) := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  simp only [Function.comp_def, arc_val]
  unfold vec
  fun_prop

theorem contDiffOn_arc (d : Bool × Fin 3) :
    ContDiffOn ℝ 1 (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) (Ioo 0 1) := by
  simp only [arc_val]
  refine (contDiff_euclidean.2 fun i => ?_).contDiffOn
  fin_cases i <;> simp only [vec] <;> dsimp <;> fun_prop

theorem deriv_arc_ne_zero (d : Bool × Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
  intro h
  simp only [arc_val] at h
  have hl : HasDerivAt (fun t : ℝ => π * t) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have hd : HasDerivAt
      (fun t => vec (midX d.2 * sin (π * t)) (midY d.2 * sin (π * t)) (sign d.1 * cos (π * t)))
      (vec (midX d.2 * (cos (π * t) * π)) (midY d.2 * (cos (π * t) * π))
        (sign d.1 * (-sin (π * t) * π))) t := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i <;> dsimp
    · exact ((Real.hasDerivAt_sin _).comp t hl).const_mul _
    · exact ((Real.hasDerivAt_sin _).comp t hl).const_mul _
    · exact ((Real.hasDerivAt_cos _).comp t hl).const_mul _
  rw [hd.deriv] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hs : 0 < sin (π * t) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (by nlinarith [pi_pos, ht.2])
  cases hv : d.1 <;> simp [vec, sign, hv, pi_ne_zero, hs.ne'] at h0

theorem arc_zero (d : Bool × Fin 3) : arc d 0 = chart d.1 0 := by
  apply Subtype.ext
  rw [arc_val, chart_val _ (mem_ball_self one_pos)]
  simp [height]

theorem arc_flip (d : Bool × Fin 3) (t : ℝ) : arc (flip d) t = arc d (1 - t) := by
  apply Subtype.ext
  rw [arc_val, arc_val, flip_apply, show π * (1 - t) = π - π * t by ring, sin_pi_sub, cos_pi_sub]
  cases d.1 <;> simp [sign]

theorem eq_of_arc_eq {d e : Bool × Fin 3} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : arc d s = arc e t) :
    e = d ∧ t = s ∨ e = flip d ∧ t = 1 - s := by
  have hv := congrArg Subtype.val h
  simp only [arc_val] at hv
  have h0 : midX d.2 * sin (π * s) = midX e.2 * sin (π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
  have h1 : midY d.2 * sin (π * s) = midY e.2 * sin (π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
  have h2 : sign d.1 * cos (π * s) = sign e.1 * cos (π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, π * u ∈ Icc 0 π := fun u hu =>
    ⟨mul_nonneg pi_pos.le hu.1, by nlinarith [pi_pos, hu.2]⟩
  have hpos : 0 < sin (π * s) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs.1) (by nlinarith [pi_pos, hs.2])
  by_cases hde : e.1 = d.1
  · rw [hde] at h2
    have hc : cos (π * s) = cos (π * t) :=
      mul_left_cancel₀ (by cases d.1 <;> simp [sign]) h2
    have hts : t = s := (mul_left_cancel₀ pi_ne_zero (injOn_cos (hmem s (Ioo_subset_Icc_self hs))
      (hmem t (Ioo_subset_Icc_self ht)) hc)).symm
    subst hts
    exact Or.inl ⟨Prod.ext hde (eq_of_mid_eq (mul_right_cancel₀ hpos.ne' h0).symm
      (mul_right_cancel₀ hpos.ne' h1).symm), rfl⟩
  · have he : e.1 = !d.1 := by revert hde; cases d.1 <;> cases e.1 <;> simp
    have hc : cos (π * (1 - s)) = cos (π * t) := by
      rw [show π * (1 - s) = π - π * s by ring, cos_pi_sub]
      rw [he] at h2
      cases hd : d.1 <;> simp [sign, hd] at h2 <;> linarith
    have hts : t = 1 - s := (mul_left_cancel₀ pi_ne_zero
      (injOn_cos (hmem _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (hmem t (Ioo_subset_Icc_self ht)) hc)).symm
    have hsin : sin (π * t) = sin (π * s) := by
      rw [hts, show π * (1 - s) = π - π * s by ring, sin_pi_sub]
    rw [hsin] at h0 h1
    exact Or.inr ⟨Prod.ext he (eq_of_mid_eq (mul_right_cancel₀ hpos.ne' h0).symm
      (mul_right_cancel₀ hpos.ne' h1).symm), hts⟩

theorem norm_mul_direction (d : Bool × Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * (direction d : ℂ)‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem chart_mul_direction (d : Bool × Fin 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (chart d.1 ((r : ℂ) * (direction d : ℂ)) : EuclideanSpace ℝ (Fin 3)) =
      vec (midX d.2 * (r / 2)) (midY d.2 * (r / 2)) (sign d.1 * √(1 - (r / 2) ^ 2)) := by
  rw [chart_val _ (by rw [mem_ball_zero_iff, norm_mul_direction d hr.1.le]; exact hr.2), height,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, direction_re, direction_im]
  have e0 : r * midX d.2 / 2 = midX d.2 * (r / 2) := by ring
  have e1 : sign d.1 * (r * (sign d.1 * midY d.2) / 2) = midY d.2 * (r / 2) := by
    linear_combination (midY d.2 * r / 2) * sign_sq d.1
  have e2 : 1 - (r * midX d.2 / 2) ^ 2 - (r * (sign d.1 * midY d.2) / 2) ^ 2 = 1 - (r / 2) ^ 2 := by
    linear_combination (-(r / 2) ^ 2) * midX_sq_add_midY_sq d.2 -
      ((midY d.2 * r / 2) ^ 2) * sign_sq d.1
  rw [e2, e0, e1]

theorem exists_radius (d : Bool × Fin 3) : ∃ u ∈ Ioc (0 : ℝ) 1, arc d '' Ioo 0 u =
    (fun r : ℝ => chart d.1 ((r : ℂ) * (direction d : ℂ))) '' Ioo 0 1 := by
  refine ⟨1 / 6, ⟨by norm_num, by norm_num⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hb : 0 < π * t ∧ π * t < π / 6 :=
      ⟨mul_pos pi_pos ht.1, by nlinarith [ht.2, pi_pos]⟩
    have hsin : sin (π * t) < 1 / 2 := by
      rw [← sin_pi_div_six]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) hb.2
    have hpos : 0 < sin (π * t) := sin_pos_of_pos_of_lt_pi hb.1 (by linarith [pi_pos])
    have hr : 2 * sin (π * t) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨_, hr, Subtype.ext ?_⟩
    show (chart d.1 _ : EuclideanSpace ℝ (Fin 3)) = _
    rw [chart_mul_direction d hr, arc_val, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), ← cos_sq',
      sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)]
  · rintro ⟨r, hr, rfl⟩
    have hb1 : arcsin (r / 2) < π / 6 := by
      rw [← arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ π / 6) (by linarith [pi_pos]),
        sin_pi_div_six]
      exact arcsin_lt_arcsin (by linarith [hr.1]) (by linarith [hr.2]) (by norm_num)
    have hb0 : 0 < arcsin (r / 2) := arcsin_pos.2 (by linarith [hr.1])
    refine ⟨arcsin (r / 2) / π, ⟨by positivity, by rw [div_lt_iff₀ pi_pos]; linarith⟩,
      Subtype.ext ?_⟩
    show (arc d _ : EuclideanSpace ℝ (Fin 3)) = (chart d.1 _ : EuclideanSpace ℝ (Fin 3))
    rw [chart_mul_direction d hr, arc_val, mul_div_cancel₀ _ pi_pos.ne', cos_arcsin,
      sin_arcsin (by linarith [hr.1]) (by linarith [hr.2])]

theorem exists_radius_of_chart_eq {v : Bool} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (d : Bool × Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : chart v w = arc d t) :
    ∃ e : Bool × Fin 3, e.1 = v ∧ ∃ r ∈ Ioo (0 : ℝ) 1, w = (r : ℂ) * (direction e : ℂ) := by
  have hv := congrArg Subtype.val h
  rw [chart_val v hw, arc_val] at hv
  have h0 : w.re / 2 = midX d.2 * sin (π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
  have h1 : sign v * (w.im / 2) = midY d.2 * sin (π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
  have hpos : 0 < sin (π * t) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (by nlinarith [pi_pos, ht.2])
  have hw' : w = ((2 * sin (π * t) : ℝ) : ℂ) * (direction (v, d.2) : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, direction_re]
      linear_combination 2 * h0
    · rw [Complex.im_ofReal_mul, direction_im]
      linear_combination 2 * sign v * h1 - w.im * sign_sq v
  have hn := congrArg (‖·‖) hw'
  simp only [norm_mul_direction (v, d.2) (by linarith : (0 : ℝ) ≤ 2 * sin (π * t))] at hn
  exact ⟨(v, d.2), rfl, _, ⟨by linarith, hn ▸ mem_ball_zero_iff.1 hw⟩, hw'⟩

/-- The points of the three arcs and the poles. -/
def carrier : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  range (fun v => chart v 0) ∪ ⋃ d, arc d '' Ioo 0 1

/-- The arcs cover the circle `y = 0` and the half of `x = 0` where `y` is positive. -/
theorem mem_carrier {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {k : Fin 3} {r : ℝ} (hr : 0 < r)
    (h0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = midX k * r)
    (h1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = midY k * r) : x ∈ carrier := by
  have hn := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
  rw [mem_sphere_zero_iff_norm.1 x.2] at hn
  simp [Fin.sum_univ_three, h0, h1] at hn
  set z := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hz : r ^ 2 + z ^ 2 = 1 := by
    linear_combination -hn - r ^ 2 * midX_sq_add_midY_sq k
  have hzi : -1 < z ∧ z < 1 := by constructor <;> nlinarith [mul_pos hr hr]
  refine Or.inr (mem_iUnion.2 ⟨(true, k), arccos z / π, ⟨?_, ?_⟩, Subtype.ext ?_⟩)
  · exact div_pos (arccos_pos.2 hzi.2) pi_pos
  · rw [div_lt_one pi_pos]
    exact lt_of_le_of_ne (arccos_le_pi z) fun he => hzi.1.not_ge (arccos_eq_pi.1 he)
  · rw [arc_val, mul_div_cancel₀ _ pi_ne_zero, sin_arccos, cos_arccos hzi.1.le hzi.2.le,
      show 1 - z ^ 2 = r ^ 2 by linarith, sqrt_sq hr.le]
    ext i
    fin_cases i <;> simp [vec, sign, h0, h1, z]

/-- The open quarter between the arcs `0` and `1`. -/
def quarter : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | 0 < (x : EuclideanSpace ℝ (Fin 3)) 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 3)) 1}

/-- A component of the complement of the arcs that meets the quarter lies in it. -/
theorem connectedComponentIn_subset_quarter {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∈ carrierᶜ) (hq : x ∈ quarter) : connectedComponentIn carrierᶜ x ⊆ quarter := by
  have hc : ∀ i, Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (y : EuclideanSpace ℝ (Fin 3)) i := fun i => by fun_prop
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    ((isOpen_lt continuous_const (hc 0)).inter (isOpen_lt continuous_const (hc 1)))
    ((isOpen_lt (hc 0) (continuous_const (y := (0 : ℝ)))).union
      (isOpen_lt (hc 1) (continuous_const (y := (0 : ℝ))))) ?_ ?_
    ⟨x, mem_connectedComponentIn hx, hq⟩
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    rcases hy' with h | h
    · exact lt_asymm hy.1 h
    · exact lt_asymm hy.2 h
  · intro y hy
    have hy' := connectedComponentIn_subset _ _ hy
    rcases lt_trichotomy ((y : EuclideanSpace ℝ (Fin 3)) 1) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inr h1)
    · rcases lt_trichotomy ((y : EuclideanSpace ℝ (Fin 3)) 0) 0 with h0 | h0 | h0
      · exact absurd (mem_carrier (k := 2) (neg_pos.2 h0) (by simp [midX]) (by simp [midY, h1])) hy'
      · refine absurd (Or.inl ?_) hy'
        have hn := EuclideanSpace.norm_sq_eq (y : EuclideanSpace ℝ (Fin 3))
        rw [mem_sphere_zero_iff_norm.1 y.2] at hn
        simp [Fin.sum_univ_three, h0, h1] at hn
        rcases sq_eq_one_iff.1 hn.symm with h2 | h2 <;> [refine ⟨true, Subtype.ext ?_⟩; refine ⟨false, Subtype.ext ?_⟩] <;>
          (show (chart _ 0 : EuclideanSpace ℝ (Fin 3)) = _
           rw [chart_val _ (mem_ball_self one_pos)]
           ext i
           fin_cases i <;> simp [vec, sign, height, h0, h1, h2])
      · exact absurd (mem_carrier (k := 0) h0 (by simp [midX]) (by simp [midY, h1])) hy'
    · rcases lt_trichotomy ((y : EuclideanSpace ℝ (Fin 3)) 0) 0 with h0 | h0 | h0
      · exact Or.inr (Or.inl h0)
      · exact absurd (mem_carrier (k := 1) h1 (by simp [midX, h0]) (by simp [midY])) hy'
      · exact Or.inl ⟨h0, h1⟩

/-- A point of the disc about a pole is in the quarter when it is in the matching quadrant. -/
theorem chart_mem_quarter_iff {v : Bool} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    chart v w ∈ quarter ↔ 0 < w.re ∧ 0 < sign v * w.im := by
  simp only [quarter, Set.mem_ofPred_eq, chart_val v hw]
  simp [vec]
  intro _
  constructor <;> intro h <;> linarith

end Surface.SphereTheta

end
