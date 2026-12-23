import Canon.Lemmas.CobordismSingularities.ConeCurve
import Canon.Lemmas.CobordismSingularities.LoopedLevel

/-!
# Strands and beads in framed three-manifolds

For sets `V` and `E` and maps `s t : E → V` the framed singularity datum of length three in
dimension three whose manifolds are framed three-manifolds with strands, labelled in `V`, and
beads on them, labelled in `E`: a strand has the label `s e` before a bead `e` and `t e` behind it.
There are no walls.

* The link at a strand is the unit circle `e`, the boundary of the flat disc: a vector with the
  tangential component `w`, the radial component `b` and the component `c` along the strand has
  the frame `(w + b e, c)`.
* The link at a bead is a sphere with two strands through it, cut open there: the product of the
  unit circle `e` and the part `r ≥ 0` of the closed curve `coneRise r ^ 2 + x ^ 2 = 1`.  Near
  `x = -1`, where the strand enters, and `x = 1`, where it leaves, it is flat, the product of the
  strand and the disc.

## Main definitions

* `CobordismSingularities.strandDatum s t`: the datum.

## Main results

* `CobordismSingularities.mem_strandDatum_strand`: the link at a strand.
* `CobordismSingularities.mem_strandDatum_bead`: the regular part of the link at a bead.
* `CobordismSingularities.mem_strandDatum_poles`: the singular points of the link at a bead.
-/

open scoped ContDiff Topology
open CategoryTheory Bundle HigherBord HigherCat

namespace CobordismSingularities

/-! ### The equations -/

/-- The equations of the double of the circle: the coordinates are the radial one of codimension
one, which is `1` on the circle, and the plane. -/
def strandEquation (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![v 0 ^ 2 - 1, v 1 ^ 2 + v 2 ^ 2 - 1]

/-- The equations of the double of the cut sphere: the coordinates are the radial ones of
codimensions two and one, the plane of the circle, an unused one, and the height. -/
noncomputable def beadEquation (v : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![v 1 ^ 2 - 1, v 2 ^ 2 + v 3 ^ 2 - 1, v 4, coneRise (v 0) ^ 2 + v 5 ^ 2 - 1]

/-- The equations of the two points of the sphere on the strand. -/
def polesEquation (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![v 0, v 1, v 2, v 3, v 4, v 5 ^ 2 - 1]

/-- The equations of the circle are smooth. -/
theorem contDiff_strandEquation : ContDiff ℝ ∞ strandEquation := by
  rw [contDiff_pi]
  intro p
  fin_cases p
  · exact ((contDiff_apply ℝ ℝ 0).pow 2).sub contDiff_const
  · exact (((contDiff_apply ℝ ℝ 1).pow 2).add ((contDiff_apply ℝ ℝ 2).pow 2)).sub contDiff_const

/-- The equations of the cut sphere are smooth. -/
theorem contDiff_beadEquation : ContDiff ℝ ∞ beadEquation := by
  rw [contDiff_pi]
  intro p
  fin_cases p
  · exact ((contDiff_apply ℝ ℝ 1).pow 2).sub contDiff_const
  · exact (((contDiff_apply ℝ ℝ 2).pow 2).add ((contDiff_apply ℝ ℝ 3).pow 2)).sub contDiff_const
  · exact contDiff_apply ℝ ℝ 4
  · exact (((contDiff_coneRise.comp (contDiff_apply ℝ ℝ 0)).pow 2).add
      ((contDiff_apply ℝ ℝ 5).pow 2)).sub contDiff_const

/-- The equations of the two points are smooth. -/
theorem contDiff_polesEquation : ContDiff ℝ ∞ polesEquation := by
  rw [contDiff_pi]
  intro p
  fin_cases p
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_apply ℝ ℝ 1
  · exact contDiff_apply ℝ ℝ 2
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 4
  · exact ((contDiff_apply ℝ ℝ 5).pow 2).sub contDiff_const

/-- A coordinate along a line. -/
private theorem hasDerivAt_line {r : ℕ} (v u : Fin r → ℝ) (p : Fin r) :
    HasDerivAt (fun s : ℝ => v p + s * u p) (u p) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (v p)

/-- The derivative of the equations of the circle. -/
theorem fderiv_strandEquation (v u : Fin 3 → ℝ) :
    fderiv ℝ strandEquation v u = ![2 * v 0 * u 0, 2 * v 1 * u 1 + 2 * v 2 * u 2] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_strandEquation.differentiable (by simp) v) fun p => ?_
  fin_cases p
  · have h : HasDerivAt (fun s : ℝ => (v 0 + s * u 0) ^ 2 - 1) (2 * v 0 * u 0) 0 :=
      (((hasDerivAt_line v u 0).pow 2).sub_const 1).congr_deriv (by simp)
    simpa [strandEquation] using h
  · have h : HasDerivAt (fun s : ℝ => (v 1 + s * u 1) ^ 2 + (v 2 + s * u 2) ^ 2 - 1)
        (2 * v 1 * u 1 + 2 * v 2 * u 2) 0 :=
      ((((hasDerivAt_line v u 1).pow 2).add ((hasDerivAt_line v u 2).pow 2)).sub_const
        1).congr_deriv (by simp)
    simpa [strandEquation] using h

/-- The derivative of the equations of the cut sphere. -/
theorem fderiv_beadEquation (v u : Fin 6 → ℝ) :
    fderiv ℝ beadEquation v u =
      ![2 * v 1 * u 1, 2 * v 2 * u 2 + 2 * v 3 * u 3, u 4,
        2 * coneRise (v 0) * deriv coneRise (v 0) * u 0 + 2 * v 5 * u 5] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_beadEquation.differentiable (by simp) v) fun p => ?_
  have hr : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0)) (deriv coneRise (v 0) * u 0) 0 := by
    have h : HasDerivAt coneRise (deriv coneRise (v 0)) (v 0 + 0 * u 0) := by
      rw [zero_mul, add_zero]
      exact ((contDiff_coneRise.differentiable (by simp)) (v 0)).hasDerivAt
    exact h.comp (0 : ℝ) (hasDerivAt_line v u 0)
  fin_cases p
  · have h : HasDerivAt (fun s : ℝ => (v 1 + s * u 1) ^ 2 - 1) (2 * v 1 * u 1) 0 :=
      (((hasDerivAt_line v u 1).pow 2).sub_const 1).congr_deriv (by simp)
    simpa [beadEquation] using h
  · have h : HasDerivAt (fun s : ℝ => (v 2 + s * u 2) ^ 2 + (v 3 + s * u 3) ^ 2 - 1)
        (2 * v 2 * u 2 + 2 * v 3 * u 3) 0 :=
      ((((hasDerivAt_line v u 2).pow 2).add ((hasDerivAt_line v u 3).pow 2)).sub_const
        1).congr_deriv (by simp)
    simpa [beadEquation] using h
  · simpa [beadEquation] using hasDerivAt_line v u 4
  · have h : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0) ^ 2 + (v 5 + s * u 5) ^ 2 - 1)
        (2 * coneRise (v 0) * deriv coneRise (v 0) * u 0 + 2 * v 5 * u 5) 0 :=
      (((hr.pow 2).add ((hasDerivAt_line v u 5).pow 2)).sub_const 1).congr_deriv (by simp; ring)
    simpa [beadEquation] using h

/-- The derivative of the equations of the two points. -/
theorem fderiv_polesEquation (v u : Fin 6 → ℝ) :
    fderiv ℝ polesEquation v u = ![u 0, u 1, u 2, u 3, u 4, 2 * v 5 * u 5] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_polesEquation.differentiable (by simp) v) fun p => ?_
  fin_cases p
  · simpa [polesEquation] using hasDerivAt_line v u 0
  · simpa [polesEquation] using hasDerivAt_line v u 1
  · simpa [polesEquation] using hasDerivAt_line v u 2
  · simpa [polesEquation] using hasDerivAt_line v u 3
  · simpa [polesEquation] using hasDerivAt_line v u 4
  · have h : HasDerivAt (fun s : ℝ => (v 5 + s * u 5) ^ 2 - 1) (2 * v 5 * u 5) 0 :=
      (((hasDerivAt_line v u 5).pow 2).sub_const 1).congr_deriv (by simp)
    simpa [polesEquation] using h

/-- A point is on the circle when its radial coordinate is `±1` and it is on the unit circle. -/
theorem strandEquation_eq_zero_iff (v : Fin 3 → ℝ) :
    strandEquation v = 0 ↔ v 0 ^ 2 = 1 ∧ v 1 ^ 2 + v 2 ^ 2 = 1 := by
  simp [strandEquation, sub_eq_zero]

/-- The points of the cut sphere. -/
theorem beadEquation_eq_zero_iff (v : Fin 6 → ℝ) :
    beadEquation v = 0 ↔ v 1 ^ 2 = 1 ∧ v 2 ^ 2 + v 3 ^ 2 = 1 ∧ v 4 = 0 ∧
      coneRise (v 0) ^ 2 + v 5 ^ 2 = 1 := by
  simp [beadEquation, sub_eq_zero]

/-- The two points of the sphere on the strand. -/
theorem polesEquation_eq_zero_iff (v : Fin 6 → ℝ) :
    polesEquation v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 ^ 2 = 1 := by
  simp [polesEquation, sub_eq_zero]

/-- At a point of the cut sphere the rise and the height are not both stationary. -/
theorem bead_regular {v : Fin 6 → ℝ} (h : beadEquation v = 0) :
    0 < v 5 ^ 2 + (coneRise (v 0) * deriv coneRise (v 0)) ^ 2 := by
  obtain ⟨-, -, -, h1⟩ := (beadEquation_eq_zero_iff v).1 h
  by_cases h2 : v 5 = 0
  · have hne : coneRise (v 0) ≠ 0 := fun h0 => by
      rw [h0, h2] at h1
      norm_num at h1
    have h4 : coneRise (v 0) * deriv coneRise (v 0) ≠ 0 :=
      mul_ne_zero hne (deriv_coneRise_pos_of_ne_zero hne).ne'
    positivity
  · positivity

/-- The derivative of the equations of the circle is surjective on it. -/
theorem surjective_fderiv_strandEquation (v : Fin 3 → ℝ) (h : strandEquation v = 0) :
    Function.Surjective (fderiv ℝ strandEquation v) := by
  intro y
  obtain ⟨h0, h1⟩ := (strandEquation_eq_zero_iff v).1 h
  refine ⟨![y 0 * v 0 / 2, y 1 * v 1 / 2, y 1 * v 2 / 2], ?_⟩
  rw [fderiv_strandEquation]
  funext p
  fin_cases p
  · show 2 * v 0 * (y 0 * v 0 / 2) = y 0
    linear_combination y 0 * h0
  · show 2 * v 1 * (y 1 * v 1 / 2) + 2 * v 2 * (y 1 * v 2 / 2) = y 1
    linear_combination y 1 * h1

/-- The derivative of the equations of the cut sphere is surjective on it. -/
theorem surjective_fderiv_beadEquation (v : Fin 6 → ℝ) (h : beadEquation v = 0) :
    Function.Surjective (fderiv ℝ beadEquation v) := by
  intro y
  obtain ⟨h1, h2, -, -⟩ := (beadEquation_eq_zero_iff v).1 h
  have hD := bead_regular h
  set p := coneRise (v 0) * deriv coneRise (v 0) with hp
  refine ⟨![y 3 * p / (2 * (v 5 ^ 2 + p ^ 2)), y 0 * v 1 / 2, y 1 * v 2 / 2, y 1 * v 3 / 2, y 2,
    y 3 * v 5 / (2 * (v 5 ^ 2 + p ^ 2))], ?_⟩
  rw [fderiv_beadEquation]
  funext q
  fin_cases q
  · show 2 * v 1 * (y 0 * v 1 / 2) = y 0
    linear_combination y 0 * h1
  · show 2 * v 2 * (y 1 * v 2 / 2) + 2 * v 3 * (y 1 * v 3 / 2) = y 1
    linear_combination y 1 * h2
  · rfl
  · show 2 * coneRise (v 0) * deriv coneRise (v 0) * (y 3 * p / (2 * (v 5 ^ 2 + p ^ 2))) +
      2 * v 5 * (y 3 * v 5 / (2 * (v 5 ^ 2 + p ^ 2))) = y 3
    rw [mul_assoc 2 (coneRise (v 0)), ← hp]
    field_simp
    ring

/-- The derivative of the equations of the two points is surjective on them. -/
theorem surjective_fderiv_polesEquation (v : Fin 6 → ℝ) (h : polesEquation v = 0) :
    Function.Surjective (fderiv ℝ polesEquation v) := by
  intro y
  obtain ⟨-, -, -, -, -, h5⟩ := (polesEquation_eq_zero_iff v).1 h
  refine ⟨![y 0, y 1, y 2, y 3, y 4, y 5 * v 5 / 2], ?_⟩
  rw [fderiv_polesEquation]
  funext p
  fin_cases p
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · show 2 * v 5 * (y 5 * v 5 / 2) = y 5
    linear_combination y 5 * h5

/-- The circle is bounded. -/
theorem isBounded_strandEquation : Bornology.IsBounded (strandEquation ⁻¹' {0}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun v hv => ?_
  obtain ⟨h0, h1⟩ := (strandEquation_eq_zero_iff v).1 hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  fin_cases p
  · exact h0.le
  · show v 1 ^ 2 ≤ 1
    nlinarith [sq_nonneg (v 2)]
  · show v 2 ^ 2 ≤ 1
    nlinarith [sq_nonneg (v 1)]

/-- The cut sphere is bounded. -/
theorem isBounded_beadEquation : Bornology.IsBounded (beadEquation ⁻¹' {0}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 6 → ℝ)) (r := 2)).subset fun v hv => ?_
  obtain ⟨h1, h2, h4, h5⟩ := (beadEquation_eq_zero_iff v).1 hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
  have h0 : |v 0| ≤ 2 := by
    have hs : coneRise (v 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 5)]
    by_contra hlt
    rcases lt_abs.1 (not_le.1 hlt) with h | h
    · rw [coneRise_of_le (by linarith)] at hs
      nlinarith
    · rw [← neg_sq, ← coneRise_neg, coneRise_of_le (by linarith)] at hs
      nlinarith
  have hle : ∀ x : ℝ, x ^ 2 ≤ 1 → |x| ≤ 2 := fun x hx => by
    have := (sq_le_one_iff_abs_le_one x).1 hx
    linarith
  intro p
  fin_cases p
  · exact h0
  · exact hle _ h1.le
  · exact hle _ (show v 2 ^ 2 ≤ 1 by nlinarith [sq_nonneg (v 3)])
  · exact hle _ (show v 3 ^ 2 ≤ 1 by nlinarith [sq_nonneg (v 2)])
  · simp [h4]
  · exact hle _ (show v 5 ^ 2 ≤ 1 by nlinarith [sq_nonneg (coneRise (v 0))])

/-- The two points are bounded. -/
theorem isBounded_polesEquation : Bornology.IsBounded (polesEquation ⁻¹' {0}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 6 → ℝ)) (r := 1)).subset fun v hv => ?_
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (polesEquation_eq_zero_iff v).1 hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  fin_cases p
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · exact h5.le

/-! ### The frames -/

/-- The frame of the circle: a vector of the plane plus the radial component times the outward
normal, followed by the component along the strand. -/
noncomputable def strandFrame (v : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := !₂[u.1 1 + u.2 1 * v 1, u.1 2 + u.2 1 * v 2, u.2 2]
  map_add' u w := by
    ext d
    fin_cases d <;> simp <;> ring
  map_smul' a u := by
    ext d
    fin_cases d <;> simp <;> ring

/-- The frame of the cut sphere: with `(coneRise r, x)` on the unit circle, the vector of the
plane of the circle, plus the components along `r` and `x` of the vector and of the radial one. -/
noncomputable def beadFrame (v : Fin 6 → ℝ) :
    (Fin 6 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := !₂[u.1 2 + (u.1 0 + coneRise (v 0) * u.2 2) * v 2,
    u.1 3 + (u.1 0 + coneRise (v 0) * u.2 2) * v 3, u.1 5 + v 5 * u.2 2]
  map_add' u w := by
    ext d
    fin_cases d <;> simp <;> ring
  map_smul' a u := by
    ext d
    fin_cases d <;> simp <;> ring

/-- The frame of the two points: the radial component, with the sign of the end. -/
noncomputable def polesFrame (v : Fin 6 → ℝ) :
    (Fin 6 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := !₂[v 5 * u.2 2]
  map_add' u w := by
    ext d
    fin_cases d
    simp [mul_add]
  map_smul' a u := by
    ext d
    fin_cases d
    simp [mul_left_comm]

/-- The frame of the circle is continuous. -/
theorem continuous_strandFrame :
    Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) => strandFrame q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  fin_cases d
  · show Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) =>
      q.2.1 1 + q.2.2 1 * q.1 1
    fun_prop
  · show Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) =>
      q.2.1 2 + q.2.2 1 * q.1 2
    fun_prop
  · show Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) => q.2.2 2
    fun_prop

/-- The frame of the cut sphere is continuous. -/
theorem continuous_beadFrame :
    Continuous fun q : (Fin 6 → ℝ) × ((Fin 6 → ℝ) × (Fin 3 → ℝ)) => beadFrame q.1 q.2 := by
  have hc : Continuous coneRise := contDiff_coneRise.continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  fin_cases d
  · show Continuous fun q : (Fin 6 → ℝ) × ((Fin 6 → ℝ) × (Fin 3 → ℝ)) =>
      q.2.1 2 + (q.2.1 0 + coneRise (q.1 0) * q.2.2 2) * q.1 2
    fun_prop
  · show Continuous fun q : (Fin 6 → ℝ) × ((Fin 6 → ℝ) × (Fin 3 → ℝ)) =>
      q.2.1 3 + (q.2.1 0 + coneRise (q.1 0) * q.2.2 2) * q.1 3
    fun_prop
  · show Continuous fun q : (Fin 6 → ℝ) × ((Fin 6 → ℝ) × (Fin 3 → ℝ)) =>
      q.2.1 5 + q.1 5 * q.2.2 2
    fun_prop

/-- The frame of the two points is continuous. -/
theorem continuous_polesFrame :
    Continuous fun q : (Fin 6 → ℝ) × ((Fin 6 → ℝ) × (Fin 3 → ℝ)) => polesFrame q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  fin_cases d
  show Continuous fun q : (Fin 6 → ℝ) × ((Fin 6 → ℝ) × (Fin 3 → ℝ)) => q.1 5 * q.2.2 2
  fun_prop

/-- The frame of the circle is injective on its tangent spaces. -/
theorem strandFrame_injective {v : Fin 3 → ℝ} (hv : strandEquation v = 0)
    {u : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hu : fderiv ℝ strandEquation v u.1 = 0)
    (hu0 : u.2 0 = 0) (h : strandFrame v u = 0) : u = 0 := by
  rw [fderiv_strandEquation] at hu
  obtain ⟨h0, h1⟩ := (strandEquation_eq_zero_iff v).1 hv
  have e0 : 2 * v 0 * u.1 0 = 0 := congrFun hu 0
  have e1 : 2 * v 1 * u.1 1 + 2 * v 2 * u.1 2 = 0 := congrFun hu 1
  have f0 : u.1 1 + u.2 1 * v 1 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have f1 : u.1 2 + u.2 1 * v 2 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have f2 : u.2 2 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have ht : u.2 1 = 0 := by
    linear_combination v 1 * f0 + v 2 * f1 - e1 / 2 - u.2 1 * h1
  refine Prod.ext (funext fun p => ?_) (funext fun d => ?_)
  · fin_cases p
    · show u.1 0 = 0
      linear_combination v 0 / 2 * e0 - u.1 0 * h0
    · show u.1 1 = 0
      linear_combination f0 - v 1 * ht
    · show u.1 2 = 0
      linear_combination f1 - v 2 * ht
  · fin_cases d
    · exact hu0
    · exact ht
    · exact f2

/-- The frame of the cut sphere is injective on its tangent spaces. -/
theorem beadFrame_injective {v : Fin 6 → ℝ} (hv : beadEquation v = 0)
    {u : (Fin 6 → ℝ) × (Fin 3 → ℝ)} (hu : fderiv ℝ beadEquation v u.1 = 0)
    (hu0 : u.2 0 = 0) (hu1 : u.2 1 = 0) (h : beadFrame v u = 0) : u = 0 := by
  rw [fderiv_beadEquation] at hu
  obtain ⟨h1, h2, -, h5⟩ := (beadEquation_eq_zero_iff v).1 hv
  have e0 : 2 * v 1 * u.1 1 = 0 := congrFun hu 0
  have e1 : 2 * v 2 * u.1 2 + 2 * v 3 * u.1 3 = 0 := congrFun hu 1
  have e2 : u.1 4 = 0 := congrFun hu 2
  have e3 : 2 * coneRise (v 0) * deriv coneRise (v 0) * u.1 0 + 2 * v 5 * u.1 5 = 0 :=
    congrFun hu 3
  have f0 : u.1 2 + (u.1 0 + coneRise (v 0) * u.2 2) * v 2 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have f1 : u.1 3 + (u.1 0 + coneRise (v 0) * u.2 2) * v 3 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have f2 : u.1 5 + v 5 * u.2 2 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have g0 : u.1 0 + coneRise (v 0) * u.2 2 = 0 := by
    linear_combination v 2 * f0 + v 3 * f1 - e1 / 2 - (u.1 0 + coneRise (v 0) * u.2 2) * h2
  have hD : 0 < v 5 ^ 2 + coneRise (v 0) ^ 2 * deriv coneRise (v 0) := by
    rcases eq_or_ne (coneRise (v 0)) 0 with h0 | h0
    · rw [h0] at h5 ⊢
      linarith
    · have := mul_pos (pow_pos (abs_pos.2 h0) 2) (deriv_coneRise_pos_of_ne_zero h0)
      rw [sq_abs] at this
      linarith [sq_nonneg (v 5)]
  have ht : u.2 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : (v 5 ^ 2 + coneRise (v 0) ^ 2 * deriv coneRise (v 0)) *
      u.2 2 = 0)).resolve_left hD.ne'
    linear_combination v 5 * f2 + coneRise (v 0) * deriv coneRise (v 0) * g0 - e3 / 2
  refine Prod.ext (funext fun d => ?_) (funext fun d => ?_)
  · fin_cases d
    · show u.1 0 = 0
      linear_combination g0 - coneRise (v 0) * ht
    · show u.1 1 = 0
      linear_combination v 1 / 2 * e0 - u.1 1 * h1
    · show u.1 2 = 0
      linear_combination f0 - v 2 * g0
    · show u.1 3 = 0
      linear_combination f1 - v 3 * g0
    · exact e2
    · show u.1 5 = 0
      linear_combination f2 - v 5 * ht
  · fin_cases d
    · exact hu0
    · exact hu1
    · exact ht

/-- The frame of the two points is injective on their tangent spaces. -/
theorem polesFrame_injective {v : Fin 6 → ℝ} (hv : polesEquation v = 0)
    {u : (Fin 6 → ℝ) × (Fin 3 → ℝ)} (hu : fderiv ℝ polesEquation v u.1 = 0)
    (hu0 : u.2 0 = 0) (hu1 : u.2 1 = 0) (h : polesFrame v u = 0) : u = 0 := by
  rw [fderiv_polesEquation] at hu
  obtain ⟨-, -, -, -, -, h5⟩ := (polesEquation_eq_zero_iff v).1 hv
  have e5 : 2 * v 5 * u.1 5 = 0 := congrFun hu 5
  have f : v 5 * u.2 2 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h
  refine Prod.ext (funext fun d => ?_) (funext fun d => ?_)
  · fin_cases d
    · exact congrFun hu 0
    · exact congrFun hu 1
    · exact congrFun hu 2
    · exact congrFun hu 3
    · exact congrFun hu 4
    · show u.1 5 = 0
      linear_combination v 5 / 2 * e5 - u.1 5 * h5
  · fin_cases d
    · exact hu0
    · exact hu1
    · show u.2 2 = 0
      linear_combination v 5 * f - u.2 2 * h5

/-! ### The strata of the links -/

/-- The circle, as link of a strand. -/
noncomputable def strandCircle : Set (StratumGraph 3 0 PUnit 0) :=
  loopedLevelGraph 1 (linkIntervals 3 1) strandEquation 1 (fun _ => PUnit.unit) strandFrame

/-- The regular part of the link of a bead: the cut sphere. -/
noncomputable def beadSphere : Set (StratumGraph 3 0 PUnit 0) :=
  loopedLevelGraph 2 (linkIntervals 3 2) beadEquation 2 (fun _ => PUnit.unit) beadFrame

/-- The singular points of the link of a bead on strands with the labels `a` before it and `b`
behind it. -/
noncomputable def beadPoles {V : Type} (a b : V) : Set (StratumGraph 3 2 V 0) :=
  loopedLevelGraph 2 (linkIntervals 3 2) polesEquation 0 (fun v => if v 5 < 0 then a else b)
    polesFrame

/-- The circle is a stratum with a wall. -/
theorem isStratum_strandCircle :
    IsStratum 1 (linkIntervals 3 1) fun _ : Fin 1 => strandCircle :=
  isStratum_loopedLevelGraph 1 contDiff_strandEquation surjective_fderiv_strandEquation
    isBounded_strandEquation (halfFreeBelow_linkIntervals 1) rfl
    (fun v hv p hp => by
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      obtain ⟨h0, h1⟩ := (strandEquation_eq_zero_iff v).1 hv
      exact (strandEquation_eq_zero_iff _).2 ⟨by simpa using h0, by simpa using h1⟩)
    (fun _ _ => .of_forall fun _ => rfl) continuous_strandFrame
    fun _ hv _ h1 h2 h3 => strandFrame_injective hv h1 (h2 0 Nat.zero_lt_one) h3

/-- The cut sphere is a stratum with two walls. -/
theorem isStratum_beadSphere :
    IsStratum 2 (linkIntervals 3 2) fun _ : Fin 1 => beadSphere :=
  isStratum_loopedLevelGraph 2 contDiff_beadEquation surjective_fderiv_beadEquation
    isBounded_beadEquation (halfFreeBelow_linkIntervals 2) rfl
    (fun v hv p hp => by
      obtain ⟨h1, h2, h4, h5⟩ := (beadEquation_eq_zero_iff v).1 hv
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact (beadEquation_eq_zero_iff _).2 ⟨by simpa using h1, by simpa using h2,
          by simpa using h4, by simpa [coneRise_neg] using h5⟩
      · exact (beadEquation_eq_zero_iff _).2 ⟨by simpa using h1, by simpa using h2,
          by simpa using h4, by simpa using h5⟩)
    (fun _ _ => .of_forall fun _ => rfl) continuous_beadFrame
    fun _ hv _ h1 h2 h3 => beadFrame_injective hv h1 (h2 0 (by decide)) (h2 1 (by decide)) h3

/-- The two points are a stratum without corners. -/
theorem isStratum_beadPoles {V : Type} (a b : V) :
    IsStratum 0 (linkIntervals 3 2) fun _ : Fin 1 => beadPoles a b :=
  isStratum_loopedLevelGraph 2 contDiff_polesEquation surjective_fderiv_polesEquation
    isBounded_polesEquation (halfFreeBelow_linkIntervals 2) rfl
    (fun _ _ p hp => absurd hp (Nat.not_lt_zero _))
    (fun v hv => by
      obtain ⟨-, -, -, -, -, h5⟩ := (polesEquation_eq_zero_iff v).1 hv
      have hc : Filter.Tendsto (fun v' : Fin 6 → ℝ => v' 5) (𝓝[polesEquation ⁻¹' {0}] v)
          (𝓝 (v 5)) := (continuous_apply 5).continuousAt.mono_left inf_le_left
      rcases lt_or_ge (v 5) 0 with h | h
      · filter_upwards [hc.eventually (gt_mem_nhds h)] with v' hv'
        rw [if_pos h, if_pos hv']
      · have h' : 0 < v 5 := lt_of_le_of_ne h fun h0 => by simp [← h0] at h5
        filter_upwards [hc.eventually (lt_mem_nhds h')] with v' hv'
        rw [if_neg h'.not_gt, if_neg hv'.not_gt])
    continuous_polesFrame
    fun _ hv _ h1 h2 h3 => polesFrame_injective hv h1 (h2 0 (by decide)) (h2 1 (by decide)) h3

/-! ### The datum -/

section Datum

variable {V E : Type} (s t : E → V)

/-- The labels of the strata: one of the regular points, none of walls, the strands and the
beads. -/
def strandLabel (V E : Type) : ℕ → Type
  | 0 => PUnit
  | 1 => PEmpty
  | 2 => V
  | _ => E

/-- The strata of the links: of a strand the circle, of a bead the cut sphere and the two points
in which the strand meets it. -/
noncomputable def strandStrata :
    ∀ (i : ℕ) (_ : strandLabel V E (i + 1)) (j : ℕ),
      Set (StratumGraph 3 j (strandLabel V E j) 0)
  | 1, _, 0 => strandCircle
  | 2, _, 0 => beadSphere
  | 2, e, 2 => beadPoles (s e) (t e)
  | _, _, _ => ∅

/-- The shape with strands and beads. -/
noncomputable def strandShape : SingularityShape 3 3 :=
  ⟨fun j => strandLabel V E j, fun i x j => strandStrata s t i x j⟩

/-- The coordinates of the link of a strand among those of the link of a bead. -/
theorem linkEmb_extendZero (w : Fin 3 → ℝ) :
    linkEmb 2 1 (extendZero 3 w) = extendZero 6 ![0, w 0, w 1, w 2, 0, 0] := by
  have h0 : linkCoord 2 1 0 = 1 := rfl
  have h1 : linkCoord 2 1 1 = 2 := rfl
  have h2 : linkCoord 2 1 2 = 3 := rfl
  funext p
  by_cases hp : ∃ q, linkCoord 2 1 q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [linkEmb_apply_linkCoord one_le_two]
    match q with
    | 0 => rw [h0]; simp [extendZero]
    | 1 => rw [h1]; simp [extendZero]
    | 2 => rw [h2]; simp [extendZero]
    | q + 3 =>
      have h3 : ∀ q' < 3, linkCoord 2 1 (q + 3) ≠ linkCoord 2 1 q' := fun q' hq' h => by
        have := linkCoord_injective one_le_two h
        omega
      have e0 := h3 0 (by norm_num)
      have e1 := h3 1 (by norm_num)
      have e2 := h3 2 (by norm_num)
      rw [h0] at e0
      rw [h1] at e1
      rw [h2] at e2
      generalize linkCoord 2 1 (q + 3) = m at e0 e1 e2
      match m with
      | 0 => simp [extendZero]
      | 1 => exact absurd rfl e0
      | 2 => exact absurd rfl e1
      | 3 => exact absurd rfl e2
      | 4 => simp [extendZero]
      | 5 => simp [extendZero]
      | m + 6 => simp [extendZero]
  · rw [linkEmb_eq_zero (not_exists.1 hp)]
    match p with
    | 0 => simp [extendZero]
    | 1 => exact absurd ⟨0, h0⟩ hp
    | 2 => exact absurd ⟨1, h1⟩ hp
    | 3 => exact absurd ⟨2, h2⟩ hp
    | 4 => simp [extendZero]
    | 5 => simp [extendZero]
    | p + 6 => simp [extendZero]

/-- A point of the link of a bead near the strand is the sum of a radial one, one of the link of
the strand and one of the strand. -/
theorem single_add_linkEmb_add_pole (a : ℝ) (w : Fin 3 → ℝ) {v : Fin 6 → ℝ}
    (hv : ∀ p : Fin 6, p ≠ 5 → v p = 0) :
    (Pi.single 0 a + linkEmb 2 1 (extendZero 3 w) + extendZero 6 v : ℕ → ℝ) =
      extendZero 6 ![a, w 0, w 1, w 2, 0, v 5] := by
  rw [linkEmb_extendZero]
  funext p
  match p with
  | 0 => simp [extendZero, hv 0 (by decide)]
  | 1 => simp [extendZero, hv 1 (by decide)]
  | 2 => simp [extendZero, hv 2 (by decide)]
  | 3 => simp [extendZero, hv 3 (by decide)]
  | 4 => simp [extendZero, hv 4 (by decide)]
  | 5 => simp [extendZero]
  | p + 6 => simp [extendZero]

/-- A time in the box of the link of a strand. -/
theorem exists_time_strand : ∃ τ : Fin 3 → ℝ, τ 0 = 1 / 2 ∧
    ((τ, ExtSimplex.vertex 0) : (Fin 3 → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals 3 1) := by
  refine ⟨![1 / 2, 7 / 8, 1 / 2], rfl, fun d => ?_⟩
  fin_cases d
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- Near the two points the cut sphere is exactly the cone on the links of the strand. -/
theorem mem_beadSphere_iff_coneGraph (e : E)
    (z : ((strandShape s t).truncate 2 (Nat.le_succ 2)).Graph 0 0) (hz : z.1.1.1 0 < 1) :
    z ∈ beadSphere ↔
      z ∈ ((strandShape s t).truncate 2 (Nat.le_succ 2)).coneGraph 1 0
        (beadPoles (s e) (t e)) := by
  constructor
  · rintro ⟨x, hx, hpos, u, hu, hu0, rfl⟩
    obtain ⟨h1, h2, h4, h5⟩ := (beadEquation_eq_zero_iff x.1).1 hx.2.1
    have hz' : x.1 0 < 1 := hz
    have h0 : 0 ≤ x.1 0 := hpos 0 (by decide)
    have hs : coneRise (x.1 0) = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, hz'.le⟩)
    have hx1 : x.1 1 = 1 :=
      (pow_eq_one_iff_of_nonneg (hpos 1 (by decide)) two_ne_zero).1 h1
    have hx5 : x.1 5 ^ 2 = 1 := by rwa [hs, zero_pow two_ne_zero, zero_add] at h5
    have hx50 : x.1 5 ≠ 0 := fun h => by simp [h] at hx5
    rw [fderiv_beadEquation, hs] at hu
    have e0 : 2 * x.1 1 * u.1 1 = 0 := congrFun hu 0
    have e1 : 2 * x.1 2 * u.1 2 + 2 * x.1 3 * u.1 3 = 0 := congrFun hu 1
    have e2 : u.1 4 = 0 := congrFun hu 2
    have e3 : u.1 5 = 0 := by simpa [hx50] using congrFun hu 3
    obtain ⟨τ, hτ, hbox⟩ := exists_time_strand
    let y : Fin 6 → ℝ := ![0, 0, 0, 0, 0, x.1 5]
    let c : V := if y 5 < 0 then s e else t e
    refine ⟨((((extendZero 6 y, x.2), (extendZero 6 0, u.2)),
        ⟨WithTopology.toTopology ⊥ c, polesFrame y (0, u.2)⟩) : StratumGraph 3 2 V 0),
      ⟨(y, x.2), ⟨hx.1, (polesEquation_eq_zero_iff y).2 ⟨rfl, rfl, rfl, rfl, rfl, hx5⟩, hx.2.2⟩,
        fun p hp => absurd hp (Nat.not_lt_zero _), (0, u.2), map_zero _, hu0, rfl⟩,
      ((((extendZero 3 ![x.1 1, x.1 2, x.1 3], (τ, ExtSimplex.vertex 0)),
        (extendZero 3 ![u.1 1, u.1 2, u.1 3], linkDirection 3 1 (u.1 0) (polesFrame y (0, u.2)))),
        ⟨WithTopology.toTopology ⊥ PUnit.unit, strandFrame ![x.1 1, x.1 2, x.1 3]
          (![u.1 1, u.1 2, u.1 3], linkDirection 3 1 (u.1 0) (polesFrame y (0, u.2)))⟩) :
        StratumGraph 3 0 PUnit 0),
      ⟨(![x.1 1, x.1 2, x.1 3], (τ, ExtSimplex.vertex 0)),
        ⟨hbox, (strandEquation_eq_zero_iff _).2 ⟨h1, h2⟩, fun d hd => ?_⟩, fun p hp => ?_,
        (![u.1 1, u.1 2, u.1 3], linkDirection 3 1 (u.1 0) (polesFrame y (0, u.2))), ?_,
        fun d hd => ?_, rfl⟩,
      x.1 0, u.1 0, h0, ?_, ?_, rfl, ?_⟩
    · obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
      exact hτ
    · obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      exact hpos 1 (by decide)
    · rw [fderiv_strandEquation]
      funext p
      fin_cases p
      · exact e0
      · exact e1
    · obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
      rfl
    · refine Prod.ext (Eq.trans (congrArg (extendZero 6) (funext fun p => ?_))
        (single_add_linkEmb_add_pole (x.1 0) ![x.1 1, x.1 2, x.1 3] (v := y) fun p hp => by
          fin_cases p <;> first | rfl | exact absurd rfl hp).symm) rfl
      fin_cases p <;> first | rfl | exact h4
    · refine Prod.ext (Eq.trans (congrArg (extendZero 6) (funext fun p => ?_))
        (single_add_linkEmb_add_pole (u.1 0) ![u.1 1, u.1 2, u.1 3] (v := 0) fun _ _ =>
          rfl).symm) rfl
      fin_cases p <;> first | rfl | exact e2 | exact e3
    · refine TotalSpace.ext rfl (heq_of_eq ?_)
      ext d
      fin_cases d
      · show u.1 2 + (u.1 0 + coneRise (x.1 0) * u.2 2) * x.1 2 = u.1 2 + u.1 0 * x.1 2
        rw [hs, zero_mul, add_zero]
      · show u.1 3 + (u.1 0 + coneRise (x.1 0) * u.2 2) * x.1 3 = u.1 3 + u.1 0 * x.1 3
        rw [hs, zero_mul, add_zero]
      · show u.1 5 + x.1 5 * u.2 2 = x.1 5 * u.2 2
        rw [e3, zero_add]
  · rintro ⟨zS, ⟨x, hx, -, u, hu, hu0, rfl⟩, zE, ⟨y, hy, hpos, w, hw, hw0, rfl⟩, a, b, ha, h1, h2,
      h3, h4⟩
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := (polesEquation_eq_zero_iff x.1).1 hx.2.1
    obtain ⟨q0, q1⟩ := (strandEquation_eq_zero_iff y.1).1 hy.2.1
    have hp5 : x.1 5 ≠ 0 := fun h => by simp [h] at p5
    rw [fderiv_polesEquation] at hu
    rw [fderiv_strandEquation] at hw
    have e5 : u.1 5 = 0 := by simpa [hp5] using congrFun hu 5
    have hx0 : ∀ p : Fin 6, p ≠ 5 → x.1 p = 0 := fun p hp => by
      fin_cases p <;> first | assumption | exact absurd rfl hp
    have hu0' : ∀ p : Fin 6, p ≠ 5 → u.1 p = 0 := fun p hp => by
      fin_cases p
      · exact congrFun hu 0
      · exact congrFun hu 1
      · exact congrFun hu 2
      · exact congrFun hu 3
      · exact congrFun hu 4
      · exact absurd rfl hp
    have hz1 : z.1.1.1 = extendZero 6 ![a, y.1 0, y.1 1, y.1 2, 0, x.1 5] :=
      (congrArg Prod.fst h1).trans (single_add_linkEmb_add_pole a y.1 hx0)
    have hz2 : z.1.2.1 = extendZero 6 ![b, w.1 0, w.1 1, w.1 2, 0, u.1 5] :=
      (congrArg Prod.fst h2).trans (single_add_linkEmb_add_pole b w.1 hu0')
    have ha1 : a < 1 := by
      rw [hz1] at hz
      simpa [extendZero] using hz
    have hs : coneRise a = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, ha1.le⟩)
    refine ⟨(![a, y.1 0, y.1 1, y.1 2, 0, x.1 5], x.2), ⟨hx.1, ?_, hx.2.2⟩, fun p hp => ?_,
      (![b, w.1 0, w.1 1, w.1 2, 0, u.1 5], u.2), ?_, hu0, ?_⟩
    · exact (beadEquation_eq_zero_iff _).2 ⟨q0, q1, rfl, by simp [hs, p5]⟩
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact ha
      · exact hpos 0 Nat.zero_lt_one
    · rw [fderiv_beadEquation]
      funext p
      fin_cases p
      · exact congrFun hw 0
      · exact congrFun hw 1
      · rfl
      · simp [hs, e5]
    · refine Prod.ext (Prod.ext (Prod.ext hz1 (congrArg (fun y : TotalInf 3 0 => y.2) h1 :))
        (Prod.ext hz2 (congrArg (fun y : (ℕ → ℝ) × (Fin 3 → ℝ) => y.2) h2 :))) ?_
      rw [h4]
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      have w1 : w.2 1 = b := congrFun h3 1
      have w2 : w.2 2 = x.1 5 * u.2 2 := congrFun h3 2
      ext d
      fin_cases d
      · show w.1 1 + w.2 1 * y.1 1 = w.1 1 + (b + coneRise a * u.2 2) * y.1 1
        rw [w1, hs, zero_mul, add_zero]
      · show w.1 2 + w.2 1 * y.1 2 = w.1 2 + (b + coneRise a * u.2 2) * y.1 2
        rw [w1, hs, zero_mul, add_zero]
      · show w.2 2 = u.1 5 + x.1 5 * u.2 2
        rw [w2, e5, zero_add]

/-- The circle has radial coordinate `1`. -/
theorem strandCircle_radial {z : StratumGraph 3 0 PUnit 0} (hz : z ∈ strandCircle) :
    z.1.1.1 0 = 1 := by
  obtain ⟨x, hx, hpos, u, -, -, rfl⟩ := hz
  exact (pow_eq_one_iff_of_nonneg (hpos 0 Nat.zero_lt_one) two_ne_zero).1
    ((strandEquation_eq_zero_iff x.1).1 hx.2.1).1

/-- The cut sphere has radial coordinate `1` in codimension one. -/
theorem beadSphere_radial {z : StratumGraph 3 0 PUnit 0} (hz : z ∈ beadSphere) :
    z.1.1.1 1 = 1 := by
  obtain ⟨x, hx, hpos, u, -, -, rfl⟩ := hz
  exact (pow_eq_one_iff_of_nonneg (hpos 1 (by decide)) two_ne_zero).1
    ((beadEquation_eq_zero_iff x.1).1 hx.2.1).1

/-- The two points and their vectors use the coordinate of the height alone. -/
theorem beadPoles_coordinates {a b : V} {z : StratumGraph 3 2 V 0} (hz : z ∈ beadPoles a b) {p : ℕ}
    (hp : p ≠ 5) : z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨x, hx, -, u, hu, -, rfl⟩ := hz
  obtain ⟨p0, p1, p2, p3, p4, -⟩ := (polesEquation_eq_zero_iff x.1).1 hx.2.1
  rw [fderiv_polesEquation] at hu
  show extendZero 6 x.1 p = 0 ∧ extendZero 6 u.1 p = 0
  match p with
  | 0 => exact ⟨p0, congrFun hu 0⟩
  | 1 => exact ⟨p1, congrFun hu 1⟩
  | 2 => exact ⟨p2, congrFun hu 2⟩
  | 3 => exact ⟨p3, congrFun hu 3⟩
  | 4 => exact ⟨p4, congrFun hu 4⟩
  | 5 => exact absurd rfl hp
  | p + 6 => exact ⟨rfl, rfl⟩

/-- The circle and the sphere with two singular points are links. -/
theorem isLink_strandShape (i : Fin 3) (x : (strandShape s t).Label i.succ) :
    (strandShape s t).IsLink i x := by
  match i, x with
  | 0, x => exact x.elim
  | 1, v =>
    refine ⟨⟨fun j => ?_, fun j β z hz p hp => ?_, fun i j β => ?_⟩, fun j z hz => ?_⟩
    · match j with
      | 0 => exact isStratum_strandCircle
      | 1 => exact isStratum_empty _
    · match j with
      | 0 => exact absurd ((lt_or_ge p 1).imp id fun h => ⟨h, one_dvd _⟩) hp
      | 1 => exact hz.elim
    · obtain rfl : i = (0 : Fin 1) := Fin.eq_zero (i : Fin 1)
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z hz => iff_of_false ?_ ?_⟩
      · exact fun h => hz.ne (strandCircle_radial h)
      · rintro ⟨zS, hS, -⟩
        exact hS
    · match j with
      | 0 => exact loopedLevelGraph_translate 1 (show z ∈ strandCircle from hz)
      | 1 => exact hz.elim
  | 2, e =>
    refine ⟨⟨fun j => ?_, fun j β z hz p hp => ?_, fun i j β => ?_⟩, fun j z hz => ?_⟩
    · match j with
      | 0 => exact isStratum_beadSphere
      | 1 => exact isStratum_empty _
      | 2 => exact isStratum_beadPoles _ _
    · match j with
      | 0 => exact absurd ((lt_or_ge p 2).imp id fun h => ⟨h, one_dvd _⟩) hp
      | 1 => exact hz.elim
      | 2 =>
        refine beadPoles_coordinates hz fun h => hp ?_
        subst h
        exact Or.inr ⟨by norm_num, by norm_num⟩
    · match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
          fun z hz => iff_of_false ?_ ?_⟩
        · exact fun h => hz.ne (beadSphere_radial h)
        · rintro ⟨zS, hS, -⟩
          exact hS
      | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
          mem_beadSphere_iff_coneGraph s t e⟩
      | ⟨1, _⟩, ⟨1, _⟩ =>
        refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
          fun z hz => iff_of_false id ?_⟩
        rintro ⟨zS, -, zE, hE, -⟩
        exact hE
    · match j with
      | 0 => exact loopedLevelGraph_translate 2 (show z ∈ beadSphere from hz)
      | 1 => exact hz.elim
      | 2 => exact loopedLevelGraph_translate 2 (show z ∈ beadPoles (s e) (t e) from hz)

/-- The framed singularity datum of length three in dimension three whose manifolds are framed
three-manifolds with strands labelled in `V` and beads on them labelled in `E`.  A strand has the
label `s e` before the bead `e` and `t e` behind it, and there are no walls.  The link of a strand
is the circle framed as the boundary of the flat disc, and that of a bead the sphere framed as the
boundary of the ball, with its two points on the strand. -/
noncomputable def strandDatum : SingularityDatum 3 3 where
  length_le := le_rfl
  Label := (strandShape s t).Label
  link := (strandShape s t).link
  isLink := isLink_strandShape s t

/-- The link of a strand: over the times at the height `1/2` of the first direction the points
`(1, e)`, `e` on the unit circle, with the frame `(w + b e, c)` of the vector with the tangential
component `w`, the radial one `b` and the component `c` along the strand. -/
theorem mem_strandDatum_strand (v : V) (z : StratumGraph 3 0 PUnit 0) :
    z ∈ (strandDatum s t).link 1 v 0 ↔
      z.1.1.2 ∈ boxFamily (linkIntervals 3 1) ∧ z.1.1.2.1 0 = 1 / 2 ∧
      ∃ e w : Fin 2 → ℝ, ∃ b c : ℝ, e 0 ^ 2 + e 1 ^ 2 = 1 ∧ e 0 * w 0 + e 1 * w 1 = 0 ∧
        z.1.1.1 = extendZero 3 ![1, e 0, e 1] ∧
        z.1.2 = (extendZero 3 ![0, w 0, w 1], ![0, b, c]) ∧
        z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit, !₂[w 0 + b * e 0, w 1 + b * e 1, c]⟩ := by
  constructor
  · rintro ⟨x, hx, hpos, u, hu, hu0, rfl⟩
    obtain ⟨h0, h1⟩ := (strandEquation_eq_zero_iff x.1).1 hx.2.1
    have hx0 := (pow_eq_one_iff_of_nonneg (hpos 0 Nat.zero_lt_one) two_ne_zero).1 h0
    rw [fderiv_strandEquation] at hu
    have e0 : 2 * x.1 0 * u.1 0 = 0 := congrFun hu 0
    have e1 : 2 * x.1 1 * u.1 1 + 2 * x.1 2 * u.1 2 = 0 := congrFun hu 1
    refine ⟨hx.1, hx.2.2 0 Nat.zero_lt_one, ![x.1 1, x.1 2], ![u.1 1, u.1 2], u.2 1, u.2 2, h1,
      ?_, congrArg (extendZero 3) (funext fun p => ?_), Prod.ext
        (congrArg (extendZero 3) (funext fun p => ?_)) (funext fun p => ?_), rfl⟩
    · show x.1 1 * u.1 1 + x.1 2 * u.1 2 = 0
      linear_combination e1 / 2
    · fin_cases p <;> first | rfl | exact hx0
    · fin_cases p
      · show u.1 0 = 0
        linear_combination x.1 0 / 2 * e0 - u.1 0 * h0
      · rfl
      · rfl
    · fin_cases p
      · exact hu0 0 Nat.zero_lt_one
      · rfl
      · rfl
  · rintro ⟨hbox, ht, e, w, b, c, he, hw, h1, h2, h3⟩
    refine ⟨(![1, e 0, e 1], z.1.1.2), ⟨hbox, (strandEquation_eq_zero_iff _).2
      ⟨one_pow 2, he⟩, fun d hd => ?_⟩, fun p hp => ?_, (![0, w 0, w 1], ![0, b, c]), ?_,
      fun d hd => ?_, Prod.ext (Prod.ext (Prod.ext h1 rfl) h2) h3⟩
    · obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
      exact ht
    · obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      exact zero_le_one
    · rw [fderiv_strandEquation]
      funext p
      fin_cases p
      · simp
      · show 2 * e 0 * w 0 + 2 * e 1 * w 1 = 0
        linear_combination 2 * hw
    · obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
      rfl

/-- The regular part of the link of a bead: over the times at the height `1/2` of the first two
directions the points `(r, 1, e, 0, x)`, `e` on the unit circle and `(coneRise r, x)` on it too,
with the frame `(w + (r' + coneRise r c) e, x' + x c)` of the vector with the components `r'`, `w`
and `x'` and the radial one `c`. -/
theorem mem_strandDatum_bead (a : E) (z : StratumGraph 3 0 PUnit 0) :
    z ∈ (strandDatum s t).link 2 a 0 ↔
      z.1.1.2 ∈ boxFamily (linkIntervals 3 2) ∧ z.1.1.2.1 0 = 1 / 2 ∧ z.1.1.2.1 1 = 1 / 2 ∧
      ∃ e w : Fin 2 → ℝ, ∃ r x r' x' c : ℝ, e 0 ^ 2 + e 1 ^ 2 = 1 ∧ e 0 * w 0 + e 1 * w 1 = 0 ∧
        0 ≤ r ∧ coneRise r ^ 2 + x ^ 2 = 1 ∧ coneRise r * (deriv coneRise r * r') + x * x' = 0 ∧
        z.1.1.1 = extendZero 6 ![r, 1, e 0, e 1, 0, x] ∧
        z.1.2 = (extendZero 6 ![r', 0, w 0, w 1, 0, x'], ![0, 0, c]) ∧
        z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit, !₂[w 0 + (r' + coneRise r * c) * e 0,
          w 1 + (r' + coneRise r * c) * e 1, x' + x * c]⟩ := by
  constructor
  · rintro ⟨x, hx, hpos, u, hu, hu0, rfl⟩
    obtain ⟨h1, h2, h4, h5⟩ := (beadEquation_eq_zero_iff x.1).1 hx.2.1
    have hx1 := (pow_eq_one_iff_of_nonneg (hpos 1 (by decide)) two_ne_zero).1 h1
    rw [fderiv_beadEquation] at hu
    have e0 : 2 * x.1 1 * u.1 1 = 0 := congrFun hu 0
    have e1 : 2 * x.1 2 * u.1 2 + 2 * x.1 3 * u.1 3 = 0 := congrFun hu 1
    have e2 : u.1 4 = 0 := congrFun hu 2
    have e3 : 2 * coneRise (x.1 0) * deriv coneRise (x.1 0) * u.1 0 + 2 * x.1 5 * u.1 5 = 0 :=
      congrFun hu 3
    refine ⟨hx.1, hx.2.2 0 (by decide), hx.2.2 1 (by decide), ![x.1 2, x.1 3], ![u.1 2, u.1 3],
      x.1 0, x.1 5, u.1 0, u.1 5, u.2 2, h2, ?_, hpos 0 (by decide), h5, ?_,
      congrArg (extendZero 6) (funext fun p => ?_), Prod.ext
        (congrArg (extendZero 6) (funext fun p => ?_)) (funext fun p => ?_), rfl⟩
    · show x.1 2 * u.1 2 + x.1 3 * u.1 3 = 0
      linear_combination e1 / 2
    · linear_combination e3 / 2
    · fin_cases p <;> first | rfl | exact hx1 | exact h4
    · fin_cases p
      · rfl
      · show u.1 1 = 0
        linear_combination x.1 1 / 2 * e0 - u.1 1 * h1
      · rfl
      · rfl
      · exact e2
      · rfl
    · fin_cases p
      · exact hu0 0 (by decide)
      · exact hu0 1 (by decide)
      · rfl
  · rintro ⟨hbox, ht0, ht1, e, w, r, x, r', x', c, he, hw, hr, hrx, hd, h1, h2, h3⟩
    refine ⟨(![r, 1, e 0, e 1, 0, x], z.1.1.2), ⟨hbox, (beadEquation_eq_zero_iff _).2
      ⟨one_pow 2, he, rfl, hrx⟩, fun d hd => ?_⟩, fun p hp => ?_,
      (![r', 0, w 0, w 1, 0, x'], ![0, 0, c]), ?_, fun d hd => ?_,
      Prod.ext (Prod.ext (Prod.ext h1 rfl) h2) h3⟩
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · exact ht0
      · exact ht1
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact hr
      · exact zero_le_one
    · rw [fderiv_beadEquation]
      funext p
      fin_cases p
      · simp
      · show 2 * e 0 * w 0 + 2 * e 1 * w 1 = 0
        linear_combination 2 * hw
      · rfl
      · show 2 * coneRise r * deriv coneRise r * r' + 2 * x * x' = 0
        linear_combination 2 * hd
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> rfl

/-- The singular points of the link of a bead: at the height `x = -1` the strand before the bead,
at `x = 1` the one behind it, with the frame `x c` of the vector with the radial component `c`. -/
theorem mem_strandDatum_poles (a : E) (z : StratumGraph 3 2 V 0) :
    z ∈ (strandDatum s t).link 2 a 2 ↔
      z.1.1.2 ∈ boxFamily (linkIntervals 3 2) ∧ z.1.1.2.1 0 = 1 / 2 ∧ z.1.1.2.1 1 = 1 / 2 ∧
      ∃ x c : ℝ, x ^ 2 = 1 ∧ z.1.1.1 = extendZero 6 ![0, 0, 0, 0, 0, x] ∧
        z.1.2 = (0, ![0, 0, c]) ∧
        z.2 = ⟨WithTopology.toTopology ⊥ (if x < 0 then s a else t a), !₂[x * c]⟩ := by
  constructor
  · rintro ⟨x, hx, -, u, hu, hu0, rfl⟩
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := (polesEquation_eq_zero_iff x.1).1 hx.2.1
    rw [fderiv_polesEquation] at hu
    have e5 : 2 * x.1 5 * u.1 5 = 0 := congrFun hu 5
    have hu1 : u.1 = 0 := funext fun p => by
      fin_cases p
      · exact congrFun hu 0
      · exact congrFun hu 1
      · exact congrFun hu 2
      · exact congrFun hu 3
      · exact congrFun hu 4
      · show u.1 5 = 0
        linear_combination x.1 5 / 2 * e5 - u.1 5 * p5
    refine ⟨hx.1, hx.2.2 0 (by decide), hx.2.2 1 (by decide), x.1 5, u.2 2, p5,
      congrArg (extendZero 6) (funext fun p => ?_), Prod.ext ?_ (funext fun p => ?_), rfl⟩
    · fin_cases p <;> first | rfl | assumption
    · show extendZero 6 u.1 = 0
      rw [hu1]
      exact funext fun p => by simp [extendZero]
    · fin_cases p
      · exact hu0 0 (by decide)
      · exact hu0 1 (by decide)
      · rfl
  · rintro ⟨hbox, ht0, ht1, x, c, hx, h1, h2, h3⟩
    refine ⟨(![0, 0, 0, 0, 0, x], z.1.1.2), ⟨hbox, (polesEquation_eq_zero_iff _).2
      ⟨rfl, rfl, rfl, rfl, rfl, hx⟩, fun d hd => ?_⟩, fun p hp => absurd hp (Nat.not_lt_zero _),
      (0, ![0, 0, c]), map_zero _, fun d hd => ?_,
      Prod.ext (Prod.ext (Prod.ext h1 rfl) (h2.trans (Prod.ext (funext fun p => ?_) rfl))) h3⟩
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · exact ht0
      · exact ht1
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> rfl
    · show 0 = extendZero 6 (0 : Fin 6 → ℝ) p
      simp [extendZero]

end Datum

end CobordismSingularities
