import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.CobordismSingularities.HalfRise

/-!
# The fillings of strands and beads

The neighbourhoods of the strands and beads that are removed from a framed three-manifold with
strands and beads are filled by discs and balls.  With the radial coordinate `r ≤ 0` of a strand
the disc is `coneRise r ^ 2 + |p| ^ 2 = 1`, and with the radial coordinates `r₃ ≤ 0` of a bead and
`r` of the strands through it the ball is given by `lowerRise r ^ 2 + |p| ^ 2 = 1` and
`coneRise r₃ ^ 2 + upperRise r ^ 2 + x ^ 2 = 1`.  For positive `r` and `r₃` the equations give
the closed disc and ball on the other side, a sphere in each case.

## Main definitions

* `CobordismSingularities.capEquation`, `CobordismSingularities.capFrame`: the discs.
* `CobordismSingularities.ballEquation`, `CobordismSingularities.ballFrame`: the balls.

## Main results

* `CobordismSingularities.capFrame_injective`, `CobordismSingularities.ballFrame_injective`: they
  are framed.
-/

open HigherBord Real
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

/-! ### The equations -/

/-- The equations of the disc that fills a strand: the coordinates are the radial ones of the
codimensions two and one, the second of which is `1`, and the plane. -/
def capEquation (v : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![v 1 - 1, coneRise (v 0) ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 1]

/-- The equations of the ball that fills a bead: the coordinates are the radial ones of the
codimensions three, two and one, the last of which is `1`, the plane, an unused one and the
height. -/
def ballEquation (v : Fin 7 → ℝ) : Fin 4 → ℝ :=
  ![v 2 - 1, v 5, lowerRise (v 1) ^ 2 + v 3 ^ 2 + v 4 ^ 2 - 1,
    coneRise (v 0) ^ 2 + upperRise (v 1) ^ 2 + v 6 ^ 2 - 1]

/-- The equations of the disc are smooth. -/
theorem contDiff_capEquation : ContDiff ℝ ∞ capEquation := by
  rw [contDiff_pi]
  intro p
  fin_cases p
  · exact (contDiff_apply ℝ ℝ 1).sub contDiff_const
  · exact ((((contDiff_coneRise.comp (contDiff_apply ℝ ℝ 0)).pow 2).add
      ((contDiff_apply ℝ ℝ 2).pow 2)).add ((contDiff_apply ℝ ℝ 3).pow 2)).sub contDiff_const

/-- The equations of the ball are smooth. -/
theorem contDiff_ballEquation : ContDiff ℝ ∞ ballEquation := by
  rw [contDiff_pi]
  intro p
  fin_cases p
  · exact (contDiff_apply ℝ ℝ 2).sub contDiff_const
  · exact contDiff_apply ℝ ℝ 5
  · exact ((((contDiff_lowerRise.comp (contDiff_apply ℝ ℝ 1)).pow 2).add
      ((contDiff_apply ℝ ℝ 3).pow 2)).add ((contDiff_apply ℝ ℝ 4).pow 2)).sub contDiff_const
  · exact ((((contDiff_coneRise.comp (contDiff_apply ℝ ℝ 0)).pow 2).add
      ((contDiff_upperRise.comp (contDiff_apply ℝ ℝ 1)).pow 2)).add
        ((contDiff_apply ℝ ℝ 6).pow 2)).sub contDiff_const

/-- A coordinate along a line. -/
private theorem hasDerivAt_line {r : ℕ} (v u : Fin r → ℝ) (p : Fin r) :
    HasDerivAt (fun s : ℝ => v p + s * u p) (u p) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (v p)

/-- A function of a coordinate along a line. -/
private theorem hasDerivAt_comp_line {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℕ} (v u : Fin r → ℝ)
    (p : Fin r) : HasDerivAt (fun s : ℝ => f (v p + s * u p)) (deriv f (v p) * u p) 0 := by
  have h : HasDerivAt f (deriv f (v p)) (v p + 0 * u p) := by
    rw [zero_mul, add_zero]
    exact ((hf.differentiable (by simp)) (v p)).hasDerivAt
  exact h.comp (0 : ℝ) (hasDerivAt_line v u p)

/-- The derivative of the equations of the disc. -/
theorem fderiv_capEquation (v u : Fin 4 → ℝ) :
    fderiv ℝ capEquation v u =
      ![u 1, 2 * (coneRise (v 0) * deriv coneRise (v 0) * u 0 + v 2 * u 2 + v 3 * u 3)] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_capEquation.differentiable (by simp) v) fun p => ?_
  fin_cases p
  · simpa [capEquation] using (hasDerivAt_line v u 1).sub_const 1
  · have h : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0) ^ 2 + (v 2 + s * u 2) ^ 2 +
        (v 3 + s * u 3) ^ 2 - 1)
        (2 * (coneRise (v 0) * deriv coneRise (v 0) * u 0 + v 2 * u 2 + v 3 * u 3)) 0 :=
      (((((hasDerivAt_comp_line contDiff_coneRise v u 0).pow 2).add
        ((hasDerivAt_line v u 2).pow 2)).add ((hasDerivAt_line v u 3).pow 2)).sub_const
          1).congr_deriv (by simp; ring)
    simpa [capEquation] using h

/-- The derivative of the equations of the ball. -/
theorem fderiv_ballEquation (v u : Fin 7 → ℝ) :
    fderiv ℝ ballEquation v u =
      ![u 2, u 5, 2 * (lowerRise (v 1) * deriv lowerRise (v 1) * u 1 + v 3 * u 3 +
          v 4 * u 4),
        2 * (coneRise (v 0) * deriv coneRise (v 0) * u 0 +
          upperRise (v 1) * deriv upperRise (v 1) * u 1 + v 6 * u 6)] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_ballEquation.differentiable (by simp) v) fun p => ?_
  fin_cases p
  · simpa [ballEquation] using (hasDerivAt_line v u 2).sub_const 1
  · simpa [ballEquation] using hasDerivAt_line v u 5
  · have h : HasDerivAt (fun s : ℝ => lowerRise (v 1 + s * u 1) ^ 2 + (v 3 + s * u 3) ^ 2 +
        (v 4 + s * u 4) ^ 2 - 1)
        (2 * (lowerRise (v 1) * deriv lowerRise (v 1) * u 1 + v 3 * u 3 + v 4 * u 4)) 0 :=
      (((((hasDerivAt_comp_line contDiff_lowerRise v u 1).pow 2).add
        ((hasDerivAt_line v u 3).pow 2)).add ((hasDerivAt_line v u 4).pow 2)).sub_const
          1).congr_deriv (by simp; ring)
    simpa [ballEquation] using h
  · have h : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0) ^ 2 + upperRise (v 1 + s * u 1) ^ 2 +
        (v 6 + s * u 6) ^ 2 - 1)
        (2 * (coneRise (v 0) * deriv coneRise (v 0) * u 0 +
          upperRise (v 1) * deriv upperRise (v 1) * u 1 + v 6 * u 6)) 0 :=
      (((((hasDerivAt_comp_line contDiff_coneRise v u 0).pow 2).add
        ((hasDerivAt_comp_line contDiff_upperRise v u 1).pow 2)).add
          ((hasDerivAt_line v u 6).pow 2)).sub_const 1).congr_deriv (by simp; ring)
    simpa [ballEquation] using h

/-- The points of the disc and of its mirror image. -/
theorem capEquation_eq_zero_iff (v : Fin 4 → ℝ) :
    capEquation v = 0 ↔ v 1 = 1 ∧ coneRise (v 0) ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
  simp [capEquation, sub_eq_zero]

/-- The points of the ball and of its mirror image. -/
theorem ballEquation_eq_zero_iff (v : Fin 7 → ℝ) :
    ballEquation v = 0 ↔ v 2 = 1 ∧ v 5 = 0 ∧ lowerRise (v 1) ^ 2 + v 3 ^ 2 + v 4 ^ 2 = 1 ∧
      coneRise (v 0) ^ 2 + upperRise (v 1) ^ 2 + v 6 ^ 2 = 1 := by
  simp [ballEquation, sub_eq_zero]

/-- The rise or its speed is what is missing to `1`: where a sum of the square of a function with
positive speed off its zeros and of a number is one, the sum with the square of the speed is
positive. -/
private theorem pos_of_sq_add_eq_one {a a' b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 + b = 1)
    (ha : a ≠ 0 → 0 < a') : 0 < (a * a') ^ 2 + b := by
  by_cases h0 : a = 0
  · subst h0
    norm_num at h ⊢
    linarith
  · have := mul_ne_zero h0 (ha h0).ne'
    positivity

/-- The derivative of the equations of the disc is surjective at its points. -/
theorem surjective_fderiv_capEquation (v : Fin 4 → ℝ) (h : capEquation v = 0) :
    Function.Surjective (fderiv ℝ capEquation v) := by
  intro y
  obtain ⟨-, h1⟩ := (capEquation_eq_zero_iff v).1 h
  set a := coneRise (v 0) * deriv coneRise (v 0) with ha
  have hD : 0 < a ^ 2 + (v 2 ^ 2 + v 3 ^ 2) :=
    pos_of_sq_add_eq_one (by positivity) (by linarith) deriv_coneRise_pos_of_ne_zero
  set D := a ^ 2 + (v 2 ^ 2 + v 3 ^ 2) with hDdef
  refine ⟨![y 1 / 2 * a / D, y 0, y 1 / 2 * v 2 / D, y 1 / 2 * v 3 / D], ?_⟩
  rw [fderiv_capEquation, ← ha]
  funext q
  fin_cases q
  · rfl
  · show 2 * (a * (y 1 / 2 * a / D) + v 2 * (y 1 / 2 * v 2 / D) + v 3 * (y 1 / 2 * v 3 / D)) = y 1
    have : 2 * (a * (y 1 / 2 * a / D) + v 2 * (y 1 / 2 * v 2 / D) + v 3 * (y 1 / 2 * v 3 / D)) =
      y 1 * ((a ^ 2 + (v 2 ^ 2 + v 3 ^ 2)) / D) := by ring
    rw [this, ← hDdef, div_self hD.ne', mul_one]

/-- The derivative of the equations of the ball is surjective at its points. -/
theorem surjective_fderiv_ballEquation (v : Fin 7 → ℝ) (h : ballEquation v = 0) :
    Function.Surjective (fderiv ℝ ballEquation v) := by
  intro y
  obtain ⟨-, -, h1, h2⟩ := (ballEquation_eq_zero_iff v).1 h
  set a := lowerRise (v 1) * deriv lowerRise (v 1) with ha
  set b := upperRise (v 1) * deriv upperRise (v 1) with hb
  set c := coneRise (v 0) * deriv coneRise (v 0) with hc
  have hab : a * b = 0 := by
    rw [ha, hb]
    linear_combination deriv lowerRise (v 1) * deriv upperRise (v 1) *
      upperRise_mul_lowerRise (v 1)
  have hD : 0 < a ^ 2 + (v 3 ^ 2 + v 4 ^ 2) :=
    pos_of_sq_add_eq_one (by positivity) (by linarith) deriv_lowerRise_pos
  have hE : 0 < c ^ 2 + (b ^ 2 + v 6 ^ 2) := by
    by_cases h0 : coneRise (v 0) = 0
    · rw [h0] at h2
      have := pos_of_sq_add_eq_one (a := upperRise (v 1)) (b := v 6 ^ 2) (by positivity)
        (by linarith) deriv_upperRise_pos
      positivity
    · have := mul_ne_zero h0 (deriv_coneRise_pos_of_ne_zero h0).ne'
      positivity
  set D := a ^ 2 + (v 3 ^ 2 + v 4 ^ 2) with hDdef
  set E := c ^ 2 + (b ^ 2 + v 6 ^ 2) with hEdef
  refine ⟨![y 3 / 2 * c / E, y 2 / 2 * a / D + y 3 / 2 * b / E, y 0, y 2 / 2 * v 3 / D,
    y 2 / 2 * v 4 / D, y 1, y 3 / 2 * v 6 / E], ?_⟩
  rw [fderiv_ballEquation, ← ha, ← hb, ← hc]
  funext q
  fin_cases q
  · rfl
  · rfl
  · show 2 * (a * (y 2 / 2 * a / D + y 3 / 2 * b / E) + v 3 * (y 2 / 2 * v 3 / D) +
      v 4 * (y 2 / 2 * v 4 / D)) = y 2
    have : 2 * (a * (y 2 / 2 * a / D + y 3 / 2 * b / E) + v 3 * (y 2 / 2 * v 3 / D) +
      v 4 * (y 2 / 2 * v 4 / D)) =
        y 2 * ((a ^ 2 + (v 3 ^ 2 + v 4 ^ 2)) / D) + a * b * y 3 / E := by ring
    rw [this, ← hDdef, div_self hD.ne', mul_one, hab, zero_mul, zero_div, add_zero]
  · show 2 * (c * (y 3 / 2 * c / E) + b * (y 2 / 2 * a / D + y 3 / 2 * b / E) +
      v 6 * (y 3 / 2 * v 6 / E)) = y 3
    have : 2 * (c * (y 3 / 2 * c / E) + b * (y 2 / 2 * a / D + y 3 / 2 * b / E) +
      v 6 * (y 3 / 2 * v 6 / E)) =
        y 3 * ((c ^ 2 + (b ^ 2 + v 6 ^ 2)) / E) + a * b * y 2 / D := by ring
    rw [this, ← hEdef, div_self hE.ne', mul_one, hab, zero_mul, zero_div, add_zero]

/-- Where the rise is at most one, the parameter is at most two. -/
private theorem abs_le_two {r : ℝ} (h : coneRise r ^ 2 ≤ 1) : |r| ≤ 2 := by
  by_contra hlt
  rcases lt_abs.1 (not_le.1 hlt) with h' | h'
  · rw [coneRise_of_le (by linarith)] at h
    nlinarith
  · rw [← neg_sq, ← coneRise_neg, coneRise_of_le (by linarith)] at h
    nlinarith

/-- A number whose square is at most one is at most two. -/
private theorem abs_le_two_of_sq {x : ℝ} (h : x ^ 2 ≤ 1) : |x| ≤ 2 :=
  ((sq_le_one_iff_abs_le_one x).1 h).trans one_le_two

/-- The disc and its mirror image are bounded. -/
theorem isBounded_capEquation : Bornology.IsBounded (capEquation ⁻¹' {0}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := 2)).subset fun v hv => ?_
  obtain ⟨h1, h2⟩ := (capEquation_eq_zero_iff v).1 hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
  intro p
  have q0 := sq_nonneg (coneRise (v 0))
  have q2 := sq_nonneg (v 2)
  have q3 := sq_nonneg (v 3)
  fin_cases p
  · exact abs_le_two (show coneRise (v 0) ^ 2 ≤ 1 by linarith)
  · exact abs_le_two_of_sq (show v 1 ^ 2 ≤ 1 by rw [h1]; norm_num)
  · exact abs_le_two_of_sq (show v 2 ^ 2 ≤ 1 by linarith)
  · exact abs_le_two_of_sq (show v 3 ^ 2 ≤ 1 by linarith)

/-- The ball and its mirror image are bounded. -/
theorem isBounded_ballEquation : Bornology.IsBounded (ballEquation ⁻¹' {0}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 7 → ℝ)) (r := 2)).subset fun v hv => ?_
  obtain ⟨h2, h5, h3, h6⟩ := (ballEquation_eq_zero_iff v).1 hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
  intro p
  have q0 := sq_nonneg (coneRise (v 0))
  have q1 := sq_nonneg (upperRise (v 1))
  have q1' := sq_nonneg (lowerRise (v 1))
  have q3 := sq_nonneg (v 3)
  have q4 := sq_nonneg (v 4)
  have q6 := sq_nonneg (v 6)
  have hrise : coneRise (v 1) ^ 2 = upperRise (v 1) ^ 2 + lowerRise (v 1) ^ 2 := by
    rw [← upperRise_add_lowerRise]
    linear_combination 2 * upperRise_mul_lowerRise (v 1)
  fin_cases p
  · exact abs_le_two (show coneRise (v 0) ^ 2 ≤ 1 by linarith)
  · refine abs_le_two (show coneRise (v 1) ^ 2 ≤ 1 from ?_)
    rcases mul_eq_zero.1 (upperRise_mul_lowerRise (v 1)) with h' | h'
    · rw [hrise, h']
      linarith
    · rw [hrise, h']
      linarith
  · exact abs_le_two_of_sq (show v 2 ^ 2 ≤ 1 by rw [h2]; norm_num)
  · exact abs_le_two_of_sq (show v 3 ^ 2 ≤ 1 by linarith)
  · exact abs_le_two_of_sq (show v 4 ^ 2 ≤ 1 by linarith)
  · exact abs_le_two_of_sq (show v 5 ^ 2 ≤ 1 by rw [h5]; norm_num)
  · exact abs_le_two_of_sq (show v 6 ^ 2 ≤ 1 by linarith)

/-! ### The frames -/

/-- The frame of the disc times a strand: the vector of the plane plus the radial component times
the position, followed by the frame of the strand. -/
def capFrame (v : Fin 4 → ℝ) :
    (Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := !₂[u.1 2 + u.1 0 * v 2, u.1 3 + u.1 0 * v 3, u.2 0]
  map_add' u w := by
    ext d
    fin_cases d <;> simp <;> ring
  map_smul' a u := by
    ext d
    fin_cases d <;> simp <;> ring

/-- The frame of the ball: near the bead it is that of the cone on the sphere with two strands. -/
def ballFrame (v : Fin 7 → ℝ) :
    (Fin 7 → ℝ) × EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := !₂[u.1 3 + (u.1 1 + upperRise (v 1) * u.1 0) * v 3,
    u.1 4 + (u.1 1 + upperRise (v 1) * u.1 0) * v 4, u.1 6 + v 6 * u.1 0]
  map_add' u w := by
    ext d
    fin_cases d <;> simp <;> ring
  map_smul' a u := by
    ext d
    fin_cases d <;> simp <;> ring

/-- The frame of the disc is continuous. -/
theorem continuous_capFrame :
    Continuous fun q : (Fin 4 → ℝ) × ((Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 1)) =>
      capFrame q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  fin_cases d
  · show Continuous fun q : (Fin 4 → ℝ) × ((Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 1)) =>
      q.2.1 2 + q.2.1 0 * q.1 2
    fun_prop
  · show Continuous fun q : (Fin 4 → ℝ) × ((Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 1)) =>
      q.2.1 3 + q.2.1 0 * q.1 3
    fun_prop
  · show Continuous fun q : (Fin 4 → ℝ) × ((Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 1)) => q.2.2 0
    fun_prop

/-- The frame of the ball is continuous. -/
theorem continuous_ballFrame :
    Continuous fun q : (Fin 7 → ℝ) × ((Fin 7 → ℝ) × EuclideanSpace ℝ (Fin 0)) =>
      ballFrame q.1 q.2 := by
  have hc : Continuous upperRise := contDiff_upperRise.continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  fin_cases d
  · show Continuous fun q : (Fin 7 → ℝ) × ((Fin 7 → ℝ) × EuclideanSpace ℝ (Fin 0)) =>
      q.2.1 3 + (q.2.1 1 + upperRise (q.1 1) * q.2.1 0) * q.1 3
    fun_prop
  · show Continuous fun q : (Fin 7 → ℝ) × ((Fin 7 → ℝ) × EuclideanSpace ℝ (Fin 0)) =>
      q.2.1 4 + (q.2.1 1 + upperRise (q.1 1) * q.2.1 0) * q.1 4
    fun_prop
  · show Continuous fun q : (Fin 7 → ℝ) × ((Fin 7 → ℝ) × EuclideanSpace ℝ (Fin 0)) =>
      q.2.1 6 + q.1 6 * q.2.1 0
    fun_prop

/-- The frame of the disc times a strand is injective on the tangent vectors. -/
theorem capFrame_injective {v : Fin 4 → ℝ} (hv : capEquation v = 0) (hv1 : v 0 < 1)
    {u : Fin 4 → ℝ} {w : EuclideanSpace ℝ (Fin 1)} (hu : fderiv ℝ capEquation v u = 0)
    (h : capFrame v (u, w) = 0) : u = 0 ∧ w = 0 := by
  obtain ⟨-, h1⟩ := (capEquation_eq_zero_iff v).1 hv
  rw [fderiv_capEquation] at hu
  have e0 : u 1 = 0 := congrFun hu 0
  have e1 : 2 * (coneRise (v 0) * deriv coneRise (v 0) * u 0 + v 2 * u 2 + v 3 * u 3) = 0 :=
    congrFun hu 1
  have f0 : u 2 + u 0 * v 2 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have f1 : u 3 + u 0 * v 3 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have f2 : w 0 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hneg := coneRise_mul_deriv_nonpos hv1.le
  set a := coneRise (v 0) * deriv coneRise (v 0) with ha
  have hpos : 0 < v 2 ^ 2 + v 3 ^ 2 - a := by
    by_cases h0 : coneRise (v 0) = 0
    · rw [h0, zero_pow two_ne_zero, zero_add] at h1
      linarith
    · have := lt_of_le_of_ne hneg (mul_ne_zero h0 (deriv_coneRise_pos_of_ne_zero h0).ne')
      linarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  have g0 : u 0 = 0 := by
    have : u 0 * (v 2 ^ 2 + v 3 ^ 2 - a) = 0 := by
      linear_combination v 2 * f0 + v 3 * f1 - e1 / 2
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  rw [g0] at f0 f1
  refine ⟨funext fun p => ?_, ?_⟩
  · fin_cases p
    · exact g0
    · exact e0
    · show u 2 = 0
      linarith
    · show u 3 = 0
      linarith
  · ext p
    fin_cases p
    exact f2

/-- The frame of the ball is injective on the tangent vectors. -/
theorem ballFrame_injective {v : Fin 7 → ℝ} (hv : ballEquation v = 0) (hv1 : v 0 < 1)
    {u : Fin 7 → ℝ} {w : EuclideanSpace ℝ (Fin 0)} (hu : fderiv ℝ ballEquation v u = 0)
    (h : ballFrame v (u, w) = 0) : u = 0 ∧ w = 0 := by
  obtain ⟨-, -, h1, h2⟩ := (ballEquation_eq_zero_iff v).1 hv
  rw [fderiv_ballEquation] at hu
  have e0 : u 2 = 0 := congrFun hu 0
  have e1 : u 5 = 0 := congrFun hu 1
  have e2 : 2 * (lowerRise (v 1) * deriv lowerRise (v 1) * u 1 + v 3 * u 3 +
    v 4 * u 4) = 0 := congrFun hu 2
  have e3 : 2 * (coneRise (v 0) * deriv coneRise (v 0) * u 0 +
    upperRise (v 1) * deriv upperRise (v 1) * u 1 + v 6 * u 6) = 0 := congrFun hu 3
  have f0 : u 3 + (u 1 + upperRise (v 1) * u 0) * v 3 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have f1 : u 4 + (u 1 + upperRise (v 1) * u 0) * v 4 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have f2 : u 6 + v 6 * u 0 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hc := coneRise_mul_deriv_nonpos hv1.le
  have ha := lowerRise_mul_deriv_nonpos (v 1)
  have hb := upperRise_mul_deriv_nonneg (v 1)
  have hs := upperRise_nonneg (v 1)
  have hb' : upperRise (v 1) ≠ 0 → 0 < upperRise (v 1) * deriv upperRise (v 1) := fun h0 =>
    mul_pos (lt_of_le_of_ne hs (Ne.symm h0)) (deriv_upperRise_pos h0)
  have ha' : lowerRise (v 1) ≠ 0 → lowerRise (v 1) * deriv lowerRise (v 1) < 0 := fun h0 =>
    mul_neg_of_neg_of_pos (lt_of_le_of_ne (lowerRise_nonpos _) h0) (deriv_lowerRise_pos h0)
  have hc' : coneRise (v 0) ≠ 0 → coneRise (v 0) * deriv coneRise (v 0) < 0 := fun h0 =>
    lt_of_le_of_ne hc (mul_ne_zero h0 (deriv_coneRise_pos_of_ne_zero h0).ne')
  have hprod := upperRise_mul_lowerRise (v 1)
  set a := lowerRise (v 1) * deriv lowerRise (v 1)
  set b := upperRise (v 1) * deriv upperRise (v 1)
  set c := coneRise (v 0) * deriv coneRise (v 0)
  set t := upperRise (v 1)
  set m := v 3 ^ 2 + v 4 ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hma : 0 < m - a := by
    by_cases h0 : lowerRise (v 1) = 0
    · rw [h0, zero_pow two_ne_zero, zero_add] at h1
      linarith
    · have := ha' h0
      linarith
  -- the two equations for the radial components
  have g1 : (m - a) * u 1 = -(m * t * u 0) := by
    rw [hm]
    linear_combination v 3 * f0 + v 4 * f1 - e2 / 2
  have g2 : b * u 1 = (v 6 ^ 2 - c) * u 0 := by
    linear_combination e3 / 2 - v 6 * f2
  have g3 : ((v 6 ^ 2 - c) * (m - a) + b * m * t) * u 0 = 0 := by
    linear_combination b * g1 - (m - a) * g2
  have hpos : 0 < (v 6 ^ 2 - c) * (m - a) + b * m * t := by
    have hbm : 0 ≤ b * m * t := mul_nonneg (mul_nonneg hb hm0) hs
    by_cases h0 : 0 < v 6 ^ 2 - c
    · have := mul_pos h0 hma
      linarith
    · have h6 : v 6 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have hc0 : coneRise (v 0) = 0 := by
        by_contra hne
        exact h0 (by linarith [hc' hne, sq_nonneg (v 6)])
      rw [hc0, h6] at h2
      have ht : t ≠ 0 := fun h => by
        rw [h] at h2
        norm_num at h2
      have htn : lowerRise (v 1) = 0 := (mul_eq_zero.1 hprod).resolve_left ht
      rw [htn, zero_pow two_ne_zero, zero_add] at h1
      have hm1 : 0 < m := by linarith
      have := mul_pos (mul_pos (hb' ht) hm1) (lt_of_le_of_ne hs (Ne.symm ht))
      have h7 : 0 ≤ (v 6 ^ 2 - c) * (m - a) := mul_nonneg (by linarith [sq_nonneg (v 6)]) hma.le
      linarith
  have k0 : u 0 = 0 := (mul_eq_zero.1 g3).resolve_left hpos.ne'
  have k1 : u 1 = 0 := by
    rw [k0, mul_zero, neg_zero] at g1
    exact (mul_eq_zero.1 g1).resolve_left hma.ne'
  rw [k0, k1] at f0 f1
  rw [k0] at f2
  refine ⟨funext fun p => ?_, Subsingleton.elim _ _⟩
  fin_cases p
  · exact k0
  · exact k1
  · exact e0
  · show u 3 = 0
    linarith
  · show u 4 = 0
    linarith
  · exact e1
  · show u 6 = 0
    linarith

end CobordismSingularities
