/-
The knot of the genus one diagram of the trefoil: a torus knot pushed off the Clifford torus.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Manifold3.TrefoilDiagram.Defs

/-!
# The pushed torus knot

The curve `Manifold3.TrefoilDiagram.knotCurve` is a knot of the three-sphere,
`Manifold3.TrefoilDiagram.knot`, and it is isotopic to the torus knot `Knot.torusKnot 3 2`, the
curve `θ₁ = 2 t`, `θ₂ = 3 t` on the Clifford torus: a trefoil.

The facts that make the curve a knot are proved once for the whole family
`Manifold3.TrefoilDiagram.pushCurve u` of curves, pushed off the torus by the fraction `u` of the
push of the knot; the family at `u = 0` is the torus knot, at `u = 1` the knot, and it is the
isotopy between them.
-/

open Real Metric Set Knot
open scoped Manifold ContDiff

namespace Manifold3

namespace TrefoilDiagram

/-! ### The family of pushed curves -/

/-- The angle between the first complex axis and the torus knot pushed off the Clifford torus by
the fraction `u` of the push of the knot: `π / 4` for `u = 0`, `knotAngle` for `u = 1`. -/
noncomputable def pushAngle (u t : ℝ) : ℝ :=
  π / 4 + u * (cos t - cos (2 * π / 5)) / 4

/-- The torus knot `θ₁ = 2 t`, `θ₂ = 3 t` pushed off the Clifford torus by the fraction `u` of the
push of the knot, as a curve in `ℝ⁴ = ℂ²`. -/
noncomputable def pushCurve (u t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusPoint (cos (pushAngle u t)) (sin (pushAngle u t)) (2 * t) (3 * t)

/-- At `u = 1` the angle of the family is the angle of the knot. -/
theorem pushAngle_one (t : ℝ) : pushAngle 1 t = knotAngle t := by
  unfold pushAngle knotAngle
  ring

/-- At `u = 1` the family is the pushed torus knot. -/
theorem pushCurve_one : pushCurve 1 = knotCurve := by
  funext t
  unfold pushCurve knotCurve
  rw [pushAngle_one]

/-- For `u` in `[0, 1]` the angle of the family stays strictly between `0` and `π / 2`. -/
theorem pushAngle_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    pushAngle u t ∈ Ioo 0 (π / 2) := by
  have h3 := pi_gt_three
  have h1 : |cos t - cos (2 * π / 5)| ≤ 2 := by
    rw [abs_le]
    constructor <;>
      linarith [neg_one_le_cos t, cos_le_one t, neg_one_le_cos (2 * π / 5),
        cos_le_one (2 * π / 5)]
  have h2 : |u * (cos t - cos (2 * π / 5))| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hu.1]
    calc u * |cos t - cos (2 * π / 5)| ≤ 1 * 2 :=
          mul_le_mul hu.2 h1 (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  rw [abs_le] at h2
  unfold pushAngle
  constructor <;> linarith [h2.1, h2.2]

/-- For `u` in `[0, 1]` the first radius of the family is positive. -/
theorem cos_pushAngle_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < cos (pushAngle u t) :=
  cos_pos_of_mem_Ioo ⟨by linarith [(pushAngle_mem hu t).1, pi_pos], (pushAngle_mem hu t).2⟩

/-- For `u` in `[0, 1]` the second radius of the family is positive. -/
theorem sin_pushAngle_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < sin (pushAngle u t) :=
  sin_pos_of_pos_of_lt_pi (pushAngle_mem hu t).1 (by linarith [(pushAngle_mem hu t).2, pi_pos])

/-- The family of pushed curves is smooth in both variables. -/
theorem contDiff_pushCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushCurve p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushAngle p.1 p.2 := by
    unfold pushAngle
    fun_prop
  exact torusPoint.contDiff (contDiff_cos.comp h) (contDiff_sin.comp h) (by fun_prop)
    (by fun_prop)

/-- Every curve of the family is smooth. -/
theorem contDiff_pushCurve_right (u : ℝ) : ContDiff ℝ ∞ (pushCurve u) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := by fun_prop
  have h2 : ContDiff ℝ ∞ ((fun p : ℝ × ℝ => pushCurve p.1 p.2) ∘ fun t : ℝ => (u, t)) :=
    ContDiff.comp contDiff_pushCurve h
  exact h2

/-- Every curve of the family lies on the unit sphere. -/
theorem pushCurve_mem_sphere (u t : ℝ) :
    pushCurve u t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  torusPoint.mem_sphere _ _ (cos_sq_add_sin_sq _)

/-- Every curve of the family has period `2 π`. -/
theorem pushCurve_periodic (u : ℝ) : Function.Periodic (pushCurve u) (2 * π) := by
  intro t
  have hc : pushAngle u (t + 2 * π) = pushAngle u t := by
    unfold pushAngle
    rw [cos_add_two_pi]
  have e2 : 2 * (t + 2 * π) = 2 * t + ((2 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  have e3 : 3 * (t + 2 * π) = 3 * t + ((3 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  unfold pushCurve
  rw [hc, e2, e3, torusPoint.add_int_mul_two_pi]

/-- For `u` in `[0, 1]` the velocity of the curve of the family vanishes nowhere: the first
complex coordinate `cos ψ e^{2 i t}` turns at the speed `2` on a circle of positive radius. -/
theorem deriv_pushCurve_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (pushCurve u) t ≠ 0 := by
  intro h0
  have hD := ((contDiff_pushCurve_right u).differentiable (by simp) t).hasDerivAt
  rw [h0, hasDerivAt_euclidean_iff] at hD
  have hψ : HasDerivAt (pushAngle u) (u * (-sin t) / 4) t := by
    unfold pushAngle
    exact ((((hasDerivAt_cos t).sub_const (cos (2 * π / 5))).const_mul u).div_const 4).const_add
      (π / 4)
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hx0 : HasDerivAt (fun s => cos (pushAngle u s) * cos (2 * s))
      (-sin (pushAngle u t) * (u * (-sin t) / 4) * cos (2 * t) +
        cos (pushAngle u t) * (-sin (2 * t) * 2)) t := hψ.cos.mul h2.cos
  have hx1 : HasDerivAt (fun s => cos (pushAngle u s) * sin (2 * s))
      (-sin (pushAngle u t) * (u * (-sin t) / 4) * sin (2 * t) +
        cos (pushAngle u t) * (cos (2 * t) * 2)) t := hψ.cos.mul h2.sin
  have e0 := hx0.unique (hD 0)
  have e1 := hx1.unique (hD 1)
  simp only [PiLp.zero_apply] at e0 e1
  have hsc := sin_sq_add_cos_sq (2 * t)
  have hc := cos_pushAngle_pos hu t
  have h : 2 * cos (pushAngle u t) = 0 := by
    linear_combination cos (2 * t) * e1 - sin (2 * t) * e0 - 2 * cos (pushAngle u t) * hsc
  linarith

/-- For `u` in `[0, 1]`, two parameters with the same point of the curve of the family differ by
a multiple of `2 π`: the radii of the two complex coordinates agree, hence so do the angles
`2 t` and `3 t` modulo `2 π`. -/
theorem pushCurve_injective {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : pushCurve u s = pushCurve u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hcs := cos_pushAngle_pos hu s
  have hct := cos_pushAngle_pos hu t
  have hss := sin_pushAngle_pos hu s
  have hst := sin_pushAngle_pos hu t
  obtain ⟨h0, h1, h2, h3⟩ := euclidean_four_ext_iff.1 h
  simp only [pushCurve, torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three] at h0 h1 h2 h3
  have ec : cos (pushAngle u s) = cos (pushAngle u t) := by
    refine (sq_eq_sq₀ hcs.le hct.le).1 ?_
    linear_combination (cos (pushAngle u s) * cos (2 * s) + cos (pushAngle u t) * cos (2 * t)) * h0
      + (cos (pushAngle u s) * sin (2 * s) + cos (pushAngle u t) * sin (2 * t)) * h1
      - cos (pushAngle u s) ^ 2 * sin_sq_add_cos_sq (2 * s)
      + cos (pushAngle u t) ^ 2 * sin_sq_add_cos_sq (2 * t)
  have es : sin (pushAngle u s) = sin (pushAngle u t) := by
    refine (sq_eq_sq₀ hss.le hst.le).1 ?_
    linear_combination (sin (pushAngle u s) * cos (3 * s) + sin (pushAngle u t) * cos (3 * t)) * h2
      + (sin (pushAngle u s) * sin (3 * s) + sin (pushAngle u t) * sin (3 * t)) * h3
      - sin (pushAngle u s) ^ 2 * sin_sq_add_cos_sq (3 * s)
      + sin (pushAngle u t) ^ 2 * sin_sq_add_cos_sq (3 * t)
  unfold pushCurve at h
  rw [← ec, ← es, torusPoint.eq_iff] at h
  obtain ⟨k, hk⟩ := h.1.resolve_left hcs.ne'
  obtain ⟨l, hl⟩ := h.2.resolve_left hss.ne'
  exact ⟨l - k, by push_cast; linarith⟩

/-- At `u = 0` the family is the torus knot `θ₁ = 2 t`, `θ₂ = 3 t` on the Clifford torus. -/
theorem pushCurve_zero (t : ℝ) : pushCurve 0 t = torusCurve 3 2 0 t := by
  have hg : Int.gcd 3 2 = 1 := by decide
  have h2 : (√2 : ℝ) * √2 = 2 := mul_self_sqrt zero_le_two
  have hc : cos (π / 4) = 1 / √2 := by
    rw [cos_pi_div_four]
    field_simp
    linarith
  have hs : sin (π / 4) = 1 / √2 := by
    rw [sin_pi_div_four]
    field_simp
    linarith
  have ha : pushAngle 0 t = π / 4 := by
    unfold pushAngle
    ring
  unfold pushCurve torusCurve
  rw [ha, hc, hs, hg]
  simp

/-! ### The knot -/

/-- The pushed torus knot is a smooth curve. -/
theorem contDiff_knotCurve : ContDiff ℝ ∞ knotCurve :=
  pushCurve_one ▸ contDiff_pushCurve_right 1

/-- The pushed torus knot lies on the unit sphere. -/
theorem knotCurve_mem_sphere (t : ℝ) :
    knotCurve t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  pushCurve_one ▸ pushCurve_mem_sphere 1 t

/-- The pushed torus knot has period `2 π`. -/
theorem knotCurve_periodic : Function.Periodic knotCurve (2 * π) :=
  pushCurve_one ▸ pushCurve_periodic 1

/-- The velocity of the pushed torus knot vanishes nowhere. -/
theorem deriv_knotCurve_ne_zero (t : ℝ) : deriv knotCurve t ≠ 0 :=
  pushCurve_one ▸ deriv_pushCurve_ne_zero ⟨zero_le_one, le_rfl⟩ t

/-- Two parameters with the same point of the pushed torus knot differ by a multiple of
`2 π`. -/
theorem knotCurve_injective {s t : ℝ} (h : knotCurve s = knotCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  rw [← pushCurve_one] at h
  exact pushCurve_injective ⟨zero_le_one, le_rfl⟩ h

/-- The knot of the three-sphere traced by the pushed torus knot. -/
noncomputable def knot : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Link.ofSphereCurve (fun _ => knotCurve) (fun _ => contDiff_knotCurve)
    (fun _ => knotCurve_mem_sphere) (fun _ => knotCurve_periodic)
    (fun _ => deriv_knotCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, knotCurve_injective h⟩)

/-- The points of the knot. -/
theorem coe_knot (t : ℝ) : (knot 0 t : EuclideanSpace ℝ (Fin 4)) = knotCurve t := rfl

/-- Where the cosine of the parameter is `cos (2 π / 5)` the pushed torus knot is on the Clifford
torus, at the angles `2 t` and `3 t`. -/
theorem knotCurve_of_cos_eq {t : ℝ} (h : cos t = cos (2 * π / 5)) :
    knotCurve t = torusPoint (1 / √2) (1 / √2) (2 * t) (3 * t) := by
  have h2 : (√2 : ℝ) * √2 = 2 := mul_self_sqrt zero_le_two
  have ha : knotAngle t = π / 4 := by
    unfold knotAngle
    rw [h]
    ring
  have hc : cos (π / 4) = 1 / √2 := by
    rw [cos_pi_div_four]
    field_simp
    linarith
  have hs : sin (π / 4) = 1 / √2 := by
    rw [sin_pi_div_four]
    field_simp
    linarith
  unfold knotCurve
  rw [ha, hc, hs]

/-- The knot at `t = 2 π / 5`, where it passes from the solid torus `|z₁| ≤ |z₂|` to the other
one: the point of the Clifford torus with the angles `4 π / 5` and `6 π / 5`. -/
theorem knot_two_pi_div_five :
    knot 0 (2 * π / 5) = cliffordAngles (4 * π / 5) (6 * π / 5) := by
  refine Subtype.ext ?_
  rw [coe_knot, coe_cliffordAngles, knotCurve_of_cos_eq rfl]
  congr 1 <;> ring

/-- The knot at `t = -2 π / 5`, where it enters the solid torus `|z₁| ≤ |z₂|`: the point of
the Clifford torus with the angles `-4 π / 5` and `-6 π / 5`. -/
theorem knot_neg_two_pi_div_five :
    knot 0 (-(2 * π / 5)) = cliffordAngles (-(4 * π / 5)) (-(6 * π / 5)) := by
  refine Subtype.ext ?_
  rw [coe_knot, coe_cliffordAngles, knotCurve_of_cos_eq (cos_neg _)]
  congr 1 <;> ring

/-- **The knot is a trefoil**: it is isotopic, in the three-sphere, to the torus knot
`θ₁ = 2 t`, `θ₂ = 3 t` on the Clifford torus.  The isotopy scales the push off the torus up
from zero, the torus knot, to the push of the knot. -/
theorem isotopic_torusKnot_knot : (torusKnot 3 2 (by decide)).IsotopicB knot := by
  refine Link.isotopic_of_sphereCurveFamily _ _ (fun u _ t => pushCurve u t)
    (fun _ => contDiff_pushCurve) (fun u _ _ t => pushCurve_mem_sphere u t)
    (fun u _ _ => pushCurve_periodic u) (fun u hu _ t => deriv_pushCurve_ne_zero hu t)
    (fun u hu i j s t h => ⟨Subsingleton.elim i j, pushCurve_injective hu h⟩) ?_ ?_
  · intro i t
    exact pushCurve_zero t
  · intro i t
    exact congrFun pushCurve_one t

end TrefoilDiagram

end Manifold3
