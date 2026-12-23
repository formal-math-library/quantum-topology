/-
A tube of a torus knot whose sections are orbits in the orbit plane.
-/
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The tube of a torus knot in orbit coordinates

Let `u r + v s = 1`.  The knot `T(s, r)` is the orbit of orbit coordinate `1`.  The map which sends
`(t, w)` to the point of fibre coordinate `e^{it}` and orbit coordinate `(1 - d) / (1 + d)`,
`d = κ w / √(1 + ‖w‖²)`, `κ < 1`, is a tube of the knot.  For
`κ = √2 tan (ε / √2)` its parallel runs beside the knot in the invariant tube of radius `ε`, so
it has the framing `s r` and preserves orientation.

## Main definitions

* `Manifold3.TorusKnotSum.bendDisc`, `Manifold3.TorusKnotSum.unbendDisc`: the disc coordinate.
* `Manifold3.TorusKnotSum.sumTube`: the tube.

## Main results

* `Manifold3.TorusKnotSum.preservesOrientation_sumTube`,
  `Manifold3.TorusKnotSum.sphereLinkingNumber_sumTube`: its orientation and framing.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Knot

noncomputable section

namespace Manifold3.TorusKnotSum

/-! ### The disc coordinate -/

/-- The point `κ z / √(1 + ‖z‖²)` of the disc of radius `κ`. -/
def bendDisc (κ : ℝ) (z : ℂ) : ℂ := ((κ / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z

/-- The inverse `d / √(κ² - ‖d‖²)` of `bendDisc κ`. -/
def unbendDisc (κ : ℝ) (d : ℂ) : ℂ := (((Real.sqrt (κ ^ 2 - ‖d‖ ^ 2))⁻¹ : ℝ) : ℂ) * d

variable {κ : ℝ}

/-- The modulus of the bent point. -/
theorem norm_bendDisc (hκ : 0 < κ) (z : ℂ) :
    ‖bendDisc κ z‖ = κ / Real.sqrt (1 + ‖z‖ ^ 2) * ‖z‖ := by
  rw [bendDisc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Bending lands in the open disc of radius `κ`. -/
theorem norm_bendDisc_lt (hκ : 0 < κ) (z : ℂ) : ‖bendDisc κ z‖ < κ := by
  rw [norm_bendDisc hκ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt (by linarith)) hκ

/-- Bending fixes `0`. -/
theorem bendDisc_zero : bendDisc κ 0 = 0 := mul_zero _

/-- Unbending undoes bending. -/
theorem unbendDisc_bendDisc (hκ : 0 < κ) (z : ℂ) : unbendDisc κ (bendDisc κ z) = z := by
  have h1 : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : κ ^ 2 - ‖bendDisc κ z‖ ^ 2 = (κ / Real.sqrt (1 + ‖z‖ ^ 2)) ^ 2 := by
    rw [norm_bendDisc hκ, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [unbendDisc, h2, Real.sqrt_sq (div_pos hκ h1).le, bendDisc, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (div_pos hκ h1).ne', Complex.ofReal_one, one_mul]

/-- Bending undoes unbending on the open disc. -/
theorem bendDisc_unbendDisc (hκ : 0 < κ) {d : ℂ} (hd : ‖d‖ < κ) :
    bendDisc κ (unbendDisc κ d) = d := by
  have h0 : 0 < κ ^ 2 - ‖d‖ ^ 2 := by nlinarith [norm_nonneg d]
  have h1 : 1 + ‖unbendDisc κ d‖ ^ 2 = (κ / Real.sqrt (κ ^ 2 - ‖d‖ ^ 2)) ^ 2 := by
    rw [unbendDisc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      inv_pow, div_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  rw [bendDisc, h1, Real.sqrt_sq (by positivity), unbendDisc, ← mul_assoc, ← Complex.ofReal_mul,
    div_div_cancel₀ hκ.ne', mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', Complex.ofReal_one, one_mul]

/-- Bending is smooth. -/
theorem contDiff_bendDisc (κ : ℝ) : ContDiff ℝ ∞ (bendDisc κ) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.div
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z : ℂ => by positivity)
    fun z => (Real.sqrt_pos.2 (by positivity)).ne')).mul contDiff_id

/-- Unbending is smooth on the open disc. -/
theorem contDiffAt_unbendDisc {d : ℂ} (hd : ‖d‖ < κ) : ContDiffAt ℝ ∞ (unbendDisc κ) d := by
  have h : 0 < κ ^ 2 - ‖d‖ ^ 2 := by nlinarith [norm_nonneg d]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h.ne').inv
      (Real.sqrt_pos.2 h).ne')).mul contDiffAt_id

/-- For `‖d‖ < 1` the number `1 + d` is not `0`. -/
theorem one_add_ne_zero {d : ℂ} (hd : ‖d‖ < 1) : 1 + d ≠ 0 := by
  intro h
  rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one] at hd
  exact lt_irrefl _ hd

/-- For `‖d‖ < 1` the number `1 - d` is not `0`. -/
theorem one_sub_ne_zero {d : ℂ} (hd : ‖d‖ < 1) : 1 - d ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h, norm_one] at hd
  exact lt_irrefl _ hd

/-- The map `d ↦ (1 - d) / (1 + d)` is an involution. -/
theorem mobius_mobius {d : ℂ} (hd : ‖d‖ < 1) :
    (1 - (1 - d) / (1 + d)) / (1 + (1 - d) / (1 + d)) = d := by
  have h := one_add_ne_zero hd
  field_simp
  ring

/-! ### The radius -/

/-- The radius `√2 tan (ε / √2)` of the tube, `ε` the radius of the invariant tube of `T(s, r)`. -/
def sumRadius (r s : ℤ) : ℝ := Real.sqrt 2 * Real.tan (TorusKnotTube.eps s r / Real.sqrt 2)

/-- The angle `ε / √2` lies strictly between `0` and `π / 6`. -/
theorem eps_div_sqrt_two_mem (r s : ℤ) :
    TorusKnotTube.eps s r / Real.sqrt 2 ∈ Ioo (0 : ℝ) (Real.pi / 6) := by
  refine ⟨div_pos (TorusKnotTube.eps_pos s r) (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [TorusKnotTube.eps_le_half s r, Real.pi_gt_three, Real.one_lt_sqrt_two]

/-- The radius of the tube is positive. -/
theorem sumRadius_pos (r s : ℤ) : 0 < sumRadius r s := by
  obtain ⟨h1, h2⟩ := eps_div_sqrt_two_mem r s
  exact mul_pos (by positivity)
    (Real.tan_pos_of_pos_of_lt_pi_div_two h1 (by linarith [Real.pi_pos]))

/-- The radius of the tube is less than `1`. -/
theorem sumRadius_lt_one (r s : ℤ) : sumRadius r s < 1 := by
  obtain ⟨h1, h2⟩ := eps_div_sqrt_two_mem r s
  have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h1.le (by linarith [Real.pi_pos]) h2
  rw [Real.tan_pi_div_six] at h
  calc sumRadius r s < Real.sqrt 2 * (1 / Real.sqrt 3) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The bent disc lies in the open unit disc. -/
theorem norm_bendDisc_sumRadius_lt (r s : ℤ) (z : ℂ) : ‖bendDisc (sumRadius r s) z‖ < 1 :=
  (norm_bendDisc_lt (sumRadius_pos r s) z).trans (sumRadius_lt_one r s)

/-! ### The tube -/

/-- The parametrization of the tube. -/
def sumTubeFun (u v r s : ℤ) (x : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  point u v r s (Complex.exp (x.1 * Complex.I))
    ((1 - bendDisc (sumRadius r s) x.2) / (1 + bendDisc (sumRadius r s) x.2))

variable {u v r s : ℤ}

/-- The number `exp (i t)` has modulus `1`. -/
theorem norm_exp_mul_I (t : ℝ) : ‖Complex.exp (t * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

/-- The orbit coordinate on the tube is not `0`. -/
theorem sumTubeFun_orbit_ne_zero (x : ℝ × ℂ) :
    (1 - bendDisc (sumRadius r s) x.2) / (1 + bendDisc (sumRadius r s) x.2) ≠ 0 :=
  div_ne_zero (one_sub_ne_zero (norm_bendDisc_sumRadius_lt r s _))
    (one_add_ne_zero (norm_bendDisc_sumRadius_lt r s _))

/-- The parametrization of the tube is smooth. -/
theorem contMDiff_sumTubeFun : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sumTubeFun u v r s) := by
  intro x
  have hb : ContDiff ℝ ∞ fun y : ℝ × ℂ => bendDisc (sumRadius r s) y.2 :=
    (contDiff_bendDisc _).comp contDiff_snd
  have hf : ContDiff ℝ ∞ fun y : ℝ × ℂ => Complex.exp (y.1 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hz : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ =>
      (1 - bendDisc (sumRadius r s) y.2) / (1 + bendDisc (sumRadius r s) y.2)) x :=
    (contDiff_const.sub hb).contDiffAt.mul ((contDiff_const.add hb).contDiffAt.inv
      (one_add_ne_zero (norm_bendDisc_sumRadius_lt r s _)))
  exact contMDiffAt_point u v r s hf.contDiffAt.contMDiffAt hz.contMDiffAt
    (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero x)

/-- The fibre and orbit coordinates of the parametrization. -/
theorem coord_sumTubeFun (huv : u * r + v * s = 1) (x : ℝ × ℂ) :
    fibreCoord u v (sumTubeFun u v r s x) = Complex.exp (x.1 * Complex.I) ∧
      (1 - orbitCoord r s (sumTubeFun u v r s x)) / (1 + orbitCoord r s (sumTubeFun u v r s x)) =
        bendDisc (sumRadius r s) x.2 := by
  rw [sumTubeFun, fibreCoord_point huv (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero x),
    orbitCoord_point huv (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero x),
    dir_of_norm_eq_one (norm_exp_mul_I _), mobius_mobius (norm_bendDisc_sumRadius_lt r s _)]
  exact ⟨rfl, rfl⟩

/-- The parametrization of the tube has bijective differential. -/
theorem bijective_mfderiv_sumTubeFun (huv : u * r + v * s = 1) (x : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (sumTubeFun u v r s) x) := by
  set κ := sumRadius r s
  set P : ℂ × ℂ → ℝ × ℂ := fun q =>
    (x.1 + Real.arcsin (q.1 * Complex.exp (-(x.1 * Complex.I))).im,
      unbendDisc κ ((1 - q.2) / (1 + q.2)))
  obtain ⟨hf, hz⟩ := coord_sumTubeFun huv x
  have hrot : ∀ a : ℝ, (Complex.exp (a * Complex.I) * Complex.exp (-(x.1 * Complex.I))).im =
      Real.sin (a - x.1) := by
    intro a
    rw [← Complex.exp_add, show (a : ℂ) * Complex.I + -((x.1 : ℂ) * Complex.I) =
      ((a - x.1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have ha : fstCoord (sumTubeFun u v r s x) ≠ 0 :=
    point_fst_ne_zero (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero x)
  have hb : sndCoord (sumTubeFun u v r s x) ≠ 0 :=
    point_snd_ne_zero (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero x)
  have hP : ContDiffAt ℝ ∞ P
      (fibreCoord u v (sumTubeFun u v r s x), orbitCoord r s (sumTubeFun u v r s x)) := by
    have h₁ : ContDiff ℝ ∞ fun q : ℂ × ℂ => (q.1 * Complex.exp (-(x.1 * Complex.I))).im :=
      Complex.imCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
    refine (contDiffAt_const.add (ContDiffAt.comp (g := Real.arcsin) _ ?_ h₁.contDiffAt)).prodMk
      (ContDiffAt.comp (g := unbendDisc κ) _ ?_
        ((contDiff_const.sub contDiff_snd).contDiffAt.mul
          ((contDiff_const.add contDiff_snd).contDiffAt.inv ?_)))
    · show ContDiffAt ℝ ∞ Real.arcsin
        (fibreCoord u v (sumTubeFun u v r s x) * Complex.exp (-(x.1 * Complex.I))).im
      rw [hf, hrot, sub_self, Real.sin_zero]
      exact Real.contDiffAt_arcsin (by norm_num) (by norm_num)
    · show ContDiffAt ℝ ∞ (unbendDisc κ) _
      rw [hz]
      exact contDiffAt_unbendDisc (norm_bendDisc_lt (sumRadius_pos r s) _)
    · rw [sumTubeFun, orbitCoord_point huv (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero x)]
      rw [one_add_div (one_add_ne_zero (norm_bendDisc_sumRadius_lt r s _))]
      exact div_ne_zero (by ring_nf; norm_num)
        (one_add_ne_zero (norm_bendDisc_sumRadius_lt r s _))
  refine Manifold.bijective_mfderiv_of_leftInverse
    (g := fun y => P (fibreCoord u v y, orbitCoord r s y))
    ((contMDiff_sumTubeFun x).mdifferentiableAt (by simp))
    ((ContDiffAt.comp_contMDiffAt (f := fun y => (fibreCoord u v y, orbitCoord r s y)) hP
      ((contMDiffAt_fibreCoord u v ha hb).prodMk_space
        (contMDiffAt_orbitCoord r s ha hb))).mdifferentiableAt (by simp)) ?_ ?_
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show x.1 - Real.pi / 2 < x.1 by linarith [Real.pi_pos])
        (show x.1 < x.1 + Real.pi / 2 by linarith [Real.pi_pos]))] with y hy
    obtain ⟨hf', hz'⟩ := coord_sumTubeFun huv y
    simp only [P, hf', hz', hrot]
    rw [Real.arcsin_sin (by linarith [hy.1]) (by linarith [hy.2]),
      unbendDisc_bendDisc (sumRadius_pos r s)]
    simp
  · simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- A pair on the ray of the coordinates of a point gives the point. -/
theorem ofPair_eq_of_coord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a b : ℂ} {c : ℝ} (hc : 0
    < c)
    (h₁ : fstCoord x = (c : ℂ) * a) (h₂ : sndCoord x = (c : ℂ) * b) : ofPair a b = x := by
  rw [← ofPair_smul hc, ← h₁, ← h₂, ofPair_coord]

/-- The coordinates of a point of a standard torus. -/
theorem coord_of_coe_eq_torusPoint {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a b θ φ : ℝ}
    (h : (x : EuclideanSpace ℝ (Fin 4)) = torusPoint a b θ φ) :
    fstCoord x = a * Complex.exp (θ * Complex.I) ∧
      sndCoord x = b * Complex.exp (φ * Complex.I) := by
  constructor <;> apply Complex.ext <;>
    simp [fstCoord, sndCoord, h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The powers of the direction of `exp (i t)`. -/
theorem dir_exp_mul_I_zpow (t : ℝ) (m : ℤ) :
    dir (Complex.exp (t * Complex.I)) ^ m = Complex.exp (((m : ℝ) * t : ℝ) * Complex.I) := by
  rw [dir_of_norm_eq_one (norm_exp_mul_I t), ← Complex.exp_int_mul]
  push_cast
  ring_nf

/-- The points of real orbit coordinate, on the tori around the circle `b = 0`. -/
theorem coe_point_tan (t : ℝ) {α : ℝ} (hc : 0 < Real.cos α) (hα : |Real.tan α| < 1) :
    ((point u v r s (Complex.exp (t * Complex.I))
        (((1 - Real.tan α) / (1 + Real.tan α) : ℝ) : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (Real.cos (Real.pi / 4 - α)) (Real.sin (Real.pi / 4 - α)) ((r : ℝ) * t)
        ((s : ℝ) * t) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hα
  have hplus : 0 < Real.cos (Real.pi / 4 - α) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
      ← Real.tan_mul_cos hc.ne', show Real.sqrt 2 / 2 * Real.cos α +
        Real.sqrt 2 / 2 * (Real.tan α * Real.cos α) =
          Real.sqrt 2 / 2 * Real.cos α * (1 + Real.tan α) by ring]
    exact mul_pos (by positivity) (by linarith)
  have hρ : 0 < (1 - Real.tan α) / (1 + Real.tan α) := div_pos (by linarith) (by linarith)
  have hsin : Real.sin (Real.pi / 4 - α) =
      Real.cos (Real.pi / 4 - α) * ((1 - Real.tan α) / (1 + Real.tan α)) := by
    have : 1 + Real.tan α ≠ 0 := by linarith
    rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
      ← Real.tan_mul_cos hc.ne']
    field_simp
  set p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨torusPoint (Real.cos (Real.pi / 4 - α))
      (Real.sin (Real.pi / 4 - α))
    ((r : ℝ) * t) ((s : ℝ) * t), torusPoint.mem_sphere _ _ (Real.cos_sq_add_sin_sq _)⟩
  obtain ⟨e1, e2⟩ := coord_of_coe_eq_torusPoint (x := p) rfl
  refine congrArg Subtype.val (a₂ := p) ?_
  have hd : dir (((1 - Real.tan α) / (1 + Real.tan α) : ℝ) : ℂ) = 1 := by
    rw [← mul_one (((1 - Real.tan α) / (1 + Real.tan α) : ℝ) : ℂ), dir_ofReal_mul hρ,
      dir_of_norm_eq_one norm_one]
  rw [point, dir_exp_mul_I_zpow, dir_exp_mul_I_zpow, hd, one_zpow, one_zpow, mul_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine ofPair_eq_of_coord hplus e1 ?_
  rw [e2, hsin]
  push_cast
  ring

/-- The points of fibre coordinate `1` and unit orbit coordinate, on the Clifford torus. -/
theorem coe_point_circle (φ : ℝ) :
    ((point u v r s 1 (Complex.exp (φ * Complex.I)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      torusPoint (1 / Real.sqrt 2) (1 / Real.sqrt 2) (-((v : ℝ) * φ)) ((u : ℝ) * φ) := by
  set p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨torusPoint (1 / Real.sqrt 2) (1 / Real.sqrt
      2) (-((v : ℝ) * φ)) ((u : ℝ) * φ),
    torusPoint.mem_sphere _ _ (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)⟩
  obtain ⟨e1, e2⟩ := coord_of_coe_eq_torusPoint (x := p) rfl
  refine congrArg Subtype.val (a₂ := p) ?_
  rw [point, dir_of_norm_eq_one norm_one, one_zpow, one_zpow, one_mul, one_mul, dir_exp_mul_I_zpow,
    dir_exp_mul_I_zpow, norm_exp_mul_I, Complex.ofReal_one, one_mul]
  refine ofPair_eq_of_coord (c := 1 / Real.sqrt 2) (by positivity) ?_ e2
  rw [e1]
  push_cast
  ring_nf

/-- The parametrization at a real disc coordinate. -/
theorem coe_sumTubeFun_real (t : ℝ) {z : ℂ} {a : ℝ}
    (hz : bendDisc (sumRadius r s) z = (a : ℂ)) :
    (sumTubeFun u v r s (t, z) : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (Real.cos (Real.pi / 4 - Real.arctan a))
        (Real.sin (Real.pi / 4 - Real.arctan a)) ((r : ℝ) * t) ((s : ℝ) * t) := by
  have h : |a| < 1 := by
    have := norm_bendDisc_sumRadius_lt r s z
    rwa [hz, Complex.norm_real, Real.norm_eq_abs] at this
  rw [← coe_point_tan (u := u) (v := v) t (Real.cos_arctan_pos a)
    (by rwa [Real.tan_arctan]), Real.tan_arctan, sumTubeFun]
  simp only [hz]
  push_cast
  rfl

/-- The parametrization at an imaginary disc coordinate over the point of parameter `0`. -/
theorem coe_sumTubeFun_imag {z : ℂ} {a : ℝ}
    (hz : bendDisc (sumRadius r s) z = (a : ℂ) * Complex.I) :
    (sumTubeFun u v r s (0, z) : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (1 / Real.sqrt 2) (1 / Real.sqrt 2) (-((v : ℝ) * (-2 * Real.arctan a)))
        ((u : ℝ) * (-2 * Real.arctan a)) := by
  have h1 : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → 1 + (ε : ℂ) * ((a : ℂ) * Complex.I) =
      ((Real.sqrt (1 + a ^ 2) : ℝ) : ℂ) *
        Complex.exp (((ε * Real.arctan a : ℝ) : ℂ) * Complex.I) := by
    intro ε hε
    have hs : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
    apply Complex.ext <;> rcases hε with rfl | rfl <;>
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_arctan,
        Real.sin_arctan, -Complex.ofReal_arctan, -Complex.ofReal_mul, -Complex.ofReal_neg] <;>
      field_simp
  rw [← coe_point_circle (r := r) (s := s), sumTubeFun]
  simp only [hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  congr 2
  have hp := h1 1 (Or.inl rfl)
  have hm := h1 (-1) (Or.inr rfl)
  rw [Complex.ofReal_one, one_mul] at hp
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [hp, hm, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (by positivity)), ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- **The tube of the torus knot in orbit coordinates.** -/
def sumTube (h : Int.gcd s r = 1) (huv : u * r + v * s = 1) : Tube (Knot.torusKnot s r h) where
  toFun _ := sumTubeFun u v r s
  contMDiff' _ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_sumTubeFun
  periodic' _ t w := by
    simp only [sumTubeFun]
    congr 1
    rw [show (((t + 2 * Real.pi : ℝ)) : ℂ) * Complex.I =
      (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  mfderiv_injective' _ x := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (bijective_mfderiv_sumTubeFun huv x).1
  injective' _ _ t t' w w' hh := by
    obtain ⟨h1, h2⟩ := coord_sumTubeFun huv (t, w)
    obtain ⟨h3, h4⟩ := coord_sumTubeFun huv (t', w')
    rw [hh] at h1 h2
    refine ⟨Subsingleton.elim _ _, ?_, ?_⟩
    · have h5 : bendDisc (sumRadius r s) w = bendDisc (sumRadius r s) w' := h2.symm.trans h4
      rw [← unbendDisc_bendDisc (sumRadius_pos r s) w, h5,
        unbendDisc_bendDisc (sumRadius_pos r s)]
    · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h1.symm.trans h3)
      refine ⟨k, ?_⟩
      have := congrArg Complex.im hk
      simp at this
      linarith
  core' i t := Subtype.ext (by
    rw [coe_sumTubeFun_real (a := 0) t (by simp [bendDisc_zero]), TorusKnotTube.coe_torusKnot]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sqrt_div_self])

/-- The tube is given by the parametrization. -/
theorem sumTube_apply (h : Int.gcd s r = 1) (huv : u * r + v * s = 1) (i : Fin 1) (x : ℝ × ℂ) :
    sumTube h huv i x = sumTubeFun u v r s x :=
  rfl

/-- Bending the real line has derivative `κ` at `0`. -/
theorem hasDerivAt_bend_line (κ : ℝ) :
    HasDerivAt (fun x : ℝ => κ * x / Real.sqrt (1 + x ^ 2)) κ 0 := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt (by simp)
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).fun_div h1 (by simp)

/-- The tube preserves orientation. -/
theorem preservesOrientation_sumTube (h : Int.gcd s r = 1) (huv : u * r + v * s = 1) :
    (sumTube h huv).PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i => ⟨0, ?_⟩
  set κ := sumRadius r s
  set F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun y => (sumTube h huv i y : EuclideanSpace ℝ _)
  have hF : DifferentiableAt ℝ F 0 := ((sumTube h huv).contDiff_coe i).differentiable (by simp) 0
  have hb : ∀ x : ℝ, bendDisc κ (x : ℂ) = ((κ * x / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) := fun x => by
    rw [bendDisc, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_mul]
    congr 1
    ring
  have hline : ∀ (w : ℝ × ℂ) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (d : EuclideanSpace ℝ (Fin 4)),
      (∀ x : ℝ, F (x • w) = γ x) → HasDerivAt γ d 0 → fderiv ℝ F 0 w = d := by
    intro w γ d hγ hd
    refine HasDerivAt.unique (TorusKnotTube.hasDerivAt_comp_line hF w) ?_
    simpa [hγ] using hd
  have e0 : F 0 = torusPoint (1 / Real.sqrt 2) (1 / Real.sqrt 2) 0 0 := by
    show (sumTubeFun u v r s ((0 : ℝ), (0 : ℂ)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [coe_sumTubeFun_real (a := 0) 0 (by simp [bendDisc_zero])]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sqrt_div_self]
  have et : fderiv ℝ F 0 (1, 0) = torusPoint (1 / Real.sqrt 2 * r) (1 / Real.sqrt 2 * s)
      ((r : ℝ) * 0 + Real.pi / 2) ((s : ℝ) * 0 + Real.pi / 2) := by
    refine hline _ (fun t => torusPoint (1 / Real.sqrt 2) (1 / Real.sqrt 2) ((r : ℝ) * t)
      ((s : ℝ) * t)) _ (fun t => ?_) (torusPoint.hasDerivAt
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (r : ℝ))
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (s : ℝ)))
    show (sumTubeFun u v r s (t • ((1 : ℝ), (0 : ℂ))) : EuclideanSpace ℝ (Fin 4)) = _
    rw [show t • ((1 : ℝ), (0 : ℂ)) = (t, 0) by simp,
      coe_sumTubeFun_real (a := 0) t (by simp [bendDisc_zero])]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sqrt_div_self]
  have hat := (hasDerivAt_bend_line κ).arctan
  simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, div_one, mul_comm _ κ, mul_one] at hat
  have ex : fderiv ℝ F 0 (0, 1) = torusPoint (Real.sqrt 2 / 2 * κ) (-(Real.sqrt 2 / 2 * κ)) 0 0 :=
      by
    refine hline _ (fun x => torusPoint
      (Real.cos (Real.pi / 4 - Real.arctan (κ * x / Real.sqrt (1 + x ^ 2))))
      (Real.sin (Real.pi / 4 - Real.arctan (κ * x / Real.sqrt (1 + x ^ 2)))) ((r : ℝ) * 0)
      ((s : ℝ) * 0)) _ (fun x => ?_) ?_
    · show (sumTubeFun u v r s (x • ((0 : ℝ), (1 : ℂ))) : EuclideanSpace ℝ (Fin 4)) = _
      rw [show x • ((0 : ℝ), (1 : ℂ)) = (0, (x : ℂ)) by simp, coe_sumTubeFun_real 0 (hb x)]
    · refine (TorusKnotTube.hasDerivAt_torusPoint (hat.const_sub _).cos (hat.const_sub _).sin
        (hasDerivAt_const _ _) (hasDerivAt_const _ _)).congr_deriv ?_
      apply (euclidean_four_ext_iff).2
      simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have ey : fderiv ℝ F 0 (0, Complex.I) = torusPoint (1 / Real.sqrt 2 * (2 * v * κ))
      (-(1 / Real.sqrt 2 * (2 * u * κ))) (Real.pi / 2) (Real.pi / 2) := by
    refine hline _ (fun x => torusPoint (1 / Real.sqrt 2) (1 / Real.sqrt 2)
      (-((v : ℝ) * (-2 * Real.arctan (κ * x / Real.sqrt (1 + x ^ 2)))))
      ((u : ℝ) * (-2 * Real.arctan (κ * x / Real.sqrt (1 + x ^ 2))))) _ (fun x => ?_) ?_
    · show (sumTubeFun u v r s (x • ((0 : ℝ), Complex.I)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [show x • ((0 : ℝ), Complex.I) = (0, (x : ℂ) * Complex.I) by simp,
        coe_sumTubeFun_imag (a := κ * x / Real.sqrt (1 + x ^ 2)) ?_]
      rw [← hb, bendDisc, bendDisc, norm_mul, Complex.norm_I, mul_one]
      ring
    · refine (torusPoint.hasDerivAt (((hat.const_mul (-2 : ℝ)).const_mul (v : ℝ)).neg)
        ((hat.const_mul (-2 : ℝ)).const_mul (u : ℝ))).congr_deriv ?_
      apply (euclidean_four_ext_iff).2
      simp
      constructor <;> ring
  change 0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
    (![F 0, fderiv ℝ F 0 (1, 0), fderiv ℝ F 0 (0, 1), fderiv ℝ F 0 (0, Complex.I)] a) b).det
  rw [e0, et, ex, ey, Tube.det_rows]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, mul_zero, zero_add, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have huv' : (u : ℝ) * r + v * s = 1 := by exact_mod_cast huv
  have hκ := sumRadius_pos r s
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine lt_of_lt_of_eq (show 0 < κ ^ 2 by positivity) ?_
  field_simp
  nlinarith [huv', h2]

/-- The linking number of the core and the parallel of the tube is `s r`. -/
theorem sphereLinkingNumber_sumTube (h : Int.gcd s r = 1) (huv : u * r + v * s = 1) (i : Fin 1) :
    ((sumTube h huv).corePair i).sphereLinkingNumber 0 1 = s * r := by
  rw [Subsingleton.elim i 0]
  have heq : (sumTube h huv).corePair 0 = (TorusKnotTube.tube s r h 0).corePairAt 0
      (Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) (Complex.exp_ne_zero _) := by
    refine Link.ext fun j t => ?_
    fin_cases j
    · simp [Tube.corePairAt_zero]
    · simp only [Fin.mk_one, Tube.corePair_one, Tube.corePairAt_one]
      refine Subtype.ext ?_
      obtain ⟨h1, h2⟩ := eps_div_sqrt_two_mem r s
      have hσ : bendDisc (sumRadius r s) 1 =
          ((Real.tan (TorusKnotTube.eps s r / Real.sqrt 2) : ℝ) : ℂ) := by
        rw [bendDisc, sumRadius, mul_one, norm_one, one_pow, one_add_one_eq_two,
          mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.2 two_pos)]
      show (sumTubeFun u v r s (t, 1) : EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_sumTubeFun_real t hσ, Real.arctan_tan (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]), TorusKnotTube.coe_tube, TorusKnotTube.tubeFun]
      have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
      have hbend : TorusKnotTube.bend s r 0 (t, Complex.I) =
          ((TorusKnotTube.eps s r / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
        simp [TorusKnotTube.bend, SphereTube.rho, SphereTube.twist, one_add_one_eq_two]
      rw [hI, hbend]
      simp
  rw [heq, ← (Tube.corePair_isotopic_corePairAt _ 0 _).sphereLinkingNumber_eq,
    ← (Tube.abelianization_eq_meridian_zpow_iff_of_frameDet_pos _ 0
      ((Tube.preservesOrientation_sphere_iff _).1
        (TorusKnotTube.preservesOrientation_tube s r h 0) 0 (0, 0))
      ((TorusKnotTube.tube s r h 0).parallelLoop 0) ((TorusKnotTube.tube s r h 0).meridianLoop 0)
      (fun _ => rfl) (fun _ => rfl) (s * r)).1]
  have := TorusKnotTube.hasFraming_tube s r h 0
  rw [add_zero] at this
  exact this

end Manifold3.TorusKnotSum
