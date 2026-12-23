/-
The spun disc with one hole as the product of a circle and the 2-sphere.
-/
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainProfile
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The spun disc with one hole

The unit disc without an open disc of centre `(c, 0)` and radius `r` inside it is spun to
`S¹ × S²`: the direction `θ` from the centre of the hole and the height `t = z₀` on the sphere
give the point `(c, 0) + ρ θ` at the distance `ρ` which goes from `r` to the unit circle as `t`
goes from `-1` to `1`, and the other two coordinates of `z`, scaled, give the circle over it.

## Main results

* `Manifold3.GenusBound.InnerDisc.diffeomorph`: this diffeomorphism.
* `Manifold3.GenusBound.exists_oneHole_diffeomorph`: for the profile of one hole there is one
  which preserves orientation and keeps the side of the vertical line through the centre.
* `Manifold3.GenusBound.exists_oneHole_covering`: the same as a covering by `ℝ × S²`.
-/

open scoped Manifold ContDiff Topology
open Module Manifold Manifold.SpunDomain

noncomputable section

namespace Manifold3.GenusBound

/-- An open disc of centre `(c, 0)` and radius `r` inside the unit disc. -/
structure InnerDisc where
  /-- The first coordinate of the centre. -/
  c : ℝ
  /-- The radius. -/
  r : ℝ
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The disc lies inside the unit disc. -/
  abs_add_lt : |c| + r < 1

namespace InnerDisc

variable (d : InnerDisc)

/-- The defining function of the unit disc without the inner disc. -/
def annulusFun (p : Plane) : ℝ :=
  -((1 - p 0 ^ 2 - p 1 ^ 2) * ((p 0 - d.c) ^ 2 + p 1 ^ 2 - d.r ^ 2))

/-- The projection `c cos α` of the centre on the direction `u`. -/
def shift (u : ℂ) : ℝ :=
  d.c * u.re

/-- Half the chord of the unit circle through the centre in the direction `u`. -/
def halfChord (u : ℂ) : ℝ :=
  Real.sqrt (d.shift u ^ 2 + (1 - d.c ^ 2))

/-- The distance from the centre to the unit circle in the direction `u`. -/
def outer (u : ℂ) : ℝ :=
  d.halfChord u - d.shift u

/-- The distance from the centre at height `t`. -/
def rad (u : ℂ) (t : ℝ) : ℝ :=
  d.r + (d.outer u - d.r) * (1 + t) / 2

/-- The scale of the circles. -/
def scale (u : ℂ) (t : ℝ) : ℝ :=
  (d.outer u - d.r) / 2 *
    Real.sqrt ((d.halfChord u + d.shift u + d.rad u t) * (d.rad u t + d.r))

/-- The ambient form of the product parametrisation. -/
def prodMapFun (q : ℂ × Space) : Ambient :=
  (!₂[d.c + d.rad q.1 (q.2 0) * q.1.re, d.rad q.1 (q.2 0) * q.1.im],
    d.scale q.1 (q.2 0) • !₂[q.2 1, q.2 2])

/-- The centre is inside the unit disc. -/
theorem sq_c_lt_one : d.c ^ 2 < 1 := by
  have := d.abs_add_lt
  nlinarith [abs_nonneg d.c, sq_abs d.c, d.r_pos]

/-- The half chord squared. -/
theorem sq_halfChord (u : ℂ) : d.halfChord u ^ 2 = d.shift u ^ 2 + (1 - d.c ^ 2) :=
  Real.sq_sqrt (by nlinarith [d.sq_c_lt_one, sq_nonneg (d.shift u)])

/-- The half chord is positive. -/
theorem halfChord_pos (u : ℂ) : 0 < d.halfChord u :=
  Real.sqrt_pos.2 (by nlinarith [d.sq_c_lt_one, sq_nonneg (d.shift u)])

/-- The half chord exceeds the projection of the centre. -/
theorem abs_shift_lt (u : ℂ) : |d.shift u| < d.halfChord u := by
  refine lt_of_pow_lt_pow_left₀ 2 (d.halfChord_pos u).le ?_
  rw [sq_abs, d.sq_halfChord]
  linarith [d.sq_c_lt_one]

/-- In a unit direction the hole ends before the unit circle. -/
theorem r_lt_outer (u : Circle) : d.r < d.outer u := by
  have hu : |(u : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)
  have hA : |d.shift u| ≤ |d.c| := by
    rw [shift, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  suffices d.r + d.shift u < d.halfChord u by
    rw [outer]
    linarith
  by_contra hcon
  push Not at hcon
  have h2 : d.halfChord u ^ 2 ≤ (d.r + d.shift u) ^ 2 :=
    pow_le_pow_left₀ (d.halfChord_pos _).le hcon 2
  rw [d.sq_halfChord] at h2
  have h3 : (|d.c| + d.r) ^ 2 < 1 := by
    nlinarith [d.abs_add_lt, abs_nonneg d.c, d.r_pos]
  nlinarith [d.r_pos, le_abs_self (d.shift u), sq_abs d.c]

/-- Positivity of the radii and of the scale on the product. -/
theorem rad_pos (u : Circle) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    d.r ≤ d.rad u t ∧ 0 < d.scale u t ∧
      0 < (d.halfChord u + d.shift u + d.rad u t) * (d.rad u t + d.r) := by
  have hR := d.r_lt_outer u
  have hρ : d.r ≤ d.rad u t := by
    rw [rad]
    nlinarith [ht.1]
  have h2 : 0 < d.halfChord u + d.shift u + d.rad u t := by
    linarith [neg_abs_le (d.shift u), d.abs_shift_lt u, d.r_pos]
  have h3 : 0 < (d.halfChord u + d.shift u + d.rad u t) * (d.rad u t + d.r) :=
    mul_pos h2 (by linarith [d.r_pos])
  exact ⟨hρ, mul_pos (by linarith) (Real.sqrt_pos.2 h3), h3⟩

/-- The height coordinate of a point of the sphere lies in `[-1, 1]`. -/
theorem apply_zero_mem_Icc (z : Metric.sphere (0 : Space) 1) : (z : Space) 0 ∈ Set.Icc (-1 : ℝ) 1
    := by
  have h := PiLp.norm_apply_le (z : Space) 0
  rw [mem_sphere_zero_iff_norm.1 z.2, Real.norm_eq_abs] at h
  exact abs_le.1 h

/-- The two factors of the annulus function at the point at distance `ρ` in a unit direction. -/
theorem disc_mul_hole_eq (u : Circle) (ρ : ℝ) :
    d.annulusFun !₂[d.c + ρ * (u : ℂ).re, ρ * (u : ℂ).im] =
      -((d.outer u - ρ) * (d.halfChord u + d.shift u + ρ) * (ρ ^ 2 - d.r ^ 2)) := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hS := d.sq_halfChord u
  simp only [outer, annulusFun, shift] at hS ⊢
  simp
  linear_combination -(ρ ^ 2 - d.r ^ 2) * hS +
    (ρ ^ 2 * (1 - (d.c + ρ * (u : ℂ).re) ^ 2 - (ρ * (u : ℂ).im) ^ 2) -
      ρ ^ 2 * (ρ ^ 2 - d.r ^ 2)) * hu

/-- The parametrisation lands in the spun domain. -/
theorem spinFun_prodMapFun (u : Circle) (z : Metric.sphere (0 : Space) 1) :
    spinFun d.annulusFun (d.prodMapFun (u, z)) = 0 := by
  obtain ⟨-, -, hp⟩ := d.rad_pos u (apply_zero_mem_Icc z)
  have hz : (z : Space) 0 ^ 2 + (z : Space) 1 ^ 2 + (z : Space) 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq (z : Space)
    rw [mem_sphere_zero_iff_norm.1 z.2, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  simp only [spinFun, prodMapFun, disc_mul_hole_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, scale, Real.sq_sqrt hp.le]
  simp [rad]
  linear_combination ((d.outer u - d.r) / 2) ^ 2 *
    (d.halfChord u + d.shift u + (d.r + (d.outer u - d.r) * (1 + (z : Space) 0) / 2)) *
    (d.r + (d.outer u - d.r) * (1 + (z : Space) 0) / 2 + d.r) * hz

/-- The parametrisation is smooth where the square roots are. -/
theorem contDiffAt_prodMapFun (u : Circle) (z : Metric.sphere (0 : Space) 1) :
    ContDiffAt ℝ ∞ d.prodMapFun ((u : ℂ), (z : Space)) := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × Space => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × Space => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hw : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℂ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hA : ContDiff ℝ ∞ fun q : ℂ × Space => d.shift q.1 := contDiff_const.mul hre
  have hS : ContDiff ℝ ∞ fun q : ℂ × Space => d.halfChord q.1 :=
    ((hA.pow 2).add contDiff_const).sqrt fun q => by
      nlinarith [d.sq_c_lt_one, sq_nonneg (d.shift q.1)]
  have hR : ContDiff ℝ ∞ fun q : ℂ × Space => d.outer q.1 := hS.sub hA
  have hρ : ContDiff ℝ ∞ fun q : ℂ × Space => d.rad q.1 (q.2 0) :=
    contDiff_const.add (((hR.sub contDiff_const).mul (contDiff_const.add (hw 0))).div_const 2)
  have hk : ContDiffAt ℝ ∞ (fun q : ℂ × Space => d.scale q.1 (q.2 0)) ((u : ℂ), (z : Space)) :=
    ((hR.sub contDiff_const).div_const 2).contDiffAt.mul
      ((((hS.add hA).add hρ).mul (hρ.add contDiff_const)).contDiffAt.sqrt
        (d.rad_pos u (apply_zero_mem_Icc z)).2.2.ne')
  refine ContDiffAt.prodMk ?_ (hk.smul ?_) <;> refine (contDiffAt_piLp 2).2 fun i => ?_ <;>
    fin_cases i
  · simpa using (contDiff_const.add (hρ.mul hre)).contDiffAt
  · simpa using (hρ.mul him).contDiffAt
  · simpa using (hw 1).contDiffAt
  · simpa using (hw 2).contDiffAt

/-- The displacement from the centre of the hole, as a complex number. -/
def displacement (p : Plane) : ℂ :=
  ((p 0 - d.c : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I

/-- The height of a point of the spun annulus. -/
def height (p : Plane) : ℝ :=
  2 * (‖d.displacement p‖ - d.r) /
    (d.outer ((‖d.displacement p‖⁻¹ : ℝ) • d.displacement p) - d.r) - 1

/-- The inverse parametrisation, direction part. -/
def direction (q : Ambient) : ℂ :=
  (‖d.displacement q.1‖⁻¹ : ℝ) • d.displacement q.1

/-- The inverse parametrisation, sphere part. -/
def spherePart (q : Ambient) : Space :=
  !₂[d.height q.1, (d.scale (d.direction q) (d.height q.1))⁻¹ * q.2 0,
    (d.scale (d.direction q) (d.height q.1))⁻¹ * q.2 1]

/-- What the inverse does on the spun domain. -/
theorem inverse_spec {q : Ambient} (hq : spinFun d.annulusFun q = 0) :
    d.displacement q.1 ≠ 0 ∧ ‖d.direction q‖ = 1 ∧ ‖d.spherePart q‖ = 1 ∧
      d.prodMapFun (d.direction q, d.spherePart q) = q := by
  obtain ⟨p, v⟩ := q
  set ρ := ‖d.displacement p‖ with hρdef
  have hρsq : ρ ^ 2 = (p 0 - d.c) ^ 2 + p 1 ^ 2 := by
    rw [hρdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [displacement]
    ring
  have heq : d.annulusFun p + (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    simpa [spinFun, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs] using hq
  have hprod : 0 ≤ (1 - p 0 ^ 2 - p 1 ^ 2) * ((p 0 - d.c) ^ 2 + p 1 ^ 2 - d.r ^ 2) := by
    rw [annulusFun] at heq
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hρr : d.r ≤ ρ := by
    by_contra hcon
    push Not at hcon
    have h1 : ρ ^ 2 < d.r ^ 2 := pow_lt_pow_left₀ hcon (norm_nonneg _) two_ne_zero
    have h2 : |p 0 - d.c| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)])
      (norm_nonneg _)
    have h3 : p 0 ^ 2 + p 1 ^ 2 < 1 := by
      nlinarith [abs_le.1 h2, d.abs_add_lt, le_abs_self d.c, neg_abs_le d.c, abs_nonneg d.c,
        sq_abs d.c, abs_mul_abs_self (p 0 - d.c), abs_nonneg (p 0 - d.c)]
    nlinarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le d.r_pos hρr
  have hd : d.displacement p ≠ 0 := norm_pos_iff.1 hρ0
  have hn : ‖d.direction (p, v)‖ = 1 := by
    simp only [direction, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm]
    rw [← hρdef]
    exact inv_mul_cancel₀ hρ0.ne'
  set u : Circle := ⟨d.direction (p, v), mem_sphere_zero_iff_norm.2 hn⟩
  have hur : ρ * (u : ℂ).re = p 0 - d.c := by
    simp only [u, direction]
    rw [← hρdef]
    simp [displacement, hρ0.ne']
  have hui : ρ * (u : ℂ).im = p 1 := by
    simp only [u, direction]
    rw [← hρdef]
    simp [displacement, hρ0.ne']
  have hp : p = !₂[d.c + ρ * (u : ℂ).re, ρ * (u : ℂ).im] := by
    ext i
    fin_cases i <;> simp [hur, hui]
  have hfac := d.disc_mul_hole_eq u ρ
  rw [← hp] at hfac
  have hR := d.r_lt_outer u
  have hR' : 0 < d.halfChord u + d.shift u + ρ := by
    linarith [neg_abs_le (d.shift u), d.abs_shift_lt u]
  set t := d.height p with htdef
  have hrad : d.rad u t = ρ := by
    have hne : d.outer u - d.r ≠ 0 := by linarith
    rw [rad, htdef, height]
    change d.r + (d.outer u - d.r) * (1 + (2 * (ρ - d.r) / (d.outer u - d.r) - 1)) / 2 = ρ
    field_simp
    ring
  have hρR : ρ ≤ d.outer u := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 < ρ ^ 2 - d.r ^ 2 := by nlinarith [d.r_pos]
    have := mul_pos (mul_pos (sub_pos.2 hcon) hR') h1
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : ρ = d.r + (d.outer u - d.r) * (1 + t) / 2 := hrad.symm
    constructor <;> nlinarith
  obtain ⟨-, hk, hkp⟩ := d.rad_pos u ht
  have hksq : d.scale u t ^ 2 * (1 - t ^ 2) = v 0 ^ 2 + v 1 ^ 2 := by
    have h1 : d.outer u - d.r ≠ 0 := by linarith
    have h2 : ρ = d.r + (d.outer u - d.r) * (1 + t) / 2 := hrad.symm
    rw [scale, mul_pow, Real.sq_sqrt hkp.le, hrad]
    rw [hfac] at heq
    rw [show (d.outer u - ρ) = (d.outer u - d.r) * (1 - t) / 2 by rw [h2]; ring,
      show ρ ^ 2 - d.r ^ 2 = (d.outer u - d.r) * (1 + t) / 2 * (ρ + d.r) by rw [h2]; ring] at heq
    linear_combination -heq
  have hsp : ‖d.spherePart (p, v)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [spherePart, Real.norm_eq_abs, sq_abs]
    simp
    change t ^ 2 + ((d.scale u t)⁻¹ * v 0) ^ 2 + ((d.scale u t)⁻¹ * v 1) ^ 2 = 1
    field_simp
    linear_combination -hksq
  refine ⟨hd, hn, hsp, Prod.ext ?_ ?_⟩
  · change !₂[d.c + d.rad u t * (u : ℂ).re, d.rad u t * (u : ℂ).im] = p
    rw [hrad]
    exact hp.symm
  · ext i
    fin_cases i
    · change d.scale u t * ((d.scale u t)⁻¹ * v 0) = v 0
      field_simp
    · change d.scale u t * ((d.scale u t)⁻¹ * v 1) = v 1
      field_simp

/-- The inverse undoes the parametrisation. -/
theorem inverse_prodMapFun (u : Circle) (z : Metric.sphere (0 : Space) 1) :
    d.direction (d.prodMapFun (u, z)) = (u : ℂ) ∧ d.spherePart (d.prodMapFun (u, z)) = z := by
  set t := (z : Space) 0
  obtain ⟨hρ, hk, -⟩ := d.rad_pos u (apply_zero_mem_Icc z)
  have hρ0 : 0 < d.rad u t := lt_of_lt_of_le d.r_pos hρ
  have hdisp : d.displacement (d.prodMapFun (u, z)).1 = (d.rad u t : ℝ) • (u : ℂ) := by
    apply Complex.ext <;> simp [displacement, prodMapFun, t]
  have hnorm : ‖d.displacement (d.prodMapFun (u, z)).1‖ = d.rad u t := by
    rw [hdisp, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0, Circle.norm_coe, mul_one]
  have hdir : d.direction (d.prodMapFun (u, z)) = (u : ℂ) := by
    rw [direction, hnorm, hdisp, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
  refine ⟨hdir, ?_⟩
  have hh : d.height (d.prodMapFun (u, z)).1 = t := by
    have hne : d.outer u - d.r ≠ 0 := by linarith [d.r_lt_outer u]
    rw [height]
    rw [show (‖d.displacement (d.prodMapFun (u, z)).1‖⁻¹ : ℝ) •
      d.displacement (d.prodMapFun (u, z)).1 = (u : ℂ) from hdir, hnorm, rad]
    field_simp
    ring
  ext i
  fin_cases i
  · simpa [spherePart] using hh
  · change (d.scale (d.direction (d.prodMapFun (u, z))) (d.height (d.prodMapFun (u, z)).1))⁻¹ *
      (d.scale u t * (z : Space) 1) = (z : Space) 1
    rw [hdir, hh]
    field_simp [show d.scale u t ≠ 0 from hk.ne']
  · change (d.scale (d.direction (d.prodMapFun (u, z))) (d.height (d.prodMapFun (u, z)).1))⁻¹ *
      (d.scale u t * (z : Space) 2) = (z : Space) 2
    rw [hdir, hh]
    field_simp [show d.scale u t ≠ 0 from hk.ne']

/-- The inverse parametrisation is smooth on the spun domain. -/
theorem contDiffAt_inverse {q : Ambient} (hq : spinFun d.annulusFun q = 0) :
    ContDiffAt ℝ ∞ d.direction q ∧ ContDiffAt ℝ ∞ d.spherePart q := by
  obtain ⟨hd, hn, hsp, -⟩ := d.inverse_spec hq
  set u : Circle := ⟨d.direction q, mem_sphere_zero_iff_norm.2 hn⟩
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Ambient => q.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hv : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Ambient => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun q : Ambient => d.displacement q.1 :=
    (Complex.ofRealCLM.contDiff.comp ((hp 0).sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp (hp 1)).mul contDiff_const)
  have hρ : ContDiffAt ℝ ∞ (fun q : Ambient => ‖d.displacement q.1‖) q := hz.contDiffAt.norm ℝ hd
  have hu : ContDiffAt ℝ ∞ d.direction q := (hρ.inv (norm_ne_zero_iff.2 hd)).smul hz.contDiffAt
  refine ⟨hu, ?_⟩
  have hre : ContDiffAt ℝ ∞ (fun q : Ambient => (d.direction q).re) q :=
    Complex.reCLM.contDiff.contDiffAt.comp q hu
  have hA : ContDiffAt ℝ ∞ (fun q : Ambient => d.shift (d.direction q)) q := contDiffAt_const.mul
      hre
  have hS : ContDiffAt ℝ ∞ (fun q : Ambient => d.halfChord (d.direction q)) q :=
    ((hA.pow 2).add contDiffAt_const).sqrt (by
      nlinarith [d.sq_c_lt_one, sq_nonneg (d.shift (d.direction q))])
  have hR : ContDiffAt ℝ ∞ (fun q : Ambient => d.outer (d.direction q)) q := hS.sub hA
  have hne : d.outer (d.direction q) - d.r ≠ 0 := by
    have := d.r_lt_outer u
    change d.r < d.outer (d.direction q) at this
    linarith
  have hh : ContDiffAt ℝ ∞ (fun q : Ambient => d.height q.1) q :=
    (((contDiffAt_const.mul (hρ.sub contDiffAt_const))).div (hR.sub contDiffAt_const) hne).sub
      contDiffAt_const
  have hrad : ContDiffAt ℝ ∞ (fun q : Ambient => d.rad (d.direction q) (d.height q.1)) q :=
    contDiffAt_const.add (((hR.sub contDiffAt_const).mul (contDiffAt_const.add hh)).div_const 2)
  have ht : d.height q.1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have := apply_zero_mem_Icc ⟨d.spherePart q, mem_sphere_zero_iff_norm.2 hsp⟩
    simpa [spherePart] using this
  obtain ⟨-, hk, hkp⟩ := d.rad_pos u ht
  have hscale : ContDiffAt ℝ ∞ (fun q : Ambient => d.scale (d.direction q) (d.height q.1)) q :=
    ((hR.sub contDiffAt_const).div_const 2).mul
      ((((hS.add hA).add hrad).mul (hrad.add contDiffAt_const)).sqrt hkp.ne')
  have hkne : d.scale (d.direction q) (d.height q.1) ≠ 0 := hk.ne'
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [spherePart] using hh
  · simpa [spherePart] using (hscale.inv hkne).mul (hv 0).contDiffAt
  · simpa [spherePart] using (hscale.inv hkne).mul (hv 1).contDiffAt

variable {f : Plane → ℝ} (h : IsDefining f) (hf : f = d.annulusFun)

include hf in
/-- The values of the inclusion satisfy the equation of the annulus. -/
theorem spinFun_val (x : h.Carrier) : spinFun d.annulusFun (h.val x) = 0 := by
  rw [← hf]
  exact h.spinFun_val x

/-- **The spun annulus is `S¹ × S²`.** -/
def diffeomorph : (Circle × Metric.sphere (0 : Space) 1) ≃ₘ^∞⟮ModelWithCorners.prod (𝓡 1) (𝓡 2), 𝓡
    3⟯ h.Carrier where
  toFun q := h.point (d.prodMapFun (q.1, q.2)) (by rw [hf]; exact d.spinFun_prodMapFun q.1 q.2)
  invFun x :=
    (⟨d.direction (h.val x),
      mem_sphere_zero_iff_norm.2 (d.inverse_spec (d.spinFun_val h hf x)).2.1⟩,
     ⟨d.spherePart (h.val x),
      mem_sphere_zero_iff_norm.2 (d.inverse_spec (d.spinFun_val h hf x)).2.2.1⟩)
  left_inv q := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (d.inverse_prodMapFun q.1 q.2).1
    · exact (d.inverse_prodMapFun q.1 q.2).2
  right_inv x := h.val_injective (d.inverse_spec (d.spinFun_val h hf x)).2.2.2
  contMDiff_toFun := by
    have : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    refine h.contMDiff_of_comp_val fun q => ?_
    have hcirc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => (u : ℂ) := contMDiff_coe_sphere
    have hc : ContMDiff (ModelWithCorners.prod (𝓡 1) (𝓡 2)) 𝓘(ℝ, ℂ × Space) ∞
        fun q : Circle × Metric.sphere (0 : Space) 1 => ((q.1 : ℂ), (q.2 : Space)) :=
      (hcirc.comp contMDiff_fst).prodMk_space
        (contMDiff_coe_sphere.comp contMDiff_snd)
    exact ContMDiffAt.comp (g := d.prodMapFun) (f := fun q : Circle × Metric.sphere (0 : Space) 1
        => ((q.1 : ℂ), (q.2 : Space)))
      q (contMDiffAt_iff_contDiffAt.2 (d.contDiffAt_prodMapFun q.1 q.2)) (hc q)
  contMDiff_invFun := by
    have : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    refine ContMDiff.prodMk ?_ ?_
    · refine ContMDiff.codRestrict_sphere (f := fun x => d.direction (h.val x)) (fun x => ?_) _
      exact (contMDiffAt_iff_contDiffAt.2
        (d.contDiffAt_inverse (d.spinFun_val h hf x)).1).comp x (h.contMDiff_val x)
    · refine ContMDiff.codRestrict_sphere (f := fun x => d.spherePart (h.val x)) (fun x => ?_) _
      exact (contMDiffAt_iff_contDiffAt.2
        (d.contDiffAt_inverse (d.spinFun_val h hf x)).2).comp x (h.contMDiff_val x)

/-- The horizontal coordinate in the product parametrisation. -/
theorem exists_pos_diffeomorph (q : Circle × Metric.sphere (0 : Space) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ (h.val (d.diffeomorph h hf q)).1 0 - d.c = ρ * (q.1 : ℂ).re :=
  ⟨d.rad q.1 ((q.2 : Space) 0),
    lt_of_lt_of_le d.r_pos (d.rad_pos q.1 (apply_zero_mem_Icc q.2)).1,
    add_sub_cancel_left _ _⟩

end InnerDisc

/-- The hole `i` as a disc inside the unit disc. -/
def holeDisc {g : ℕ} (i : Fin g) : InnerDisc where
  c := -1 + (2 * (i : ℝ) + 1) / g
  r := 1 / (3 * (g : ℝ))
  r_pos := Surface.StandardModel.radius_pos i
  abs_add_lt := by
    have h1 := Surface.StandardModel.neg_one_lt_centre_sub_radius i
    have h2 := Surface.StandardModel.centre_add_radius_lt_one i
    rcases abs_cases (-1 + (2 * (i : ℝ) + 1) / g) with h | h <;> linarith [h.1]

/-- The profile of one hole is the defining function of its annulus. -/
theorem profileFun_singleton {g : ℕ} (i : Fin g) :
    profileFun g {i} = (holeDisc i).annulusFun := by
  funext p
  simp [profileFun, InnerDisc.annulusFun, holeDisc, Surface.StandardModel.hole]

/-- **The spun disc with one hole is `S¹ × S²`**, with orientation, so that the vertical line
through the centre of the hole becomes the two spheres over `±i`. -/
theorem exists_oneHole_diffeomorph {g : ℕ} (i : Fin g) :
    ∃ Φ : (Circle × Metric.sphere (0 : Space) 1) ≃ₘ^∞⟮ModelWithCorners.prod (𝓡 1) (𝓡 2), 𝓡 3⟯
        (isDefining_profileFun g {i}).Carrier,
      (Surface.circleOrientation.prod (sphereOrientation 2)).Preserves
        (isDefining_profileFun g {i}).orientation Φ ∧
      ∀ q, ∃ ρ : ℝ, 0 < ρ ∧
        ((isDefining_profileFun g {i}).val (Φ q)).1 0 - (-1 + (2 * (i : ℝ) + 1) / g) =
          ρ * (q.1 : ℂ).re := by
  set h := isDefining_profileFun g {i}
  set Φ := (holeDisc i).diffeomorph h (profileFun_singleton i)
  set o : Manifold.Orientation (ModelWithCorners.prod (𝓡 1) (𝓡 2)) (Circle × Metric.sphere (0 :
      Space) 1) :=
    Surface.circleOrientation.prod (sphereOrientation 2)
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : ConnectedSpace (Metric.sphere (0 : Space) 1) := Subtype.connectedSpace (isConnected_sphere
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hloc := Φ.isLocalDiffeomorph
  have hcases : o.Preserves h.orientation Φ ∨ o.Preserves (-h.orientation) Φ := by
    obtain ⟨q₀⟩ : Nonempty (Circle × Metric.sphere (0 : Space) 1) := inferInstance
    rcases Manifold.Orientation.preservesAt_or_neg o h.orientation
      ((hloc q₀).mfderivToContinuousLinearEquiv (by simp)).bijective with hq | hq
    · exact Or.inl fun q => hq.of_isPreconnected_of_isLocalDiffeomorphAt hn isPreconnected_univ
        (fun y _ => hloc y) (Set.mem_univ _) (Set.mem_univ q)
    · exact Or.inr fun q => hq.of_isPreconnected_of_isLocalDiffeomorphAt hn isPreconnected_univ
        (fun y _ => hloc y) (Set.mem_univ _) (Set.mem_univ q)
  rcases hcases with hp | hp
  · exact ⟨Φ, hp, fun q => (holeDisc i).exists_pos_diffeomorph h _ q⟩
  · let inv : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
      { toEquiv := Equiv.inv Circle
        contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
        contMDiff_invFun := contMDiff_inv (𝓡 1) ∞ }
    refine ⟨(inv.prodCongr (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : Space) 1) ∞)).trans Φ, fun q
        => ?_, fun q => ?_⟩
    · have h1 : o.PreservesAt (-o) (Prod.map inv (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : Space)
          1) ∞)) q := by
        have := Manifold.Orientation.Preserves.prodMap
          (Surface.reverses_circleOrientation_inv : Surface.circleOrientation.Preserves
            (-Surface.circleOrientation) fun z : Circle => z⁻¹)
          (Manifold.Orientation.preservesAt_id (sphereOrientation 2))
          (inv.mdifferentiable (by simp)) mdifferentiable_id q
        rwa [Manifold.Orientation.neg_prod] at this
      have h2 : (-o).PreservesAt h.orientation Φ
          (Prod.map inv (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : Space) 1) ∞) q) := by
        rw [← Manifold.Orientation.neg_neg h.orientation]
        exact Manifold.Orientation.preservesAt_neg_neg_iff.2
          (hp (Prod.map inv (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : Space) 1) ∞) q))
      exact h2.comp h1 (Φ.mdifferentiable (by simp) _)
        ((inv.prodCongr (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : Space) 1) ∞)).mdifferentiable
            (by simp) q)
    · obtain ⟨ρ, hρ, he⟩ := (holeDisc i).exists_pos_diffeomorph h (profileFun_singleton i)
        (q.1⁻¹, q.2)
      refine ⟨ρ, hρ, ?_⟩
      rw [Circle.coe_inv, Complex.inv_re, Circle.normSq_coe, div_one] at he
      exact he

/-- **The product `ℝ × S²` covers the spun disc with one hole.**  The covering preserves
orientation, and two points have the same image exactly when they have the same point of the
sphere and their heights differ by a multiple of `2 π`. -/
theorem exists_oneHole_covering {g : ℕ} (i : Fin g) :
    ∃ f : ℝ × Metric.sphere (0 : Space) 1 → (isDefining_profileFun g {i}).Carrier,
      (∀ q, IsLocalDiffeomorphAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) ∞ f q) ∧
      (∀ q, (lineOrientation.prod (sphereOrientation 2)).PreservesAt
        (isDefining_profileFun g {i}).orientation f q) ∧
      Function.Surjective f ∧
      ∀ q q', f q = f q' ↔ q.2 = q'.2 ∧ ∃ n : ℤ, q'.1 = q.1 + 2 * Real.pi * n := by
  obtain ⟨Φ, hΦ, -⟩ := exists_oneHole_diffeomorph i
  have hexp : IsLocalDiffeomorph (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (ModelWithCorners.prod (𝓡 1)
      (𝓡 2)) ∞
      (Prod.map Circle.exp (id : Metric.sphere (0 : Space) 1 → Metric.sphere (0 : Space) 1)) :=
    IsLocalDiffeomorph.prodMap isLocalDiffeomorph_circleExp
      (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : Space) 1) ∞).isLocalDiffeomorph
  refine ⟨Φ ∘ Prod.map Circle.exp id, fun q => ?_, fun q => ?_, ?_, fun q q' => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (hf := hexp q) (hg := Φ.isLocalDiffeomorph _)
  · refine (hΦ _).comp ?_ (Φ.mdifferentiable (by simp) _)
      ((hexp q).mdifferentiableAt (by simp))
    exact Manifold.Orientation.Preserves.prodMap Surface.preserves_circleExp
      (Manifold.Orientation.preservesAt_id (sphereOrientation 2))
      ((isLocalDiffeomorph_circleExp (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id q
  · intro y
    obtain ⟨t, ht⟩ := Circle.exp_surjective (Φ.symm y).1
    exact ⟨(t, (Φ.symm y).2), by simp [ht]⟩
  · rw [Function.comp_apply, Function.comp_apply,
      Function.Injective.eq_iff (f := fun x => Φ x) Φ.injective, Prod.ext_iff]
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    rw [and_comm, Circle.exp_eq_exp]
    constructor
    · rintro ⟨h2, m, hm⟩
      exact ⟨h2, -m, by push_cast; linarith⟩
    · rintro ⟨h2, m, hm⟩
      exact ⟨h2, -m, by push_cast; linarith⟩

end Manifold3.GenusBound
