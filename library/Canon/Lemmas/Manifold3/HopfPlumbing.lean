/-
The Hopf open book of the three-sphere as a plumbing onto the open book with disc pages.
-/
import Canon.Lemmas.Manifold3.SphereOpenBook
import Canon.Lemmas.Knot.StereographicOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Plumbing a Hopf band onto a disc

In the coordinates `a = i (z₁ + conj z₂) / √2`, `b = i (z₁ - conj z₂) / √2` of four-space the page
of angle zero of the positive Hopf book is `Im (b conj a) = 0`, `|b| ≤ |a|`.  Two flows carry the
hemisphere `Im b = 0 ≤ Re a` onto the part `|Im a| ≤ Re a` of that annulus, and a stereographic
chart reads the rest as a standard twisted band.

* `Manifold3.HopfPlumbing.moving`: the isotopy of the three-sphere by homeomorphisms.
* `Manifold3.HopfPlumbing.chart`: the chart.
* `Manifold3.HopfPlumbing.tilt`: the isometries that turn the standard coordinates into these.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.HopfPlumbing

open SphereBook

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The reciprocal of `√2`. -/
def r : ℝ := (Real.sqrt 2)⁻¹

/-- The square of the reciprocal of `√2`. -/
theorem r_sq : r * r = 1 / 2 := by
  rw [r, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The reciprocal of `√2` is positive. -/
theorem r_pos : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))

/-- The coordinate `a`. -/
def cA (y : E4) : ℂ := ⟨-(r * (y 1 - y 3)), r * (y 0 + y 2)⟩

/-- The coordinate `b`. -/
def cB (y : E4) : ℂ := ⟨-(r * (y 1 + y 3)), r * (y 0 - y 2)⟩

/-- The point with the coordinates `a` and `b`. -/
def fromAB (a b : ℂ) : E4 :=
  !₂[r * (a.im + b.im), -(r * (a.re + b.re)), r * (a.im - b.im), r * (a.re - b.re)]

/-- The first coordinate of the point with given coordinates. -/
@[simp] theorem cA_fromAB (a b : ℂ) : cA (fromAB a b) = a := by
  apply Complex.ext <;> simp [cA, fromAB]
  · linear_combination 2 * a.re * r_sq
  · linear_combination 2 * a.im * r_sq

/-- The second coordinate of the point with given coordinates. -/
@[simp] theorem cB_fromAB (a b : ℂ) : cB (fromAB a b) = b := by
  apply Complex.ext <;> simp [cB, fromAB]
  · linear_combination 2 * b.re * r_sq
  · linear_combination 2 * b.im * r_sq

/-- A point is recovered from its coordinates. -/
@[simp] theorem fromAB_coords (y : E4) : fromAB (cA y) (cB y) = y := by
  ext i
  fin_cases i <;> simp [cA, cB, fromAB]
  · linear_combination 2 * y 0 * r_sq
  · linear_combination 2 * y 1 * r_sq
  · linear_combination 2 * y 2 * r_sq
  · linear_combination 2 * y 3 * r_sq

/-- Two points with the same coordinates are equal. -/
theorem ext_coords {y y' : E4} (ha : cA y = cA y') (hb : cB y = cB y') : y = y' := by
  rw [← fromAB_coords y, ha, hb, fromAB_coords]

/-- The coordinates are orthonormal. -/
theorem norm_sq_coords (y : E4) : Complex.normSq (cA y) + Complex.normSq (cB y) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [cA, cB, Complex.normSq_apply]
  linear_combination 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) * r_sq

/-- The coordinates are continuous. -/
theorem continuous_coords : Continuous fun y : E4 => (cA y, cB y) := by
  have h : (fun y : E4 => (cA y, cB y)) = fun y : E4 =>
      ((-(r * (y 1 - y 3)) : ℝ) + ((r * (y 0 + y 2) : ℝ) : ℂ) * Complex.I,
        (-(r * (y 1 + y 3)) : ℝ) + ((r * (y 0 - y 2) : ℝ) : ℂ) * Complex.I) := by
    funext y
    simp only [Prod.mk.injEq]
    constructor <;> apply Complex.ext <;> simp [cA, cB]
  rw [h]
  fun_prop

/-- The point depends continuously on its coordinates. -/
theorem continuous_fromAB : Continuous fun p : ℂ × ℂ => fromAB p.1 p.2 := by
  unfold fromAB
  fun_prop

/-- The imaginary part of `z₁ z₂` in the coordinates. -/
theorem hopfFun_im (y : E4) : (hopfFun y).im = (cB y * starRingEnd ℂ (cA y)).im := by
  simp [hopfFun, cA, cB]
  linear_combination -2 * (y 0 * y 3 + y 1 * y 2) * r_sq

/-- The real part of `z₁ z₂` in the coordinates. -/
theorem hopfFun_re (y : E4) :
    (hopfFun y).re = (Complex.normSq (cA y) - Complex.normSq (cB y)) / 2 := by
  simp [hopfFun, cA, cB, Complex.normSq_apply]
  linear_combination -2 * (y 0 * y 2 - y 1 * y 3) * r_sq

/-! ### The two flows -/

/-- The least real part that the coordinates of a point of the sector allow. -/
def bound (y : E4) : ℝ :=
  max |(cA y).im| (Real.sqrt (max 0 ((cB y).re ^ 2 - (cA y).im ^ 2)))

/-- The bound is continuous. -/
theorem continuous_bound : Continuous bound := by
  have h := continuous_coords
  have h1 := Complex.continuous_im.comp h.fst
  have h2 := Complex.continuous_re.comp h.snd
  exact (continuous_abs.comp h1).max
    (Real.continuous_sqrt.comp (continuous_const.max ((h2.pow 2).sub (h1.pow 2))))

/-- The flow that adds a multiple of the bound to the real part of `a`. -/
def pushVec (s : ℝ) (y : E4) : E4 := fromAB (cA y + (s * bound y : ℝ)) (cB y)

/-- The bound does not change along the flow. -/
theorem bound_pushVec (s : ℝ) (y : E4) : bound (pushVec s y) = bound y := by
  simp [bound, pushVec]

/-- The first flow adds up. -/
theorem pushVec_pushVec (s t : ℝ) (y : E4) : pushVec s (pushVec t y) = pushVec (s + t) y := by
  rw [pushVec, bound_pushVec]
  simp only [pushVec, cA_fromAB, cB_fromAB]
  congr 1
  push_cast
  ring

/-- The first flow starts at the identity. -/
@[simp] theorem pushVec_zero (y : E4) : pushVec 0 y = y := by simp [pushVec]

/-- Coordinates of a multiple. -/
theorem coords_smul (c : ℝ) (y : E4) : cA (c • y) = c • cA y ∧ cB (c • y) = c • cB y := by
  constructor <;> apply Complex.ext <;> simp [cA, cB] <;> ring

/-- The bound is positively homogeneous. -/
theorem bound_smul {c : ℝ} (hc : 0 ≤ c) (y : E4) : bound (c • y) = c * bound y := by
  have hs : ∀ u : ℝ, Real.sqrt (max 0 (c ^ 2 * u)) = c * Real.sqrt (max 0 u) := fun u => by
    rw [show max 0 (c ^ 2 * u) = c ^ 2 * max 0 u by
        rw [mul_max_of_nonneg _ _ (sq_nonneg c), mul_zero],
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [bound, (coords_smul c y).1, (coords_smul c y).2]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [show (c * (cB y).re) ^ 2 - (c * (cA y).im) ^ 2 = c ^ 2 * ((cB y).re ^ 2 - (cA y).im ^ 2) by
    ring, hs, bound, ← mul_max_of_nonneg _ _ hc]

/-- The first flow is positively homogeneous. -/
theorem pushVec_smul (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (y : E4) :
    pushVec s (c • y) = c • pushVec s y := by
  apply ext_coords <;> simp only [pushVec, bound_smul hc, (coords_smul _ _).1, (coords_smul _ _).2,
    cA_fromAB, cB_fromAB]
  apply Complex.ext <;> simp <;> ring

/-- The first flow moves no point to the origin. -/
theorem pushVec_ne_zero (s : ℝ) {y : E4} (hy : y ≠ 0) : pushVec s y ≠ 0 := fun h => hy <| by
  have h' := congrArg (pushVec (-s)) h
  rw [pushVec_pushVec, neg_add_cancel, pushVec_zero] at h'
  rw [h', ← zero_smul ℝ (0 : E4), pushVec_smul _ le_rfl, zero_smul, zero_smul]

/-- The first flow on the sphere. -/
def push (s : ℝ) (x : S3) : S3 :=
  ⟨‖pushVec s x‖⁻¹ • pushVec s x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (pushVec_ne_zero s (ne_zero_of_mem_unit_sphere x)))])⟩

/-- The first flow on the sphere is undone by the opposite time. -/
theorem push_neg_push (s : ℝ) (x : S3) : push (-s) (push s x) = x := by
  have hn : ‖pushVec s x‖ ≠ 0 :=
    norm_ne_zero_iff.2 (pushVec_ne_zero s (ne_zero_of_mem_unit_sphere x))
  apply Subtype.ext
  simp only [push]
  rw [pushVec_smul _ (inv_nonneg.2 (norm_nonneg _)), pushVec_pushVec, neg_add_cancel, pushVec_zero,
    norm_smul, norm_inv, norm_norm, mem_sphere_zero_iff_norm.1 x.2, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hn, one_smul]

/-- The first flow is jointly continuous. -/
theorem continuous_push : Continuous fun p : ℝ × S3 => push p.1 p.2 := by
  have hy : Continuous fun p : ℝ × S3 => (p.2 : E4) := continuous_subtype_val.comp continuous_snd
  have hc := continuous_coords.comp hy
  have h : Continuous fun p : ℝ × S3 => pushVec p.1 p.2 :=
    continuous_fromAB.comp ((hc.fst.add (Complex.continuous_ofReal.comp
      (continuous_fst.mul (continuous_bound.comp hy)))).prodMk hc.snd)
  exact Continuous.subtype_mk ((h.norm.inv₀ fun p => norm_ne_zero_iff.2
    (pushVec_ne_zero p.1 (ne_zero_of_mem_unit_sphere p.2))).smul h) _

/-- An angle of `a`, exact where `|Im a| ≤ Re a` and `1 / 2 ≤ Re a`. -/
def angle (a : ℂ) : ℝ := Real.arctan (a.im / max a.re (1 / 2))

/-- The angle is continuous. -/
theorem continuous_angle : Continuous angle :=
  Real.continuous_arctan.comp (Complex.continuous_im.div
    (Complex.continuous_re.max continuous_const) fun _ =>
      (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne')

/-- The flow that turns `b` by multiples of the angle of `a`. -/
def twist (s : ℝ) (x : S3) : S3 :=
  ⟨fromAB (cA x) (Circle.exp (s * angle (cA x)) * cB x), mem_sphere_zero_iff_norm.2 (by
    have h := norm_sq_coords (fromAB (cA (x : E4)) (Circle.exp (s * angle (cA x)) * cB x))
    rw [cA_fromAB, cB_fromAB, Complex.normSq_mul, Circle.normSq_coe, one_mul, norm_sq_coords,
      mem_sphere_zero_iff_norm.1 x.2] at h
    nlinarith [norm_nonneg (fromAB (cA (x : E4)) (Circle.exp (s * angle (cA x)) * cB x))])⟩

/-- The second flow is undone by the opposite time. -/
theorem twist_neg_twist (s : ℝ) (x : S3) : twist (-s) (twist s x) = x := by
  apply Subtype.ext
  apply ext_coords <;> simp only [twist, cA_fromAB, cB_fromAB]
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  simp

/-- The second flow is jointly continuous. -/
theorem continuous_twist : Continuous fun p : ℝ × S3 => twist p.1 p.2 := by
  have hc := continuous_coords.comp ((continuous_subtype_val.comp continuous_snd) :
    Continuous fun p : ℝ × S3 => (p.2 : E4))
  exact Continuous.subtype_mk (continuous_fromAB.comp (hc.fst.prodMk
    ((continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_fst.mul (continuous_angle.comp hc.fst)))).mul hc.snd))) _

/-- The first flow at a fixed time, as a homeomorphism. -/
def pushHomeomorph (s : ℝ) : S3 ≃ₜ S3 where
  toFun := push s
  invFun := push (-s)
  left_inv := push_neg_push s
  right_inv := fun x => by simpa using push_neg_push (-s) x
  continuous_toFun := continuous_push.uncurry_left s
  continuous_invFun := continuous_push.uncurry_left (-s)

/-- The second flow at a fixed time, as a homeomorphism. -/
def twistHomeomorph (s : ℝ) : S3 ≃ₜ S3 where
  toFun := twist s
  invFun := twist (-s)
  left_inv := twist_neg_twist s
  right_inv := fun x => by simpa using twist_neg_twist (-s) x
  continuous_toFun := continuous_twist.uncurry_left s
  continuous_invFun := continuous_twist.uncurry_left (-s)

/-- The isotopy that carries the hemisphere into the Hopf annulus. -/
def moving (s : ℝ) : S3 ≃ₜ S3 := (pushHomeomorph s).trans (twistHomeomorph s)

/-- The isotopy is jointly continuous. -/
theorem continuous_moving : Continuous fun p : ℝ × S3 => moving p.1 p.2 :=
  continuous_twist.comp (continuous_fst.prodMk continuous_push)

/-- The isotopy starts at the identity. -/
theorem moving_zero : moving 0 = Homeomorph.refl S3 := by
  refine Homeomorph.ext fun x => Subtype.ext ?_
  have h : push 0 x = x := Subtype.ext (by simp [push, mem_sphere_zero_iff_norm.1 x.2])
  show ((twist 0 (push 0 x) : S3) : E4) = x
  rw [h]
  simp [twist]

/-! ### The sets -/

/-- The page of angle zero of the open book to start from: `Im b = 0 ≤ Re a`. -/
def hemisphere : Set S3 := {x | (cB x).im = 0 ∧ 0 ≤ (cA x).re}

/-- The part `|Im a| ≤ Re a` of the annulus. -/
def sector : Set S3 :=
  {x | (cB x * starRingEnd ℂ (cA x)).im = 0 ∧ Complex.normSq (cB x) ≤ Complex.normSq (cA x) ∧
    |(cA x).im| ≤ (cA x).re}

/-- The part `Re a ≤ |Im a|` of the annulus. -/
def bandSet : Set S3 :=
  {x | (cB x * starRingEnd ℂ (cA x)).im = 0 ∧ Complex.normSq (cB x) ≤ Complex.normSq (cA x) ∧
    (cA x).re ≤ |(cA x).im|}

/-- The bound is at most the real part exactly on the sector before twisting. -/
theorem bound_le_iff (y : E4) :
    bound y ≤ (cA y).re ↔
      |(cA y).im| ≤ (cA y).re ∧ (cB y).re ^ 2 ≤ Complex.normSq (cA y) := by
  rw [bound, max_le_iff]
  refine and_congr_right fun h => ?_
  rw [Real.sqrt_le_left ((abs_nonneg _).trans h), max_le_iff, Complex.normSq_apply,
    and_iff_right (sq_nonneg _)]
  constructor <;> intro h1 <;> nlinarith

/-- On the sector `|a|² ≥ 1/2` and the angle of `a` is exact. -/
theorem sector_facts {x : S3} (h1 : Complex.normSq (cB x) ≤ Complex.normSq (cA x))
    (h2 : |(cA x).im| ≤ (cA x).re) :
    1 / 2 ≤ (cA x).re ∧ (Circle.exp (angle (cA x)) : ℂ) * ‖cA x‖ = cA x := by
  have hn := norm_sq_coords (x : E4)
  rw [mem_sphere_zero_iff_norm.1 x.2, one_pow] at hn
  set a := cA (x : E4)
  have h3 : a.im ^ 2 ≤ a.re ^ 2 := sq_le_sq' (neg_le_of_abs_le h2) (le_of_abs_le h2)
  have hsq := Complex.normSq_apply a
  have hre : 1 / 2 ≤ a.re := by nlinarith [abs_nonneg a.im]
  refine ⟨hre, ?_⟩
  have hne : a ≠ 0 := fun h0 => by simp [h0] at hre; linarith
  have hang : angle a = Complex.arg a := by
    rw [angle, max_eq_left hre, Complex.arg_of_re_nonneg (by linarith),
      Real.arctan_eq_arcsin]
    congr 1
    rw [div_div, ← Real.sqrt_sq (by linarith : 0 ≤ a.re), ← Real.sqrt_mul (sq_nonneg _),
      Complex.norm_def, Complex.normSq_apply]
    congr 2
    rw [Real.sqrt_sq (by linarith : 0 ≤ a.re)]
    field_simp
  rw [hang, Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The image of the hemisphere under the isotopy is the sector. -/
theorem moving_image_hemisphere : moving 1 '' hemisphere = sector := by
  ext x
  constructor
  · rintro ⟨p, ⟨hb, ha⟩, rfl⟩
    have hn : 0 < ‖pushVec 1 p‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (pushVec_ne_zero 1 (ne_zero_of_mem_unit_sphere p)))
    set q := push 1 p
    have hq : (q : E4) = ‖pushVec 1 p‖⁻¹ • pushVec 1 p := rfl
    have hqb : (cB q).im = 0 := by
      rw [hq, (coords_smul _ _).2, pushVec, cB_fromAB, Complex.smul_im, hb, smul_zero]
    have hle : bound q ≤ (cA q).re := by
      rw [hq, bound_smul hn.le, bound_pushVec, (coords_smul _ _).1, Complex.smul_re, smul_eq_mul,
        pushVec, cA_fromAB]
      refine mul_le_mul_of_nonneg_left ?_ hn.le
      simp
      linarith
    obtain ⟨h1, h2⟩ := (bound_le_iff _).1 hle
    have h2' : Complex.normSq (cB q) ≤ Complex.normSq (cA q) := by
      rw [Complex.normSq_apply (cB q), hqb]
      nlinarith
    obtain ⟨-, hex⟩ := sector_facts h2' h1
    show twist 1 q ∈ sector
    refine ⟨?_, ?_, ?_⟩
    · simp only [twist, cA_fromAB, cB_fromAB, one_mul]
      have key : (Circle.exp (angle (cA q)) : ℂ) * cB q * starRingEnd ℂ (cA q) =
          ((‖cA q‖ * (cB q).re : ℝ) : ℂ) := by
        have hu : (Circle.exp (angle (cA q)) : ℂ) *
            starRingEnd ℂ (Circle.exp (angle (cA q)) : ℂ) = 1 := by
          rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
        have hc : cB q = ((cB q).re : ℂ) := Complex.ext (by simp) (by simp [hqb])
        have hs : starRingEnd ℂ (cA q) =
            starRingEnd ℂ (Circle.exp (angle (cA q)) : ℂ) * (‖cA q‖ : ℂ) := by
          conv_lhs => rw [← hex]
          rw [map_mul, Complex.conj_ofReal]
        rw [hs, hc]
        push_cast [-Circle.coe_exp]
        linear_combination ((cB q).re : ℂ) * (‖cA q‖ : ℂ) * hu
      rw [key, Complex.ofReal_im]
    · simpa [twist, -Circle.coe_exp] using h2'
    · simpa [twist] using h1
  · rintro ⟨hi, hn, ha⟩
    refine ⟨(moving 1).symm x, ?_, (moving 1).apply_symm_apply x⟩
    show push (-1) (twist (-1) x) ∈ hemisphere
    obtain ⟨hre, hex⟩ := sector_facts hn ha
    set q := twist (-1) x
    have hqA : cA q = cA x := by simp [q, twist]
    have hqb : (cB q).im = 0 := by
      have hpos : 0 < ‖cA x‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hre; linarith
      have key : (cB q).im * ‖cA x‖ = 0 := by
        rw [← hi]
        conv_rhs => rw [← hex]
        simp only [q, twist, cB_fromAB, neg_one_mul, Circle.exp_neg, Circle.coe_inv_eq_conj,
          map_mul, Complex.conj_ofReal]
        simp
        ring
      exact (mul_eq_zero.1 key).resolve_right hpos.ne'
    have hle : bound q ≤ (cA q).re := (bound_le_iff _).2 ⟨by rw [hqA]; exact ha, by
      have hsq : Complex.normSq (cB q) = Complex.normSq (cB x) := by
        simp [q, twist, -Circle.coe_exp]
      rw [hqA]
      rw [Complex.normSq_apply, hqb] at hsq
      nlinarith⟩
    have hn' : 0 ≤ ‖pushVec (-1) q‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    constructor
    · simp only [push, (coords_smul _ _).2, pushVec, cB_fromAB, Complex.smul_im, hqb, smul_zero]
    · simp only [push, (coords_smul _ _).1, pushVec, cA_fromAB, Complex.smul_re, smul_eq_mul]
      refine mul_nonneg hn' ?_
      simp
      linarith

/-! ### The chart -/

/-- The linear map `x ↦ fromAB (x₂ + i x₀) (-x₁ + i x₃)` composed with signs of `x₂` and `x₃`. -/
def tiltLinear (e : ℝ) : E4 →ₗ[ℝ] E4 where
  toFun x := fromAB ⟨e * x 2, x 0⟩ ⟨-x 1, e * x 3⟩
  map_add' x y := by ext i; fin_cases i <;> simp [fromAB] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [fromAB] <;> ring

/-- The change of coordinates keeps norms. -/
theorem norm_tiltLinear {e : ℝ} (he : e ^ 2 = 1) (x : E4) : ‖tiltLinear e x‖ = ‖x‖ := by
  have h := norm_sq_coords (tiltLinear e x)
  simp only [tiltLinear, LinearMap.coe_mk, AddHom.coe_mk, cA_fromAB, cB_fromAB] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine h.symm.trans ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Complex.normSq_apply]
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * he

/-- The change of coordinates, an isometry. -/
def tilt (e : ℝ) (he : e ^ 2 = 1) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv ⟨tiltLinear e, norm_tiltLinear he⟩ rfl

/-- The change of coordinates on a point. -/
theorem tilt_apply (e : ℝ) (he : e ^ 2 = 1) (x : E4) :
    tilt e he x = fromAB ⟨e * x 2, x 0⟩ ⟨-x 1, e * x 3⟩ := rfl

/-- The changes of coordinates have positive determinant. -/
theorem det_tilt_pos {e : ℝ} (he : e ^ 2 = 1) :
    0 < LinearMap.det ((tilt e he).toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((tilt e he).toLinearEquiv : E4 →ₗ[ℝ] E4) =
      !![r, 0, 0, e * r; 0, r, -(e * r), 0; r, 0, 0, -(e * r); 0, r, e * r, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, tilt_apply, fromAB] <;> ring
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have h4 : 0 < r ^ 4 := pow_pos r_pos 4
  nlinarith [he, h4]

/-- The angle of the open book to start from is the direction of `Re a + i Im b`. -/
theorem discFun_tilt (y : E4) :
    discFun (tilt 1 (one_pow 2)) y = ⟨(cA y).re, (cB y).im⟩ := by
  obtain ⟨x, rfl⟩ := (tilt 1 (one_pow 2)).surjective y
  rw [discFun, LinearIsometryEquiv.symm_apply_apply, tilt_apply, cA_fromAB, cB_fromAB]
  apply Complex.ext <;> simp

/-- The stereographic chart with the core of the band as the unit circle. -/
def chart (q : EuclideanSpace ℝ (Fin 3)) : S3 :=
  move (tilt (-1) (by norm_num)) (Knot.stereoInv q)

/-- The chart is an open embedding. -/
theorem isOpenEmbedding_chart : Topology.IsOpenEmbedding chart :=
  (move (tilt (-1) (by norm_num))).toHomeomorph.isOpenEmbedding.comp
    Knot.isOpenEmbedding_stereoInv

/-- The chart is smooth. -/
theorem contMDiff_chart : ContMDiff (𝓡 3) (𝓡 3) ∞ chart :=
  (move (tilt (-1) (by norm_num))).contMDiff.comp Knot.contMDiff_stereoInv

/-- The chart preserves orientation. -/
theorem preserves_chart :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) chart :=
  preserves_sphereDiffeomorph_comp _ (det_tilt_pos _) Knot.preserves_stereoInv
    (Knot.contMDiff_stereoInv.mdifferentiable (by simp))

/-- The width of the band. -/
abbrev width : Set ℝ := Icc (-(Real.pi / 4)) (Real.pi / 4)

/-- The sine on the width is at most `√2 / 2` in absolute value and the cosine at least that. -/
theorem width_facts {τ : ℝ} (h : τ ∈ width) :
    |Real.sin τ| ≤ Real.cos τ ∧ 0 < Real.cos τ := by
  have hpi := Real.pi_pos
  have hc : Real.cos (Real.pi / 4) ≤ Real.cos τ := by
    rw [← Real.cos_abs τ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg τ) (by linarith) (abs_le.2 h)
  have hs : |Real.sin τ| ≤ Real.sin (Real.pi / 4) := by
    refine abs_le.2 ⟨?_, Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1]) (by linarith) h.2⟩
    rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [h.2]) h.1
  rw [Real.cos_pi_div_four] at hc
  rw [Real.sin_pi_div_four] at hs
  exact ⟨hs.trans hc, lt_of_lt_of_le (by positivity) hc⟩

/-- The denominator of the band does not vanish on the width. -/
theorem den_ne_zero {φ τ : ℝ} (h : τ ∈ width) : 1 + Real.sin τ * Real.cos φ ≠ 0 := by
  obtain ⟨h1, h2⟩ := width_facts h
  have hτ := Real.sin_sq_add_cos_sq τ
  have : |Real.sin τ * Real.cos φ| < 1 := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)) ?_
    nlinarith [sq_abs (Real.sin τ), abs_nonneg (Real.sin τ)]
  linarith [neg_lt_of_abs_lt this]

/-- The angle of `a` on a point, measured from a given direction. -/
theorem exists_angle (a : ℂ) (c : ℝ) :
    ∃ θ : ℝ, a = Complex.I * (‖a‖ : ℂ) * Complex.exp ((θ + c : ℝ) * Complex.I) ∧
      θ = Complex.arg (a * Complex.exp (-((c : ℂ) * Complex.I)) / Complex.I) := by
  refine ⟨_, ?_, rfl⟩
  set z := a * Complex.exp (-((c : ℂ) * Complex.I)) / Complex.I with hz
  have hn : ‖z‖ = ‖a‖ := by
    rw [hz, norm_div, norm_mul, Complex.norm_I, div_one, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, ← hn, mul_assoc Complex.I,
    Complex.norm_mul_exp_arg_mul_I, hz, mul_div_cancel₀ _ Complex.I_ne_zero, mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end Manifold3.HopfPlumbing
