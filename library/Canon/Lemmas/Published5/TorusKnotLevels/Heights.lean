/-
Two height functions on the exterior of a torus knot, and their level surfaces.
-/
import Canon.Lemmas.Published5.TorusKnotLevels.Exterior
import Canon.Lemmas.Published5.TubeLevel

/-!
# Two height functions on the exterior of a torus knot

The knot consists of the points `(z, z²) / √2` of the unit sphere of `ℂ²`.  The imaginary part of
the second coordinate `b` is a height function on the sphere.  Its level sphere at height `0` crosses
the knot at the four points with `z⁴ = 1`.  The Clifford torus, where `|b|² - |a|²` vanishes,
contains the knot and leaves an annulus in the exterior.

## Main definitions and results

* `Published5.TorusKnotLevels.sphereHeight`, `Published5.TorusKnotLevels.annulusHeight`: the two
  functions on the exterior.
* `Published5.TorusKnotLevels.isProperSubmanifold_sphereHeight`,
  `Published5.TorusKnotLevels.isProperSubmanifold_annulusHeight`: their zeros are properly embedded
  surfaces.
* `Published5.TorusKnotLevels.exists_transverse_chart`: the two surfaces are transverse.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.TorusKnotLevels

theorem im_snd_tube (s : ℝ) (w : ℂ) :
    (snd (tube (Circle.exp s, w))).im = Real.sin ((π + w.im) / 4) * Real.sin (2 * s) := by
  have h : (((Circle.exp s) ^ 2 : Circle) : ℂ) = Complex.exp ((2 * s : ℝ) * Complex.I) := by
    rw [sq, ← Circle.exp_add, ← two_mul, Circle.coe_exp]
  rw [tube, snd_ofTorus]
  simp only [h]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem norm_sq_sub_tube (p : Circle × ℂ) :
    ‖snd (tube p)‖ ^ 2 - ‖fst (tube p)‖ ^ 2 = Real.sin (p.2.im / 2) := by
  rw [tube, snd_ofTorus, fst_ofTorus, norm_sq_mul_circle, norm_sq_mul_circle]
  have h : p.2.im / 2 = 2 * ((π + p.2.im) / 4) - π / 2 := by ring
  rw [h, Real.sin_sub_pi_div_two, Real.cos_two_mul']
  ring

/-- Every point off the two circles where a complex coordinate vanishes is an image under `tube`. -/
theorem exists_tube_eq {x : Sphere} (h₁ : fst x ≠ 0) (h₂ : snd x ≠ 0) :
    ∃ (s : ℝ) (w : ℂ), |w.im| < π ∧ x = tube (Circle.exp s, w) := by
  have hx : x ∈ torusCoord.target := ⟨h₁, h₂⟩
  have h3 : torusCoord (torusCoord.symm x) = x := torusCoord.right_inv hx
  have h4 : (torusCoord.symm x).2 ∈ Ioo 0 (π / 2) := torusCoord.map_target hx
  obtain ⟨⟨⟨α, β⟩, φ⟩, hq⟩ : ∃ q, q = torusCoord.symm x := ⟨_, rfl⟩
  rw [← hq] at h3 h4
  obtain ⟨u, rfl⟩ := Circle.exp_surjective α
  obtain ⟨v, rfl⟩ := Circle.exp_surjective β
  have h5 : φ ∈ Ioo 0 (π / 2) := h4
  refine ⟨v / 2, (u - v / 2 : ℝ) + (4 * φ - π : ℝ) * Complex.I, ?_, ?_⟩
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [abs_lt]
    constructor <;> linarith [h5.1, h5.2]
  · rw [← h3]
    show ofTorus _ = tube _
    simp only [tube, Complex.add_re, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, sub_self]
    rw [sq, ← Circle.exp_add, ← Circle.exp_add]
    congr 3
    · congr 1
      ring
    · congr 1
      ring
    · ring

/-- The boundary torus of the exterior, as the whole boundary. -/
def boundaryTorus : Circle × Circle ≃ₜ boundary 3 Exterior := isTube_tube.boundaryTorus boundary_sphere

theorem sin_angle_pos {h : ℝ} (hh : |h| < π) : 0 < Real.sin ((π + h) / 4) := by
  have h1 := abs_lt.1 hh
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Near a zero of `sin (2 s)` there is no other. -/
theorem sin_two_mul_add_eq_zero_iff {s a : ℝ} (hs : Real.sin (2 * s) = 0) (ha : |a| < 1) :
    Real.sin (2 * (s + a)) = 0 ↔ a = 0 := by
  have hc : Real.cos (2 * s) ≠ 0 := fun hc => by
    have := Real.sin_sq_add_cos_sq (2 * s)
    rw [hs, hc] at this
    norm_num at this
  have h1 := abs_lt.1 ha
  have h3 := Real.pi_gt_three
  rw [mul_add, Real.sin_add, hs, zero_mul, zero_add, mul_eq_zero, or_iff_right hc]
  rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Near a zero of `sin ψ` there is no other. -/
theorem sin_add_eq_zero_iff {ψ b : ℝ} (hψ : Real.sin ψ = 0) (hb : |b| < 1) :
    Real.sin (ψ + b) = 0 ↔ b = 0 := by
  have hc : Real.cos ψ ≠ 0 := fun hc => by
    have := Real.sin_sq_add_cos_sq ψ
    rw [hψ, hc] at this
    norm_num at this
  have h1 := abs_lt.1 hb
  have h3 := Real.pi_gt_three
  rw [Real.sin_add, hψ, zero_mul, zero_add, mul_eq_zero, or_iff_right hc]
  exact Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)

theorem sphere_height_iff {s : ℝ} {w : ℂ} (hw : |w.im| < π) :
    (snd (tube (Circle.exp s, w))).im = 0 ↔ Real.sin (2 * s) = 0 := by
  rw [im_snd_tube, mul_eq_zero, or_iff_right (sin_angle_pos hw).ne']

theorem annulus_height_iff {p : Circle × ℂ} (hp : |p.2.im| < π) :
    ‖snd (tube p)‖ ^ 2 - ‖fst (tube p)‖ ^ 2 = 0 ↔ p.2.im = 0 := by
  have h1 := abs_lt.1 hp
  rw [norm_sq_sub_tube, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

theorem abs_im_exp_lt {r : ℝ} (hr : r < Real.log (3 / 2)) (ψ : ℝ) :
    |(Complex.exp ((r : ℂ) + (ψ : ℝ) * Complex.I)).im| < π := by
  have h : ‖Complex.exp ((r : ℂ) + (ψ : ℝ) * Complex.I)‖ < 3 / 2 := by
    rw [Complex.norm_exp]
    simpa using (Real.lt_log_iff_exp_lt (by norm_num)).1 hr
  linarith [Complex.abs_im_le_norm (Complex.exp ((r : ℂ) + (ψ : ℝ) * Complex.I)), Real.pi_gt_three]

theorem im_exp_eq_zero_iff (r ψ : ℝ) :
    (Complex.exp ((r : ℂ) + (ψ : ℝ) * Complex.I)).im = 0 ↔ Real.sin ψ = 0 := by
  rw [Complex.exp_im]
  simp [Real.exp_ne_zero]

/-- At a point of both surfaces on the boundary torus there is a chart in which they are coordinate
planes; the same chart serves for either surface. -/
theorem exists_chart_boundary (s ψ : ℝ) :
    ∃ Φ : OpenPartialHomeomorph Exterior (EuclideanHalfSpace 3),
      torus (Circle.exp s, Circle.exp ψ) ∈ Φ.source ∧
      (Real.sin (2 * s) = 0 → ∀ y ∈ Φ.source, (snd (y : Sphere)).im = 0 ↔ (Φ y).1 1 = 0) ∧
      (Real.sin ψ = 0 → ∀ y ∈ Φ.source,
        ‖snd (y : Sphere)‖ ^ 2 - ‖fst (y : Sphere)‖ ^ 2 = 0 ↔ (Φ y).1 2 = 0) := by
  obtain ⟨Φ, hΦ, h⟩ := isTube_tube.exists_chart_torus s ψ
  refine ⟨Φ, hΦ, fun hs y hy => ?_, fun hψ y hy => ?_⟩
  · obtain ⟨r, a, b, ha, hb, hr, hy', hv⟩ := h y hy
    rw [hy', hv, sphere_height_iff (abs_im_exp_lt hr _), sin_two_mul_add_eq_zero_iff hs ha]
    rfl
  · obtain ⟨r, a, b, ha, hb, hr, hy', hv⟩ := h y hy
    rw [hy', hv, annulus_height_iff (abs_im_exp_lt hr _), im_exp_eq_zero_iff,
      sin_add_eq_zero_iff hψ hb]
    rfl

/-- At a point off the boundary torus and off the two circles where a complex coordinate vanishes
there is a chart in which the two surfaces are coordinate planes, if they contain the point. -/
theorem exists_chart_off_boundary {x : Exterior} (hx : (x : Sphere) ∉ closedTube)
    (h₁ : fst (x : Sphere) ≠ 0) (h₂ : snd (x : Sphere) ≠ 0)
    (hQ : ‖snd (x : Sphere)‖ ^ 2 - ‖fst (x : Sphere)‖ ^ 2 = 0) :
    ∃ Φ : OpenPartialHomeomorph Exterior (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ((snd (x : Sphere)).im = 0 → ∀ y ∈ Φ.source, (snd (y : Sphere)).im = 0 ↔ (Φ y).1 1 = 0) ∧
      ∀ y ∈ Φ.source, ‖snd (y : Sphere)‖ ^ 2 - ‖fst (y : Sphere)‖ ^ 2 = 0 ↔ (Φ y).1 2 = 0 := by
  obtain ⟨s, w, hw, hxw⟩ := exists_tube_eq h₁ h₂
  have hw0 : w.im = 0 := (annulus_height_iff (p := (Circle.exp s, w)) hw).1 (hxw ▸ hQ)
  obtain ⟨Φ, hΦ, h⟩ := exists_chart_interior s hw (hxw ▸ hx) hxw
  have him : ∀ t c : ℝ, (w + ((t - 1 : ℝ) : ℂ) + (c : ℝ) * Complex.I).im = c := fun t c => by
    simp [hw0]
  have hcπ : ∀ {c : ℝ}, |c| < 1 → |c| < π := fun hc => by linarith [Real.pi_gt_three]
  refine ⟨Φ, hΦ, fun hP y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨t, a, c, ha, hc, hy', hv⟩ := h y hy
    have hs : Real.sin (2 * s) = 0 := (sphere_height_iff hw).1 (hxw ▸ hP)
    rw [hy', hv, sphere_height_iff (by rw [him]; exact hcπ hc), sin_two_mul_add_eq_zero_iff hs ha]
    rfl
  · obtain ⟨t, a, c, ha, hc, hy', hv⟩ := h y hy
    rw [hy', hv, annulus_height_iff (by rw [him]; exact hcπ hc), him]
    rfl

theorem sign_mul_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : SignType.sign (a * b) = SignType.sign b := by
  rw [sign_mul, sign_pos ha, one_mul]

theorem sign_mul_sin {c s : ℝ} (hs : |s| < π) :
    SignType.sign (c * Real.sin s) = SignType.sign (c * s) := by
  have h := abs_lt.1 hs
  rw [sign_mul, sign_mul]
  congr 1
  rcases lt_trichotomy s 0 with h0 | rfl | h0
  · rw [sign_neg h0, sign_neg (Real.sin_neg_of_neg_of_neg_pi_lt h0 h.1)]
  · rw [Real.sin_zero]
  · rw [sign_pos h0, sign_pos (Real.sin_pos_of_pos_of_lt_pi h0 h.2)]

theorem abs_im_circle_lt (w : Circle) : |(w : ℂ).im| < π := by
  linarith [Complex.abs_im_le_norm (w : ℂ), Circle.norm_coe w, Real.pi_gt_three]

theorem cos_ne_zero_of_sin_eq_zero {t : ℝ} (h : Real.sin t = 0) : Real.cos t ≠ 0 := fun hc => by
  have := Real.sin_sq_add_cos_sq t
  rw [h, hc] at this
  norm_num at this

theorem norm_sq_vector (q : ℝ × ℝ × ℝ) : ‖vector q‖ ^ 2 = q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- The great sphere `im b = 0` as the unit sphere of `ℝ³`. -/
def greatSphere : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ {x : Sphere | (snd x).im = 0} where
  toFun y := ⟨Complex.spherePair ⟨y.1 0, y.1 1⟩ ⟨y.1 2, 0⟩ (by
    have h : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
    linarith), rfl⟩
  invFun x := ⟨vector ((fst x).re, (fst x).im, (snd x).re), by
    have h1 : ‖vector ((fst x).re, (fst x).im, (snd x).re)‖ ^ 2 = 1 := by
      have h := norm_sq_add x
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        show (snd x).im = 0 from x.2] at h
      rw [norm_sq_vector]
      linarith
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h1, one_pow]⟩
  left_inv y := Subtype.ext (vector.apply_symm_apply y.1)
  right_inv x := Subtype.ext (ext rfl (Complex.ext rfl x.2.symm))
  continuous_toFun := by
    refine Continuous.subtype_mk (Complex.continuous_spherePair _ ?_ ?_) _
    · exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (y.1 0, y.1 1))
    · exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (y.1 2, (0 : ℝ)))
  continuous_invFun := by
    have h1 := continuous_fst'.comp (continuous_subtype_val (p := fun x : Sphere => (snd x).im = 0))
    have h2 := continuous_snd'.comp (continuous_subtype_val (p := fun x : Sphere => (snd x).im = 0))
    exact Continuous.subtype_mk (vector.continuous.comp ((Complex.continuous_re.comp h1).prodMk
      ((Complex.continuous_im.comp h1).prodMk (Complex.continuous_re.comp h2)))) _

/-- The great sphere `im b = 0` is an embedded surface. -/
theorem isProperSubmanifold_greatSphere : IsProperSubmanifold 3 2 {x : Sphere | (snd x).im = 0} := by
  have h := TopManifold.isProperSubmanifold_greatSphere (n := 3) (k := 2) (by norm_num)
  have hG : {y : Sphere | ∀ j : Fin (3 + 1), 2 + 1 ≤ (j : ℕ) →
      (y : EuclideanSpace ℝ (Fin (3 + 1))) j = 0} = {y : Sphere | (snd y).im = 0} := by
    ext y
    constructor
    · exact fun hy => hy 3 le_rfl
    · intro hy j hj
      have h3 : j = 3 := by
        apply Fin.ext
        have := j.2
        show (j : ℕ) = 3
        omega
      rw [h3]
      exact hy
  rwa [hG] at h

/-- The height `im b` on the exterior. -/
def sphereHeight : C(Exterior, ℝ) :=
  ⟨fun x => (snd (x : Sphere)).im,
    Complex.continuous_im.comp (continuous_snd'.comp continuous_subtype_val)⟩

/-- The height `|b|² - |a|²` on the exterior. -/
def annulusHeight : C(Exterior, ℝ) :=
  ⟨fun x => ‖snd (x : Sphere)‖ ^ 2 - ‖fst (x : Sphere)‖ ^ 2,
    ((continuous_snd'.comp continuous_subtype_val).norm.pow 2).sub
      ((continuous_fst'.comp continuous_subtype_val).norm.pow 2)⟩

theorem sphereHeight_torus_iff (s : ℝ) (w : Circle) :
    sphereHeight (torus (Circle.exp s, w)) = 0 ↔ Real.sin (2 * s) = 0 :=
  sphere_height_iff (abs_im_circle_lt w)

theorem annulusHeight_torus_iff (z : Circle) (ψ : ℝ) :
    annulusHeight (torus (z, Circle.exp ψ)) = 0 ↔ Real.sin ψ = 0 := by
  have h := annulus_height_iff (p := (z, (Circle.exp ψ : ℂ))) (abs_im_circle_lt _)
  rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h

/-- The sign of `im b` near a point of the knot where it vanishes. -/
theorem sign_im_snd_tube {s : ℝ} (hs : Real.sin (2 * s) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : ℂ, |w.im| < π →
      SignType.sign (snd (tube (Circle.exp s * Circle.exp t, w))).im =
        SignType.sign (Real.cos (2 * s) * t) := by
  have hU : {t : ℝ | |2 * t| < π} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using Real.pi_pos)
  filter_upwards [hU] with t ht w hw
  rw [← Circle.exp_add, im_snd_tube, sign_mul_of_pos (sin_angle_pos hw), mul_add, Real.sin_add, hs,
    zero_mul, zero_add, sign_mul_sin ht, mul_left_comm, sign_mul_of_pos two_pos]

/-- The sign of the height `im b` near a point of the knot at height `0`. -/
theorem sign_sphereHeight {s : ℝ} (hs : Real.sin (2 * s) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : Circle,
      SignType.sign (sphereHeight (torus (Circle.exp s * Circle.exp t, w))) =
        SignType.sign (Real.cos (2 * s) * t) :=
  (sign_im_snd_tube hs).mono fun _ ht w => ht w (abs_im_circle_lt w)

/-- The sign of the height `|b|² - |a|²` near a boundary circle of the annulus. -/
theorem sign_annulusHeight {ψ : ℝ} (hψ : Real.sin ψ = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : Circle,
      SignType.sign (annulusHeight (torus (z, Circle.exp ψ * Circle.exp t))) =
        SignType.sign (Real.cos ψ * t) := by
  have hU : {t : ℝ | |t| < π} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using Real.pi_pos)
  filter_upwards [hU] with t ht z
  show SignType.sign (‖snd (tube (z, ((Circle.exp ψ * Circle.exp t : Circle) : ℂ)))‖ ^ 2 -
    ‖fst (tube (z, ((Circle.exp ψ * Circle.exp t : Circle) : ℂ)))‖ ^ 2) = _
  have him : ((Circle.exp ψ * Circle.exp t : Circle) : ℂ).im = Real.cos ψ * Real.sin t := by
    rw [← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add, hψ, zero_mul,
      zero_add]
  have h2 : |((Circle.exp ψ * Circle.exp t : Circle) : ℂ).im / 2| < π := by
    rw [abs_div, abs_two]
    linarith [abs_im_circle_lt (Circle.exp ψ * Circle.exp t), Real.pi_pos]
  rw [norm_sq_sub_tube, ← one_mul (Real.sin _), sign_mul_sin h2, one_mul, him, div_eq_inv_mul,
    sign_mul_of_pos (by norm_num), sign_mul_sin ht]

/-- At each zero on the boundary torus the height `im b` changes its sign across a circle. -/
theorem crosses_sphereHeight (p : Circle × Circle) (hp : sphereHeight (boundaryTorus p) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign
      (sphereHeight (boundaryTorus (p.1 * Circle.exp s, w))) = SignType.sign (c * s) := by
  obtain ⟨z, w⟩ := p
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have hs := (sphereHeight_torus_iff s w).1 hp
  exact ⟨Real.cos (2 * s), cos_ne_zero_of_sin_eq_zero hs, sign_sphereHeight hs⟩

/-- The boundary torus with its two coordinates exchanged. -/
def exchangedTorus : Circle × Circle ≃ₜ boundary 3 Exterior :=
  (Homeomorph.prodComm _ _).trans boundaryTorus

/-- At each zero on the boundary torus the height `|b|² - |a|²` changes its sign across a circle. -/
theorem crosses_annulusHeight (p : Circle × Circle) (hp : annulusHeight (exchangedTorus p) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign
      (annulusHeight (exchangedTorus (p.1 * Circle.exp s, w))) = SignType.sign (c * s) := by
  obtain ⟨w, z⟩ := p
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
  have hψ := (annulusHeight_torus_iff z ψ).1 hp
  exact ⟨Real.cos ψ, cos_ne_zero_of_sin_eq_zero hψ, sign_annulusHeight hψ⟩

theorem fst_ne_zero_of_annulusHeight {x : Exterior} (hx : annulusHeight x = 0) :
    fst (x : Sphere) ≠ 0 := fun h0 => by
  have hQ : ‖snd (x : Sphere)‖ ^ 2 - ‖fst (x : Sphere)‖ ^ 2 = 0 := hx
  have hn := norm_sq_add (x : Sphere)
  rw [h0, norm_zero] at hQ hn
  nlinarith

theorem snd_ne_zero_of_annulusHeight {x : Exterior} (hx : annulusHeight x = 0) :
    snd (x : Sphere) ≠ 0 := fun h0 => by
  have hQ : ‖snd (x : Sphere)‖ ^ 2 - ‖fst (x : Sphere)‖ ^ 2 = 0 := hx
  have hn := norm_sq_add (x : Sphere)
  rw [h0, norm_zero] at hQ hn
  nlinarith

theorem abs_im_lt_of_norm_lt {w : ℂ} (hw : ‖w‖ < 3 / 2) : |w.im| < π := by
  linarith [Complex.abs_im_le_norm w, Real.pi_gt_three]

/-- The torus knot crosses the great sphere `im b = 0` in meridian discs. -/
theorem crosses_greatSphere : IsTube.Crosses tube (3 / 2) fun x => (snd x).im := by
  rintro ⟨z, w⟩ hw h0
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have hs := (sphere_height_iff (abs_im_lt_of_norm_lt hw)).1 h0
  exact ⟨Real.cos (2 * s), cos_ne_zero_of_sin_eq_zero hs,
    (sign_im_snd_tube hs).mono fun _ ht w hw => ht w (abs_im_lt_of_norm_lt hw)⟩

/-- The point `1` of the torus knot has height `0`. -/
theorem exists_greatSphere_crossing : ∃ z, (snd (tube (z, 0))).im = 0 :=
  ⟨Circle.exp 0, (sphere_height_iff (by simpa using Real.pi_pos)).2 (by simp)⟩

/-- The zeros of the height `im b` form a properly embedded surface. -/
theorem isProperSubmanifold_sphereHeight : IsProperSubmanifold 3 2 {x | sphereHeight x = 0} :=
  isTube_tube.isProperSubmanifold_exterior boundary_sphere isProperSubmanifold_greatSphere
    crosses_greatSphere

/-- The zeros of the height `im b` form a compact connected planar surface. -/
theorem isPlanar_sphereHeight : IsCompact {x | sphereHeight x = 0} ∧ IsConnected {x | sphereHeight x = 0} ∧
    ∃ f : {x | sphereHeight x = 0} → ℂ, IsEmbedding f :=
  isTube_tube.isPlanar_exterior isProperSubmanifold_greatSphere.2.1 greatSphere.symm
    exists_greatSphere_crossing crosses_greatSphere

/-- The zeros of the height `|b|² - |a|²` form a properly embedded surface. -/
theorem isProperSubmanifold_annulusHeight : IsProperSubmanifold 3 2 {x | annulusHeight x = 0} := by
  refine isProperSubmanifold_of_forall_chart
    (isClosed_eq annulusHeight.continuous continuous_const) fun x hx => Or.inr ?_
  by_cases hxt : (x : Sphere) ∈ closedTube
  · obtain ⟨⟨z, w⟩, rfl⟩ := (isTube_tube.mem_range_torus_iff x).2 hxt
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨Φ, hΦ, -, h⟩ := exists_chart_boundary s ψ
    exact ⟨Φ, hΦ, h ((annulusHeight_torus_iff _ ψ).1 hx)⟩
  · obtain ⟨Φ, hΦ, -, h⟩ := exists_chart_off_boundary hxt (fst_ne_zero_of_annulusHeight hx)
      (snd_ne_zero_of_annulusHeight hx) hx
    exact ⟨Φ, hΦ, h⟩

/-- Near a common point the two surfaces are coordinate planes of one chart. -/
theorem exists_transverse_chart {x : Exterior} (hP : sphereHeight x = 0) (hQ : annulusHeight x = 0) :
    ∃ Φ : OpenPartialHomeomorph Exterior (EuclideanHalfSpace 3), x ∈ Φ.source ∧ ∀ y ∈ Φ.source,
      (sphereHeight y = 0 ↔ (Φ y).1 1 = 0) ∧ (annulusHeight y = 0 ↔ (Φ y).1 2 = 0) := by
  by_cases hxt : (x : Sphere) ∈ closedTube
  · obtain ⟨⟨z, w⟩, rfl⟩ := (isTube_tube.mem_range_torus_iff x).2 hxt
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨Φ, hΦ, h1, h2⟩ := exists_chart_boundary s ψ
    exact ⟨Φ, hΦ, fun y hy => ⟨h1 ((sphereHeight_torus_iff s _).1 hP) y hy,
      h2 ((annulusHeight_torus_iff _ ψ).1 hQ) y hy⟩⟩
  · obtain ⟨Φ, hΦ, h1, h2⟩ := exists_chart_off_boundary hxt (fst_ne_zero_of_annulusHeight hQ)
      (snd_ne_zero_of_annulusHeight hQ) hQ
    exact ⟨Φ, hΦ, fun y hy => ⟨h1 hP y hy, h2 y hy⟩⟩

end Published5.TorusKnotLevels
