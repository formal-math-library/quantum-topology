import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Real

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilKnotTube

/-- The point `(Re a, Im a, Re b, Im b)` of `ℝ⁴` given by two complex numbers `a` and `b`. -/
def pt (a b : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[a.re, a.im, b.re, b.im]

/-- The map from pairs of complex numbers to `ℝ⁴` is continuous. -/
theorem continuous_pt : Continuous fun x : ℂ × ℂ => pt x.1 x.2 := by
  unfold pt; fun_prop

/-- The squared norm of `pt a b` is `|a|² + |b|²`. -/
theorem norm_pt_sq (a b : ℂ) : ‖pt a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [pt]
  ring

/-- The map from pairs of complex numbers to `ℝ⁴` is injective. -/
theorem pt_injective {a b a' b' : ℂ} (h : pt a b = pt a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp [pt] at h0 h1 h2 h3
  exact ⟨Complex.ext h0 h1, Complex.ext h2 h3⟩

/-- A pair `(a, b)` with `|a|² + |b|² = 1` lies on the unit sphere `S³`. -/
theorem pt_mem_sphere {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : pt a b ∈ 𝕊³ := by
  rw [mem_sphere_zero_iff_norm]
  have h' : ‖pt a b‖ ^ 2 = 1 := by rw [norm_pt_sq, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'

/-- The scale `1/√2` of the Clifford torus. -/
def k : ℝ := (√2)⁻¹

/-- The trefoil, the `(2, 3)`-curve `ζ ↦ (ζ², ζ³)/√2` of the Clifford torus in `S³`. -/
def trefoil (z : Circle) : 𝕊³ :=
  ⟨pt (k * (z : ℂ) ^ 2) (k * (z : ℂ) ^ 3), pt_mem_sphere (by
    simp only [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, k, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num)⟩

/-- The angle `θ = π/4 + y/2` of the torus through the point of the tube at `w = x + iy`. -/
def angle (w : ℂ) : ℝ := π / 4 + w.im / 2

/-- The phase `e^{ix/2}` by which the point of the tube at `w = x + iy` leaves the curve. -/
def phase (w : ℂ) : ℂ := Complex.exp ((w.re / 2 : ℝ) * Complex.I)

/-- The phase has modulus one. -/
theorem norm_phase (w : ℂ) : ‖phase w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The first coordinate `cos θ · ζ² e^{ix/2}` of the tube. -/
def tubeFst (z : Circle) (w : ℂ) : ℂ := (cos (angle w) : ℂ) * ((z : ℂ) ^ 2 * phase w)

/-- The second coordinate `sin θ · ζ³ e^{ix}` of the tube. -/
def tubeSnd (z : Circle) (w : ℂ) : ℂ := (sin (angle w) : ℂ) * ((z : ℂ) ^ 3 * phase w ^ 2)

/-- The two coordinates of the tube have squared moduli summing to one. -/
theorem norm_tube_sq (z : Circle) (w : ℂ) : ‖tubeFst z w‖ ^ 2 + ‖tubeSnd z w‖ ^ 2 = 1 := by
  simp only [tubeFst, tubeSnd, norm_mul, norm_pow, Circle.norm_coe, norm_phase, one_pow,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact cos_sq_add_sin_sq _

/-- The tube map `S¹ × D² → S³` around the trefoil. -/
def tubeFun (p : Circle × Metric.closedBall (0 : ℂ) 1) : 𝕊³ :=
  ⟨pt (tubeFst p.1 p.2) (tubeSnd p.1 p.2), pt_mem_sphere (norm_tube_sq _ _)⟩

/-- The tube map is continuous. -/
theorem continuous_tubeFun : Continuous tubeFun := by
  have hf : Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 =>
      (tubeFst p.1 p.2, tubeSnd p.1 p.2) := by
    unfold tubeFst tubeSnd angle phase; fun_prop
  exact continuous_induced_rng.2 (continuous_pt.comp hf)

/-- On the unit disc the angle of the tube lies strictly between `0` and `π/2`. -/
theorem angle_mem {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 < angle w ∧ angle w < π / 2 := by
  have h := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have := pi_gt_three
  unfold angle
  constructor <;> linarith

/-- The tube map is injective. -/
theorem tubeFun_injective : Function.Injective tubeFun := by
  rintro ⟨z, w, hw⟩ ⟨z', w', hw'⟩ h
  obtain ⟨h1, h2⟩ := pt_injective (congrArg Subtype.val h)
  simp only at h1 h2
  rw [Metric.mem_closedBall, dist_zero_right] at hw hw'
  obtain ⟨a0, a1⟩ := angle_mem hw
  obtain ⟨b0, b1⟩ := angle_mem hw'
  have hpi := pi_gt_three
  have ca : 0 < cos (angle w) := cos_pos_of_mem_Ioo ⟨by linarith, a1⟩
  have cb : 0 < cos (angle w') := cos_pos_of_mem_Ioo ⟨by linarith, b1⟩
  have hc : cos (angle w) = cos (angle w') := by
    have := congrArg norm h1
    simpa only [tubeFst, norm_mul, norm_pow, Circle.norm_coe, norm_phase, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ca, abs_of_pos cb] using this
  have ha : angle w = angle w' :=
    injOn_cos ⟨a0.le, by linarith⟩ ⟨b0.le, by linarith⟩ hc
  have him : w.im = w'.im := by unfold angle at ha; linarith
  have hcne : (cos (angle w) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ca.ne'
  have hsne : (sin (angle w) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sin_pos_of_pos_of_lt_pi a0 (by linarith)).ne'
  unfold tubeFst at h1
  unfold tubeSnd at h2
  rw [← ha] at h1 h2
  have e1 := mul_left_cancel₀ hcne h1
  have e2 := mul_left_cancel₀ hsne h2
  have hB : (z : ℂ) ^ 3 * phase w ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero z)) (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hz : (z : ℂ) = z' := by
    have : ((z : ℂ) - z') * ((z : ℂ) ^ 3 * phase w ^ 2) = 0 := by
      linear_combination ((z : ℂ) ^ 2 * phase w + (z' : ℂ) ^ 2 * phase w') * e1 - (z' : ℂ) * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hB)
  have hph : phase w = phase w' := by
    rw [hz] at e1
    exact mul_left_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero z')) e1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hph
  have hn' := congrArg Complex.im hn
  simp at hn'
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hre' := abs_le.1 ((Complex.abs_re_le_norm w').trans hw')
  have hlt : n < 1 := by
    by_contra hc'
    have : (1 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hc'
    nlinarith
  have hgt : -1 < n := by
    by_contra hc'
    have : (n : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hc'
    nlinarith
  have hn0 : n = 0 := by omega
  subst hn0
  have hr : w.re = w'.re := by simp at hn'; linarith
  exact Prod.ext (Circle.ext hz) (Subtype.ext (Complex.ext hr him))

/-- The scale `1/√2` is `√2/2`. -/
theorem k_eq : k = √2 / 2 := by
  rw [k]
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  linarith

/-- The great circle `ζ ↦ (Re ζ, Im ζ, 0, 0)` of `S³`, the plane circle `x₂ = x₃ = 0`: the model
of the unknot. -/
def greatCircle (ζ : Circle) : 𝕊³ :=
  ⟨!₂[(ζ : ℂ).re, (ζ : ℂ).im, 0, 0], by
    have hζ := Circle.normSq_coe ζ
    rw [Complex.normSq_apply] at hζ
    have h : ‖(!₂[(ζ : ℂ).re, (ζ : ℂ).im, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp
      linear_combination hζ
    exact mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h)⟩

end TrefoilKnotTube
