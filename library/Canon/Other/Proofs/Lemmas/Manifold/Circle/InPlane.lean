import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The unit circle in the coordinate plane

The coordinates of the points of the unit circle form a smooth embedding: near a point the angle
and the logarithm of the modulus straighten it.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- The coordinates of a point of the unit circle. -/
def circleCoords (z : Circle) : Fin 2 → ℝ := ![(z : ℂ).re, (z : ℂ).im]

/-- The complex number with the given coordinates. -/
def complexOfCoords (w : Fin 2 → ℝ) : ℂ := (w 0 : ℂ) + (w 1 : ℂ) * Complex.I

theorem complexOfCoords_re_im (z : ℂ) : complexOfCoords ![z.re, z.im] = z := by
  simp [complexOfCoords, Complex.re_add_im]

theorem re_im_complexOfCoords (w : Fin 2 → ℝ) :
    ![(complexOfCoords w).re, (complexOfCoords w).im] = w := by
  funext i; fin_cases i <;> simp [complexOfCoords]

theorem contDiff_complexOfCoords : ContDiff ℝ ∞ complexOfCoords := by
  unfold complexOfCoords
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 2)))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))).mul contDiff_const)

/-- The angle from `q`, as a chart of the circle. -/
def angleChart (q : Circle) : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)) where
  toFun z := WithLp.toLp 2 fun _ ↦ (Complex.log (z * ((q⁻¹ : Circle) : ℂ))).im
  invFun u := q * Circle.exp (u 0)
  source := {z | ((z : ℂ) * ((q⁻¹ : Circle) : ℂ)) ∈ Complex.slitPlane}
  target := {u | u 0 ∈ Ioo (-Real.pi) Real.pi}
  map_source' z hz := ⟨Complex.neg_pi_lt_log_im _, (Complex.log_im_le_pi _).lt_of_ne (by
    rw [Complex.log_im]; exact (Complex.mem_slitPlane_iff_arg.1 hz).1)⟩
  map_target' u hu := by
    show ((q * Circle.exp (u 0) : Circle) : ℂ) * ((q⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [Circle.coe_mul, Circle.coe_inv, mul_right_comm, mul_inv_cancel₀ q.coe_ne_zero, one_mul,
      Circle.coe_exp, Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [Complex.arg_exp, toIocMod_eq_self _ |>.2]
    · simpa using hu.2.ne
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, Set.mem_Ioc]
      exact ⟨hu.1, hu.2.le.trans_eq (by ring)⟩
  left_inv' z hz := by
    apply Circle.ext
    simp only [Circle.coe_mul, Circle.coe_exp, Complex.log_im]
    have h : ((Complex.arg ((z : ℂ) * ((q⁻¹ : Circle) : ℂ)) : ℝ) : ℂ) * Complex.I =
        Complex.log ((z : ℂ) * ((q⁻¹ : Circle) : ℂ)) := by
      refine Complex.ext ?_ ?_ <;> simp [Complex.log_re, Complex.log_im, Circle.norm_coe]
    rw [h, Complex.exp_log (mul_ne_zero z.coe_ne_zero (q⁻¹).coe_ne_zero), Circle.coe_inv,
      mul_left_comm, mul_inv_cancel₀ q.coe_ne_zero, mul_one]
  right_inv' u hu := by
    ext i
    rw [Subsingleton.elim i 0]
    simp only [Circle.coe_mul, Circle.coe_inv, Circle.coe_exp]
    rw [mul_right_comm, mul_inv_cancel₀ q.coe_ne_zero, one_mul,
      Complex.log_exp (by simpa using hu.1) (by simpa using hu.2.le)]
    simp
  open_source := Complex.isOpen_slitPlane.preimage (by fun_prop)
  open_target := isOpen_Ioo.preimage (by fun_prop)
  continuousOn_toFun := fun z hz ↦ (((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ continuous_id)).continuousAt.comp
      (Complex.continuous_im.continuousAt.comp
        (ContinuousAt.comp (g := Complex.log) (f := fun z : Circle ↦ (z : ℂ) * ((q⁻¹ : Circle) : ℂ))
          (continuousAt_clog hz) (by fun_prop)))
      ).continuousWithinAt
  continuousOn_invFun := by fun_prop

theorem angleChart_mem_maximalAtlas (q : Circle) :
    angleChart q ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine (angleChart q).mem_maximalAtlas_of_contMDiffOn (fun z hz ↦ ?_) ?_
  · have h₁ : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦
        (Complex.log (w * ((q⁻¹ : Circle) : ℂ))).im : EuclideanSpace ℝ (Fin 1))) (z : ℂ) := by
      refine (PiLp.contDiff_toLp).contDiffAt.comp _ (contDiffAt_pi.2 fun _ ↦ ?_)
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp (z : ℂ)
          (contDiff_id.mul contDiff_const).contDiffAt)
    have h₂ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) z :=
      contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞) z
    exact (h₁.contMDiffAt.comp (f := fun w : Circle ↦ (w : ℂ)) z h₂).contMDiffWithinAt
  · exact (contMDiff_const.mul (contMDiff_circleExp.comp
      (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).contMDiff)).contMDiffOn

/-- Logarithmic polar coordinates from `q` on the plane, angle first. -/
def polarLogChart (q : Circle) : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toFun w := ![(Complex.log (complexOfCoords w * ((q⁻¹ : Circle) : ℂ))).im,
    (Complex.log (complexOfCoords w * ((q⁻¹ : Circle) : ℂ))).re]
  invFun u := ![((q : ℂ) * Complex.exp (complexOfCoords ![u 1, u 0])).re,
    ((q : ℂ) * Complex.exp (complexOfCoords ![u 1, u 0])).im]
  source := {w | complexOfCoords w * ((q⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  target := {u | u 0 ∈ Ioo (-Real.pi) Real.pi}
  map_source' w hw := ⟨Complex.neg_pi_lt_log_im _, (Complex.log_im_le_pi _).lt_of_ne (by
    rw [Complex.log_im]; exact (Complex.mem_slitPlane_iff_arg.1 hw).1)⟩
  map_target' u hu := by
    show complexOfCoords ![_, _] * _ ∈ Complex.slitPlane
    rw [complexOfCoords_re_im, Circle.coe_inv, mul_right_comm, mul_inv_cancel₀ q.coe_ne_zero,
      one_mul, Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [Complex.arg_exp, toIocMod_eq_self _ |>.2]
    · simpa [complexOfCoords] using hu.2.ne
    · simp only [complexOfCoords, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        Set.mem_Ioc, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨hu.1, hu.2.le.trans_eq (by ring)⟩
  left_inv' w hw := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, complexOfCoords_re_im]
    rw [Complex.exp_log (Complex.slitPlane_ne_zero hw), Circle.coe_inv, mul_left_comm,
      mul_inv_cancel₀ q.coe_ne_zero, mul_one, re_im_complexOfCoords]
  right_inv' u hu := by
    simp only [complexOfCoords_re_im, Circle.coe_inv]
    rw [mul_right_comm, mul_inv_cancel₀ q.coe_ne_zero, one_mul,
      Complex.log_exp (by simpa [complexOfCoords] using hu.1)
        (by simpa [complexOfCoords] using hu.2.le)]
    funext i; fin_cases i <;> simp [complexOfCoords]
  open_source := Complex.isOpen_slitPlane.preimage
    (contDiff_complexOfCoords.continuous.mul continuous_const)
  open_target := isOpen_Ioo.preimage (continuous_apply 0)
  continuousOn_toFun := fun w hw ↦ by
    have h := ContinuousAt.comp (g := Complex.log)
      (f := fun w : Fin 2 → ℝ ↦ complexOfCoords w * ((q⁻¹ : Circle) : ℂ)) (x := w)
      (continuousAt_clog hw)
      (contDiff_complexOfCoords.continuous.mul continuous_const).continuousAt
    exact (continuousAt_pi.2 fun i ↦ by
      fin_cases i
      · exact Complex.continuous_im.continuousAt.comp h
      · exact Complex.continuous_re.continuousAt.comp h).continuousWithinAt
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    unfold complexOfCoords
    fun_prop

theorem polarLogChart_mem_maximalAtlas (q : Circle) :
    polarLogChart q ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℝ) ∞ (Fin 2 → ℝ) := by
  refine (polarLogChart q).mem_maximalAtlas_of_contMDiffOn (fun w hw ↦ ?_) ?_
  · have h := ((Complex.contDiffAt_log (n := ∞) hw).restrict_scalars ℝ).comp w
      (contDiff_complexOfCoords.mul contDiff_const).contDiffAt
    refine (ContDiffAt.contMDiffAt (contDiffAt_pi.2 fun i ↦ ?_)).contMDiffWithinAt
    fin_cases i
    · exact Complex.imCLM.contDiff.contDiffAt.comp w h
    · exact Complex.reCLM.contDiff.contDiffAt.comp w h
  · refine (ContDiff.contMDiff (contDiff_pi.2 fun i ↦ ?_)).contMDiffOn
    have h : ContDiff ℝ ∞ fun u : Fin 2 → ℝ ↦
        (q : ℂ) * Complex.exp (complexOfCoords ![u 1, u 0]) :=
      contDiff_const.mul (contDiff_complexOfCoords.comp (contDiff_pi.2 fun i ↦ by
        fin_cases i <;> exact contDiff_apply ℝ ℝ _)).cexp
    fin_cases i
    · exact Complex.reCLM.contDiff.comp h
    · exact Complex.imCLM.contDiff.comp h

/-- The coordinates of the unit circle are a smooth embedding in the plane. -/
theorem isSmoothEmbedding_circleCoords :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ circleCoords := by
  have hc : Continuous circleCoords := continuous_pi fun i ↦ by
    fin_cases i <;> simp [circleCoords] <;> fun_prop
  refine ⟨_root_.Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun q ↦ ?_,
    (hc.isClosedEmbedding fun a b h ↦ Circle.ext (Complex.ext
      (congrFun h 0) (congrFun h 1))).isEmbedding⟩
  have h1 : ((q : ℂ) * ((q⁻¹ : Circle) : ℂ)) ∈ Complex.slitPlane := by
    rw [Circle.coe_inv, mul_inv_cancel₀ q.coe_ne_zero]; exact Complex.one_mem_slitPlane
  refine _root_.Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ ![p.1 0, p.2]
        invFun := fun v ↦ (WithLp.toLp 2 fun _ ↦ v 0, v 1)
        left_inv := fun p ↦ Prod.ext (by ext i; simp [Subsingleton.elim i 0]) (by simp)
        right_inv := fun v ↦ by funext i; fin_cases i <;> simp
        map_add' := fun p p' ↦ by funext i; fin_cases i <;> simp
        map_smul' := fun c p ↦ by funext i; fin_cases i <;> simp })
    (angleChart q) (polarLogChart q) h1 ?_ (angleChart_mem_maximalAtlas q)
    (polarLogChart_mem_maximalAtlas q) fun u hu ↦ ?_
  · show complexOfCoords _ * _ ∈ Complex.slitPlane
    rw [circleCoords, complexOfCoords_re_im]
    exact h1
  · have hu' : u 0 ∈ Ioo (-Real.pi) Real.pi := by
      simpa [OpenPartialHomeomorph.extend_target, angleChart] using hu
    show polarLogChart q (circleCoords (q * Circle.exp (u 0))) = ![u 0, (0 : ℝ)]
    show ![_, _] = _
    rw [circleCoords, complexOfCoords_re_im, Circle.coe_mul, Circle.coe_inv, Circle.coe_exp,
      mul_right_comm, mul_inv_cancel₀ q.coe_ne_zero, one_mul,
      Complex.log_exp (by simpa using hu'.1) (by simpa using hu'.2.le)]
    simp

end Canon
