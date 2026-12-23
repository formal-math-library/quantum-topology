import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Manifold.Hyperbolic.ComplexLength
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Cylindrical coordinates about a geodesic

Every point of hyperbolic three-space has cylindrical coordinates about the vertical axis. Where
the base is on the right of the imaginary axis they can be chosen with angle between `-π/2` and
`π/2`, continuously, so the coordinates are an open map off the axis. Dilations translate the
coordinates and the inversion reverses them.

## Main results

* `Canon.UpperHalfSpace3.exists_axisCoordinates`
* `Canon.UpperHalfSpace3.isOpen_image_axisCoordinates`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

/-- The cylindrical coordinates with angle in `(-π, π]`. -/
def axisInverse (p : UpperHalfSpace3) : ℝ × ℂ :=
  (Real.arsinh (‖p.base‖ / p.height),
    (Real.log √(‖p.base‖ ^ 2 + p.height ^ 2) : ℝ) + Complex.arg p.base * Complex.I)

/-- Off the axis the coordinates with angle in `(-π, π]` are coordinates. -/
theorem axisCoordinates_axisInverse {p : UpperHalfSpace3} (hp : p.base ≠ 0) :
    axisCoordinates (axisInverse p).1 (axisInverse p).2 = p := by
  have hn : 0 < ‖p.base‖ := norm_pos_iff.2 hp
  set s : ℝ := √(‖p.base‖ ^ 2 + p.height ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hh := p.height_pos
  have hc : Real.cosh (Real.arsinh (‖p.base‖ / p.height)) = s / p.height := by
    rw [Real.cosh_arsinh, hs, show 1 + (‖p.base‖ / p.height) ^ 2 =
      (‖p.base‖ ^ 2 + p.height ^ 2) / p.height ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hh.le]
  have he : Real.exp (Real.log s) = s := Real.exp_log hs0
  ext1
  · simp only [axisInverse, ← hs, axisCoordinates, Complex.exp_add, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_arsinh, hc, ← Complex.ofReal_exp, he]
    push_cast
    have : (p.height : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    field_simp
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I p.base
  · simp [axisInverse, ← hs, axisCoordinates, hc, he]
    field_simp

/-- Cylindrical coordinates about the vertical axis reach every point. -/
theorem exists_axisCoordinates (p : UpperHalfSpace3) :
    ∃ (r : ℝ) (w : ℂ), axisCoordinates r w = p := by
  by_cases hp : p.base = 0
  · refine ⟨0, Real.log p.height, ?_⟩
    ext1 <;> simp [axisCoordinates, hp, Real.exp_log p.height_pos]
  · exact ⟨_, _, axisCoordinates_axisInverse hp⟩

/-- The squared distances from the origin, of the base and of the point. -/
theorem norm_base_axisCoordinates (r : ℝ) (w : ℂ) :
    ‖(axisCoordinates r w).base‖ = Real.exp w.re * |Real.tanh r| ∧
      ‖(axisCoordinates r w).base‖ ^ 2 + (axisCoordinates r w).height ^ 2 =
        Real.exp w.re ^ 2 := by
  have h : ‖(axisCoordinates r w).base‖ = Real.exp w.re * |Real.tanh r| := by
    simp [axisCoordinates, Complex.norm_exp, -Complex.ofReal_tanh]
  refine ⟨h, ?_⟩
  rw [h, mul_pow, sq_abs, show (axisCoordinates r w).height = Real.exp w.re / Real.cosh r from rfl,
    Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos r).ne'
  field_simp
  linear_combination -Real.cosh_sq r

/-- At a positive distance and an angle in `(-π, π]` the coordinates are recovered. -/
theorem axisInverse_axisCoordinates {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : w.im ∈ Ioc (-Real.pi) Real.pi) : axisInverse (axisCoordinates r w) = (r, w) := by
  obtain ⟨h1, h2⟩ := norm_base_axisCoordinates r w
  have ht : 0 < Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hr) (Real.cosh_pos r)
  refine Prod.ext ?_ ?_
  · simp only [axisInverse, h1, abs_of_pos ht]
    rw [show (axisCoordinates r w).height = Real.exp w.re / Real.cosh r from rfl,
      Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos r).ne'
    field_simp
    exact Real.arsinh_sinh r
  · simp only [axisInverse, h2, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]
    rw [show (axisCoordinates r w).base = Complex.exp w * (Real.tanh r : ℂ) from rfl,
      Complex.arg_mul_real ht, ← Complex.log_im, Complex.log_exp hw.1 hw.2]
    exact Complex.re_add_im w

/-- The coordinates are continuous in both variables. -/
theorem continuous_axisCoordinates :
    Continuous fun x : ℝ × ℂ => axisCoordinates x.1 x.2 := by
  have ht : Continuous Real.tanh := by
    simp only [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun r => (Real.cosh_pos r).ne'
  exact continuous_mk ((Complex.continuous_exp.comp continuous_snd).mul
    (Complex.continuous_ofReal.comp (ht.comp continuous_fst)))
    ((Real.continuous_exp.comp (Complex.continuous_re.comp continuous_snd)).div
      (Real.continuous_cosh.comp continuous_fst) fun x => (Real.cosh_pos x.1).ne') _

/-- Dilations translate the coordinates. -/
theorem dilationMatrix_smul_axisCoordinates (u : ℂ) (r : ℝ) (w : ℂ) :
    dilationMatrix (Units.mk0 (Complex.exp (u / 2)) (Complex.exp_ne_zero _)) • axisCoordinates r w =
      axisCoordinates r (w + u) := by
  ext1
  · rw [dilationMatrix_smul_base, Units.val_mk0]
    simp only [axisCoordinates, Complex.exp_add, ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (u / 2) = u by push_cast; ring]
    ring
  · rw [dilationMatrix_smul_height, Units.val_mk0]
    simp only [axisCoordinates, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.add_re,
      Real.exp_add, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (u / 2).re = u.re by simp; ring]
    ring

/-- The inversion reverses the coordinates. -/
theorem inversionMatrix_smul_axisCoordinates (r : ℝ) (w : ℂ) :
    inversionMatrix • axisCoordinates r w = axisCoordinates r (Real.pi * Complex.I - w) := by
  have hn : Complex.normSq (axisCoordinates r w).base + (axisCoordinates r w).height ^ 2 =
      Real.exp w.re ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (norm_base_axisCoordinates r w).2
  have he : Complex.exp (-w) = (starRingEnd ℂ) (Complex.exp w) / ((Real.exp w.re : ℂ) ^ 2) := by
    rw [Complex.exp_neg, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.norm_exp]
    push_cast
    ring
  have hre : (Real.pi * Complex.I - w).re = -w.re := by simp
  ext1
  · rw [inversionMatrix_smul_base, hn]
    simp only [axisCoordinates, map_mul, Complex.conj_ofReal,
      show Complex.exp (Real.pi * Complex.I - w) = -Complex.exp (-w) by
        rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I]; ring, he]
    push_cast
    ring
  · rw [inversionMatrix_smul_height, hn]
    simp only [axisCoordinates, hre, Real.exp_neg]
    field_simp

/-- Off the axis the coordinates carry open sets to open sets. -/
theorem isOpen_image_axisCoordinates {V : Set (ℝ × ℂ)} (hV : IsOpen V)
    (hr : ∀ x ∈ V, 0 < x.1) : IsOpen ((fun x => axisCoordinates x.1 x.2) '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨r, w⟩, hx, rfl⟩
  set u : ℂ := (w.im : ℂ) * Complex.I
  set d := dilationMatrix (Units.mk0 (Complex.exp (u / 2)) (Complex.exp_ne_zero _))
  have hr0 : 0 < r := hr _ hx
  set p := axisCoordinates r (w.re : ℂ)
  have hd : d • p = axisCoordinates r w :=
    (dilationMatrix_smul_axisCoordinates _ _ _).trans (congrArg _ (Complex.re_add_im w))
  have hbase : 0 < p.base.re := by
    have ht : 0 < Real.tanh r := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 hr0) (Real.cosh_pos r)
    simp [p, axisCoordinates, ← Complex.ofReal_exp]
    positivity
  have hinv : axisInverse p = (r, (w.re : ℂ)) :=
    axisInverse_axisCoordinates hr0 ⟨by simp [Real.pi_pos], by simp [Real.pi_pos.le]⟩
  have hc : ContinuousAt axisInverse p := by
    have hb : Continuous fun q : UpperHalfSpace3 => ‖q.base‖ := continuous_base.norm
    have hs : ContinuousAt
        (fun q : UpperHalfSpace3 => Real.log √(‖q.base‖ ^ 2 + q.height ^ 2)) p :=
      ((hb.pow 2).add (continuous_height.pow 2)).sqrt.continuousAt.log
        (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos p.height_pos 2))).ne'
    have ha : ContinuousAt (fun q : UpperHalfSpace3 => Complex.arg q.base) p :=
      ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hbase))).comp
        continuous_base.continuousAt)
    exact ((Real.continuous_arsinh.continuousAt.comp
      (hb.continuousAt.div continuous_height.continuousAt p.height_pos.ne'))).prodMk
      ((Complex.continuous_ofReal.continuousAt.comp hs).add
        ((Complex.continuous_ofReal.continuousAt.comp ha).mul continuousAt_const))
  have hsmul : Continuous fun q : UpperHalfSpace3 => d⁻¹ • q :=
    (toIsometryEquiv d⁻¹).continuous
  have hev : {q : UpperHalfSpace3 | 0 < q.base.re ∧
      ((axisInverse q).1, (axisInverse q).2 + u) ∈ V} ∈ 𝓝 p := by
    refine Filter.inter_mem
      ((Complex.continuous_re.comp continuous_base).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hbase)) ?_
    refine ((hc.fst).prodMk (hc.snd.add continuousAt_const)).preimage_mem_nhds (hV.mem_nhds ?_)
    show ((axisInverse p).1, (axisInverse p).2 + u) ∈ V
    rw [hinv]
    simpa [u, Complex.re_add_im] using hx
  refine Filter.mem_of_superset ((hsmul.continuousAt (x := axisCoordinates r w)).preimage_mem_nhds
    (t := {q | 0 < q.base.re ∧ ((axisInverse q).1, (axisInverse q).2 + u) ∈ V})
    (by rw [← hd, inv_smul_smul]; exact hev)) ?_
  rintro q ⟨hq, hqV⟩
  refine ⟨_, hqV, ?_⟩
  show axisCoordinates (axisInverse (d⁻¹ • q)).1 ((axisInverse (d⁻¹ • q)).2 + u) = q
  rw [← dilationMatrix_smul_axisCoordinates, axisCoordinates_axisInverse, smul_inv_smul]
  intro h
  simp [h] at hq

end Canon.UpperHalfSpace3

end
