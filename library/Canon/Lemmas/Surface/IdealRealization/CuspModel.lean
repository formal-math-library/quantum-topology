/-
The model chart of a cusp: a flat cone made of sectors of angle `π / 3` opened up to a disc.
-/
import Canon.Lemmas.Surface.IdealRealization.CornerCoord
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The model chart of a cusp

Around a vertex of a surface glued from equilateral triangles, `m` corners of angle `π / 3` fit
together into a flat cone of angle `m π / 3`.  The map `Surface.cuspModel m j` sends the `j`-th
sector of the cone, with its complex coordinate `w` of argument between `0` and `π / 3`, to the
sector of the plane of angle `2 π / m` that starts at the angle `2 π j / m`: the modulus is kept
and the argument is multiplied by `6 / m`.  Together these maps are a bijection from the cone
without its apex to the punctured plane, smooth with an orientation-preserving differential on
every open sector.

## Main statements

* `Surface.norm_cuspModel`: the map keeps the modulus.
* `Surface.cuspModel_cornerUnit_mul`: turning the coordinate by `π / 3` is passing to the next
  sector.
* `Surface.cuspModel_eq_of_modEq`: the sectors are numbered modulo `m`.
* `Surface.cuspModel_eq_cuspModel`: two points of two sectors with the same image have the same
  modulus and either the same argument in the same sector, or they lie on the common side of two
  consecutive sectors.
* `Surface.exists_cuspModel_eq`: every non-zero complex number is in the image.
* `Surface.contDiffAt_cuspModel`, `Surface.exists_hasFDerivAt_cuspModel`: smoothness off the
  negative real axis, with a differential of positive determinant.
-/

open Complex

noncomputable section

namespace Surface

/-- The model chart of a cusp with `m` corners on its `j`-th corner: the point with complex
coordinate `w` goes to the point with the same modulus and the argument
`(2 π j + 6 arg w) / m`. -/
def cuspModel (m j : ℕ) (w : ℂ) : ℂ :=
  ‖w‖ * exp (((2 * Real.pi * j + 6 * arg w) / m : ℝ) * I)

/-- The model chart of a cusp keeps the modulus. -/
@[simp] theorem norm_cuspModel (m j : ℕ) (w : ℂ) : ‖cuspModel m j w‖ = ‖w‖ := by
  rw [cuspModel, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]

/-- The corners of a cusp are numbered modulo their number. -/
theorem cuspModel_eq_of_modEq {m j j' : ℕ} (hm : 0 < m) (h : j ≡ j' [MOD m]) (w : ℂ) :
    cuspModel m j w = cuspModel m j' w := by
  have h1 : (m : ℤ) ∣ (j' : ℤ) - j := Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 h)
  obtain ⟨n, hn⟩ := h1
  have hn' : (j' : ℝ) = j + m * n := by
    have : ((j' : ℤ) : ℝ) - ((j : ℤ) : ℝ) = (m : ℤ) * n := by
      rw [← Int.cast_sub, hn]
      push_cast
      ring
    push_cast at this
    linarith
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  unfold cuspModel
  congr 1
  rw [eq_comm, exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  rw [hn']
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  push_cast
  field_simp
  ring

/-- Turning the coordinate by `π / 3` is passing to the next corner of the cusp. -/
theorem cuspModel_cornerUnit_mul (m j : ℕ) {w : ℂ} (hw : 0 < w.re) :
    cuspModel m j (cornerUnit * w) = cuspModel m (j + 1) w := by
  have hw0 : w ≠ 0 := fun h0 => by rw [h0] at hw; simp at hw
  have habs : |arg w| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have harg : arg (cornerUnit * w) = Real.pi / 3 + arg w := by
    rw [← arg_cornerUnit]
    refine (arg_mul_eq_add_arg_iff cornerUnit_ne_zero hw0).2 ?_
    rw [arg_cornerUnit]
    have := abs_lt.1 habs
    constructor <;> linarith [Real.pi_pos]
  unfold cuspModel
  rw [norm_mul, norm_cornerUnit, one_mul, harg]
  congr 4
  push_cast
  ring

/-- **Two points of two corners with the same image under the model chart of a cusp.**  They have
the same modulus, and either the same argument in the same corner, or they lie on the common side
of two consecutive corners. -/
theorem cuspModel_eq_cuspModel {m j j' : ℕ} (hm : 0 < m) {w w' : ℂ} (hw : w ≠ 0)
    (h0 : 0 ≤ arg w) (h1 : arg w ≤ Real.pi / 3) (h0' : 0 ≤ arg w') (h1' : arg w' ≤ Real.pi / 3)
    (h : cuspModel m j w = cuspModel m j' w') :
    ‖w‖ = ‖w'‖ ∧ ((arg w = arg w' ∧ j ≡ j' [MOD m]) ∨
      (arg w = Real.pi / 3 ∧ arg w' = 0 ∧ j + 1 ≡ j' [MOD m]) ∨
      (arg w = 0 ∧ arg w' = Real.pi / 3 ∧ j' + 1 ≡ j [MOD m])) := by
  have hn : ‖w‖ = ‖w'‖ := by
    have := congrArg norm h
    rwa [norm_cuspModel, norm_cuspModel] at this
  refine ⟨hn, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hpi := Real.pi_pos
  have hnc : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  unfold cuspModel at h
  rw [← hn] at h
  have hexp := mul_left_cancel₀ hnc h
  obtain ⟨n, hn'⟩ := exp_eq_exp_iff_exists_int.1 hexp
  -- the equation between the two angles
  have hreal : (2 * Real.pi * j + 6 * arg w) / m =
      (2 * Real.pi * j' + 6 * arg w') / m + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn'
    simpa using this
  have hreal' : arg w - arg w' = Real.pi / 3 * (((j' : ℤ) - j + n * m : ℤ) : ℝ) := by
    field_simp at hreal
    push_cast
    linarith
  set N : ℤ := (j' : ℤ) - j + n * m with hN
  have hN1 : -1 ≤ N := by
    have : (-1 : ℝ) ≤ (N : ℝ) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact_mod_cast this
  have hN2 : N ≤ 1 := by
    have : (N : ℝ) ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact_mod_cast this
  have hmod : ∀ a b : ℕ, (b : ℤ) - a + n * m = 0 → a ≡ b [MOD m] := by
    intro a b hab
    refine Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 ⟨-n, ?_⟩)
    linarith
  obtain hN' | hN' | hN' : N = -1 ∨ N = 0 ∨ N = 1 := by omega
  · right; right
    rw [hN'] at hreal'
    push_cast at hreal'
    refine ⟨by linarith, by linarith, ?_⟩
    have := hmod j (j' + 1) (by push_cast; linarith)
    exact this.symm
  · left
    rw [hN'] at hreal'
    push_cast at hreal'
    exact ⟨by linarith, hmod j j' (by linarith)⟩
  · right; left
    rw [hN'] at hreal'
    push_cast at hreal'
    refine ⟨by linarith, by linarith, ?_⟩
    exact hmod (j + 1) j' (by push_cast; linarith)

/-- **Every non-zero complex number is in the image of the model chart of a cusp**: it is the
image of a point of one of the `m` corners, with the same modulus. -/
theorem exists_cuspModel_eq {m : ℕ} (hm : 0 < m) {v : ℂ} (hv : v ≠ 0) :
    ∃ j < m, ∃ w : ℂ, ‖w‖ = ‖v‖ ∧ 0 ≤ arg w ∧ arg w ≤ Real.pi / 3 ∧ cuspModel m j w = v := by
  have hpi := Real.pi_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- the angle of `v`, counted in corners from the first one
  obtain ⟨t, ht0, htm, n, hn⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < m ∧ ∃ n : ℤ,
      2 * Real.pi * t / m = arg v + n * (2 * Real.pi) := by
    by_cases h : 0 ≤ arg v
    · refine ⟨m * arg v / (2 * Real.pi), by positivity, ?_, 0, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith [arg_le_pi v]
      · field_simp
        simp
    · push Not at h
      refine ⟨m * arg v / (2 * Real.pi) + m, ?_, ?_, 1, ?_⟩
      · have : -(m : ℝ) / 2 ≤ m * arg v / (2 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [neg_pi_lt_arg v]
        linarith
      · have : m * arg v / (2 * Real.pi) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm' h) (by positivity)
        linarith
      · field_simp
        push_cast
        ring
  have hj : ⌊t⌋₊ < m := (Nat.floor_lt ht0).2 htm
  have hf0 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hf1 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  set τ : ℝ := t - ⌊t⌋₊ with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  have hτ1 : τ < 1 := by rw [hτ]; linarith
  have harg : arg ((‖v‖ : ℂ) * exp ((Real.pi * τ / 3 : ℝ) * I)) = Real.pi * τ / 3 := by
    rw [Complex.exp_mul_I]
    refine arg_mul_cos_add_sin_mul_I hnv ⟨?_, ?_⟩
    · have : 0 ≤ Real.pi * τ / 3 := by positivity
      linarith
    · nlinarith
  refine ⟨⌊t⌋₊, hj, (‖v‖ : ℂ) * exp ((Real.pi * τ / 3 : ℝ) * I), ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  · rw [harg]
    positivity
  · rw [harg]
    nlinarith
  · unfold cuspModel
    rw [harg, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    conv_rhs => rw [← norm_mul_exp_arg_mul_I v]
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    have e : (2 * Real.pi * ⌊t⌋₊ + 6 * (Real.pi * τ / 3)) / m = arg v + n * (2 * Real.pi) := by
      rw [← hn, hτ]
      ring
    rw [e]
    push_cast
    ring

/-! ### Smoothness -/

/-- The real-linear map of the complex plane that multiplies the imaginary part by `κ`. -/
def imScale (κ : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) + (κ • Complex.imCLM).smulRight I

/-- The map `imScale κ` sends `z` to `z.re + κ * z.im * I`. -/
@[simp] theorem imScale_apply (κ : ℝ) (z : ℂ) :
    imScale κ z = (z.re : ℂ) + ((κ * z.im : ℝ) : ℂ) * I := by
  simp [imScale]

/-- Off the origin, the model chart of a cusp is the exponential of a real-linear function of the
logarithm. -/
theorem cuspModel_eq_exp (m j : ℕ) {w : ℂ} (hw : w ≠ 0) :
    cuspModel m j w =
      exp (imScale (6 / m) (log w) + ((2 * Real.pi * j / m : ℝ) : ℂ) * I) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [imScale_apply, log_re, log_im, add_assoc, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log hn, ← add_mul, ← Complex.ofReal_add]
  unfold cuspModel
  congr 4
  ring

/-- The determinant of a real-linear map of the complex plane, in the basis `1, i`. -/
theorem det_complex (D : ℂ →L[ℝ] ℂ) :
    LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) = (D 1).re * (D I).im - (D I).re * (D 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

/-- The model chart of a cusp is smooth off the negative real axis. -/
theorem contDiffAt_cuspModel (m j : ℕ) {w : ℂ} (hw : w ∈ slitPlane) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (cuspModel m j) w := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hev : (fun z => exp (imScale (6 / m) (log z) + ((2 * Real.pi * j / m : ℝ) : ℂ) * I))
      =ᶠ[nhds w] cuspModel m j := by
    filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
    exact (cuspModel_eq_exp m j hz).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
  have h1 : ContDiffAt ℝ n log w := (contDiffAt_log hw).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ n (fun z => imScale (6 / m) (log z) +
      ((2 * Real.pi * j / m : ℝ) : ℂ) * I) w :=
    ((imScale (6 / m)).contDiff.contDiffAt.comp w h1).add contDiffAt_const
  exact (Complex.contDiff_exp.contDiffAt).comp w h2

/-- **The differential of the model chart of a cusp has positive determinant** off the negative
real axis. -/
theorem exists_hasFDerivAt_cuspModel {m : ℕ} (hm : 0 < m) (j : ℕ) {w : ℂ}
    (hw : w ∈ slitPlane) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (cuspModel m j) D w ∧ 0 < LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hev : (fun z => exp (imScale (6 / m) (log z) + ((2 * Real.pi * j / m : ℝ) : ℂ) * I))
      =ᶠ[nhds w] cuspModel m j := by
    filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
    exact (cuspModel_eq_exp m j hz).symm
  set z₀ : ℂ := imScale (6 / m) (log w) + ((2 * Real.pi * j / m : ℝ) : ℂ) * I with hz₀
  have h1 : HasFDerivAt log
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w⁻¹).restrictScalars ℝ) w :=
    (hasStrictDerivAt_log hw).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun z => imScale (6 / m) (log z) + ((2 * Real.pi * j / m : ℝ) : ℂ) * I)
      ((imScale (6 / m)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w⁻¹).restrictScalars ℝ)) w :=
    ((imScale (6 / m)).hasFDerivAt.comp w h1).add_const _
  have h3 : HasFDerivAt exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (exp z₀)).restrictScalars ℝ) z₀ :=
    (Complex.hasDerivAt_exp z₀).hasFDerivAt.restrictScalars ℝ
  have h4 := h3.comp w h2
  refine ⟨_, h4.congr_of_eventuallyEq hev.symm, ?_⟩
  rw [det_complex]
  have hκ : (0 : ℝ) < 6 / m := by positivity
  have he : 0 < (exp z₀).re ^ 2 + (exp z₀).im ^ 2 := by
    have := normSq_pos.2 (Complex.exp_ne_zero z₀)
    rwa [normSq_apply, ← sq, ← sq] at this
  have hp : 0 < (w⁻¹).re ^ 2 + (w⁻¹).im ^ 2 := by
    have := normSq_pos.2 (inv_ne_zero hw0)
    rwa [normSq_apply, ← sq, ← sq] at this
  have key : ∀ (κ : ℝ) (e p : ℂ),
      ((imScale κ (1 * p)) * e).re * ((imScale κ (I * p)) * e).im -
        ((imScale κ (I * p)) * e).re * ((imScale κ (1 * p)) * e).im =
      κ * (e.re ^ 2 + e.im ^ 2) * (p.re ^ 2 + p.im ^ 2) := by
    intro κ e p
    simp only [imScale_apply, one_mul, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
      I_re, I_im]
    ring
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  rw [key]
  positivity

end Surface
