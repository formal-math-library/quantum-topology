import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleTube
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sample discs bounded by circles

The flat unit disc with its translates and a vertical copy, the same disc pressed together at its
centre, and the disc with a height that is only once differentiable across a diameter.
-/

noncomputable section

open Module Set Metric Complex
open scoped ContDiff Topology

namespace Canon.SampleDiscs

/-- The flat disc bounded by the unit circle. -/
def flatDisc (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 0]

/-- The flat disc with its radii pressed together at the centre. -/
def pressedDisc (z : ℂ) : EuclideanSpace ℝ (Fin 3) := normSq z • flatDisc z

/-- The flat disc with a height that is only once differentiable across a diameter. -/
def creasedDisc (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z.re, z.im, z.re * |z.re| * (1 - normSq z)]

/-- The flat disc is smooth. -/
theorem contDiff_flatDisc : ContDiff ℝ ∞ flatDisc := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [flatDisc] <;> fun_prop

/-- The flat disc is injective. -/
theorem injective_flatDisc : Function.Injective flatDisc := fun z w h =>
  Complex.ext (by simpa [flatDisc] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h)
    (by simpa [flatDisc] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h)

/-- The flat disc is immersed. -/
theorem injective_fderiv_flatDisc (z : ℂ) : Function.Injective (fderiv ℝ flatDisc z) := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := flatDisc
      map_add' := fun v w => by ext i; fin_cases i <;> simp [flatDisc]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [flatDisc] }
  show Function.Injective (fderiv ℝ (L : ℂ → EuclideanSpace ℝ (Fin 3)) z)
  rw [L.fderiv]
  exact injective_flatDisc

/-- The boundary of the flat disc is the unit circle. -/
theorem image_flatDisc_sphere (i : Fin (Link.unlink 1).numComponents) :
    flatDisc '' sphere 0 1 = range ((Link.unlink 1).curve i) := by
  obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  rw [CircleSurgery.curve_unlink_one]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    ext j
    fin_cases j <;> simp [HopfPair.horizontalCircle, flatDisc, mul_div_cancel₀, Real.pi_ne_zero,
      Complex.cos_arg hz0, Complex.sin_arg, hz]
  · rintro ⟨t, rfl⟩
    refine ⟨⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, normSq_mk]
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    · ext j
      fin_cases j <;> simp [HopfPair.horizontalCircle, flatDisc]

/-- Both altered discs agree with the flat one on the circle. -/
theorem altered_eq_on_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    pressedDisc z = flatDisc z ∧ creasedDisc z = flatDisc z := by
  have h : normSq z = 1 := by rw [normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]
  simp [pressedDisc, creasedDisc, flatDisc, h]

/-- The creased disc is injective. -/
theorem injective_creasedDisc : Function.Injective creasedDisc := fun z w h =>
  Complex.ext (by simpa [creasedDisc] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h)
    (by simpa [creasedDisc] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h)

/-- The pressed disc is smooth. -/
theorem contDiff_pressedDisc : ContDiff ℝ ∞ pressedDisc := by
  have h : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    simp only [normSq_eq_norm_sq]
    exact contDiff_norm_sq ℝ
  exact h.smul contDiff_flatDisc

/-- The pressed disc is injective. -/
theorem injective_pressedDisc : Function.Injective pressedDisc := fun z w h => by
  have e : ∀ u : ℂ, pressedDisc u = flatDisc (((normSq u : ℝ) : ℂ) * u) := fun u => by
    ext i
    fin_cases i <;> simp [pressedDisc, flatDisc]
  rw [e, e] at h
  have h' := injective_flatDisc h
  have hn : normSq z = normSq w := by
    have := congrArg normSq h'
    rw [map_mul, map_mul, normSq_ofReal, normSq_ofReal] at this
    exact (pow_left_inj₀ (normSq_nonneg z) (normSq_nonneg w) (n := 3) (by norm_num)).1
      (by linear_combination this)
  rcases eq_or_ne (normSq z) 0 with h0 | h0
  · rw [normSq_eq_zero.1 h0, normSq_eq_zero.1 (hn.symm.trans h0)]
  · rw [hn] at h'
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hn ▸ h0)) h'

/-- The product of the coordinate with its absolute value is differentiable. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hasDerivAt_iff_tendsto_slope, abs_zero, mul_zero]
    refine ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun y hy => ?_)
    simp [slope_def_field, show y ≠ 0 from hy]
  · have h₁ : HasDerivAt (fun x : ℝ => x * |x|) (1 * |x| + x * (SignType.sign x : ℝ)) x :=
      (hasDerivAt_id x).mul (hasDerivAt_abs hx)
    refine h₁.congr_deriv ?_
    rcases hx.lt_or_gt with hx | hx
    · rw [sign_neg hx, abs_of_neg hx]; simp; ring
    · rw [sign_pos hx, abs_of_pos hx]; simp; ring

/-- The creased disc is immersed. -/
theorem injective_fderiv_creasedDisc (z : ℂ) : Function.Injective (fderiv ℝ creasedDisc z) := by
  have hre : Differentiable ℝ Complex.re := Complex.reCLM.differentiable
  have him : Differentiable ℝ Complex.im := Complex.imCLM.differentiable
  have hn : Differentiable ℝ fun z : ℂ => normSq z := by
    simp only [normSq_eq_norm_sq]
    exact fun z => (hasFDerivAt_id z).norm_sq.differentiableAt
  have hg : Differentiable ℝ fun z : ℂ => z.re * |z.re| := fun z =>
    ((hasDerivAt_mul_abs z.re).differentiableAt).comp z (hre z)
  have hd : Differentiable ℝ creasedDisc := by
    refine differentiable_euclidean.2 fun i => ?_
    fin_cases i <;> simp [creasedDisc] <;> fun_prop
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x 0, x 1⟩
      map_add' := fun v w => Complex.ext (by simp) (by simp)
      map_smul' := fun c v => Complex.ext (by simp) (by simp) }
  have hP : (fun u => P (creasedDisc u)) = id :=
    funext fun u => Complex.ext (by simp [P, creasedDisc]) (by simp [P, creasedDisc])
  have h : P.comp (fderiv ℝ creasedDisc z) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_id (𝕜 := ℝ) (x := z), ← hP]
    exact (P.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv.symm
  intro v w hvw
  have := congrArg P hvw
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h] at this

/-- The creased disc is not smooth. -/
theorem not_contDiff_creasedDisc : ¬ContDiff ℝ ∞ creasedDisc := fun h => by
  have hs : ContDiff ℝ ∞ fun x : ℝ => x * |x| * (1 - x * x) := by
    have := ((contDiff_euclidean.1 h) 2).comp Complex.ofRealCLM.contDiff
    convert this using 1 <;> first | rfl | (funext x; simp [creasedDisc])
  have hd : Differentiable ℝ (deriv fun x : ℝ => x * |x| * (1 - x * x)) :=
    (hs.deriv' (n := ∞)).differentiable (by simp)
  have he : ∀ x : ℝ, deriv (fun x : ℝ => x * |x| * (1 - x * x)) x =
      |x| * (2 - 4 * (x * x)) := fun x => by
    have hg : HasDerivAt (fun x : ℝ => 1 - x * x) (-(2 * x)) x := by
      have h₁ : HasDerivAt (fun x : ℝ => 1 - x * x) (-(1 * x + x * 1)) x :=
        ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_sub 1
      exact h₁.congr_deriv (by ring)
    have hfg : HasDerivAt (fun x : ℝ => x * |x| * (1 - x * x))
        (2 * |x| * (1 - x * x) + x * |x| * -(2 * x)) x := (hasDerivAt_mul_abs x).mul hg
    rw [hfg.deriv]
    ring
  rw [funext he] at hd
  refine not_differentiableAt_abs_zero ?_
  have hq : DifferentiableAt ℝ (fun x : ℝ => |x| * (2 - 4 * (x * x)) / (2 - 4 * (x * x))) 0 :=
    (hd 0).div (by fun_prop) (by norm_num)
  refine hq.congr_of_eventuallyEq ?_
  have : ∀ᶠ x : ℝ in 𝓝 0, 2 - 4 * (x * x) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
  filter_upwards [this] with x hx
  rw [mul_div_cancel_right₀ _ hx]

/-- The differential of the pressed disc vanishes at the centre. -/
theorem fderiv_pressedDisc_zero : fderiv ℝ pressedDisc 0 = 0 := by
  have hn : HasFDerivAt (fun z : ℂ => normSq z) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).norm_sq
    simpa [normSq_eq_norm_sq] using this
  rw [show pressedDisc = fun z => normSq z • flatDisc z from rfl,
    fderiv_fun_smul hn.differentiableAt (contDiff_flatDisc.differentiable (by simp) 0), hn.fderiv]
  simp [flatDisc]

/-- The flat disc moved along the first axis to the `m`-th circle of the standard unlink. -/
def shiftedDisc (m : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * m + z.re, z.im, 0]

/-- The flat disc bounded by the vertical circle of the Hopf pair. -/
def verticalDisc (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[1 + z.re, 0, z.im]

/-- The shifted disc is smooth, injective and immersed. -/
theorem shiftedDisc_embedded (m : ℝ) : ContDiff ℝ ∞ (shiftedDisc m) ∧
    Function.Injective (shiftedDisc m) ∧
    ∀ z, Function.Injective (fderiv ℝ (shiftedDisc m) z) := by
  have h : shiftedDisc m = fun z => !₂[3 * m, 0, 0] + flatDisc z := funext fun z => by
    ext i; fin_cases i <;> simp [shiftedDisc, flatDisc]
  rw [h]
  refine ⟨contDiff_const.add contDiff_flatDisc,
    fun z w e => injective_flatDisc (add_left_cancel e), fun z => ?_⟩
  rw [fderiv_const_add]
  exact injective_fderiv_flatDisc z

/-- The vertical disc is smooth, injective and immersed. -/
theorem verticalDisc_embedded : ContDiff ℝ ∞ verticalDisc ∧
    Function.Injective verticalDisc ∧ ∀ z, Function.Injective (fderiv ℝ verticalDisc z) := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, 0, z.im]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have hL : Function.Injective L := fun z w e =>
    Complex.ext (by simpa [L] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e)
      (by simpa [L] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e)
  have h : verticalDisc = fun z => !₂[1, 0, 0] + L z := funext fun z => by
    ext i; fin_cases i <;> simp [verticalDisc, L]
  rw [h]
  refine ⟨contDiff_const.add L.contDiff, fun z w e => hL (add_left_cancel e), fun z => ?_⟩
  rw [fderiv_const_add, L.fderiv]
  exact hL

/-- The boundary of the `i`-th shifted disc is the `i`-th circle of the standard unlink. -/
theorem image_shiftedDisc_sphere {n : ℕ} (i : Fin (Link.unlink n).numComponents) :
    shiftedDisc ((i : ℕ) : ℝ) '' sphere 0 1 = range ((Link.unlink n).curve i) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    ext j
    fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, shiftedDisc, mul_div_cancel₀,
      Real.pi_ne_zero, Complex.cos_arg hz0, Complex.sin_arg, hz]
  · rintro ⟨t, rfl⟩
    refine ⟨⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, normSq_mk]
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    · ext j
      fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, shiftedDisc]

/-- The boundary of the vertical disc is the vertical circle of the Hopf pair. -/
theorem image_verticalDisc_sphere :
    verticalDisc '' sphere 0 1 = range HopfPair.verticalCircle := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    set w : ℂ := ⟨-z.re, z.im⟩ with hw
    have hwn : ‖w‖ = 1 := by
      rw [← hz, Complex.norm_def, Complex.norm_def, hw, normSq_mk, normSq_apply]
      ring_nf
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; exact one_pos)
    refine ⟨w.arg / (2 * Real.pi), ?_⟩
    ext j
    fin_cases j <;> simp [HopfPair.verticalCircle, verticalDisc, mul_div_cancel₀, Real.pi_ne_zero,
      Complex.cos_arg hw0, Complex.sin_arg, hwn] <;> simp [hw]
  · rintro ⟨t, rfl⟩
    refine ⟨⟨-Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, normSq_mk]
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    · ext j
      fin_cases j <;> simp [HopfPair.verticalCircle, verticalDisc] <;> ring

end Canon.SampleDiscs

end
