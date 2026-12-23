/-
A parametrisation of the standard ideal triangle that is smooth up to the sides, with a
prescribed shift on every side.
-/
import Canon.Lemmas.Surface.IdealRealization.SideVertex
import Canon.Lemmas.Teichmuller.DevelopedFaces

/-!
# Parametrisations of the standard ideal triangle that are smooth up to the sides

For three positive numbers `κ` the parametrisation `Teichmuller.smoothFace κ` of the standard ideal
triangle sends the point of the side `k` with coordinates `a`, `b` at its two vertices to the point
`i κ k √(b / a)` of the half-line from `0` to `∞`, when the side is put in normal position.  It is
the parametrisation by quadratic forms, with weights that give the right shifts on two sides,
composed with a flow along the rays from the vertex `0` that corrects the third.

## Main definitions and statements

* `Teichmuller.rayHomeomorph μ`: the flow along the rays from the vertex `0`.
* `Teichmuller.smoothFace κ hκ`: the parametrisation with the shifts `κ`.
* `Teichmuller.isStandardFace_smoothFace`, `Teichmuller.triRot_smul_smoothFace`: it parametrises the
  standard ideal triangle, and its sides in normal position.
* `Teichmuller.IsStandardFace.comp_homeomorph`, `Teichmuller.IsStandardFace.triRot_smul`: normal
  forms under homeomorphisms of the ideal triangle and under its rotations.
-/

open UpperHalfPlane Topology Surface Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-! ### Homeomorphisms of the triangle -/

/-- A homeomorphism of the ideal triangle which maps every side into itself tends to every missing
vertex at this vertex. -/
theorem tendsto_comap_single (ψ : idealTriangle ≃ₜ idealTriangle)
    (hψ : ∀ (k : Fin 3) (y : idealTriangle), (y : Fin 3 → ℝ) k = 0 → (ψ y : Fin 3 → ℝ) k = 0)
    (j : Fin 3) :
    Filter.Tendsto ψ (Filter.comap Subtype.val (𝓝 (Pi.single j 1 : Fin 3 → ℝ)))
      (Filter.comap Subtype.val (𝓝 (Pi.single j 1 : Fin 3 → ℝ))) := by
  have hle : Filter.comap Subtype.val (𝓝 (Pi.single j 1 : Fin 3 → ℝ)) ≤
      Filter.comap (fun y : idealTriangle => (y : Fin 3 → ℝ) j) (𝓝 1) := by
    rw [← Filter.tendsto_iff_comap]
    simpa [Function.comp_def] using
      ((continuous_apply j).tendsto (Pi.single j 1 : Fin 3 → ℝ)).comp Filter.tendsto_comap
  have h1 := (FaceIsotopy.tendsto_coord_of_side ψ hψ j).mono_left hle
  rw [Filter.tendsto_comap_iff]
  refine tendsto_pi_nhds.2 fun i => ?_
  obtain rfl | hij := eq_or_ne i j
  · simpa using h1
  · rw [Pi.single_eq_of_ne hij]
    refine squeeze_zero (fun y => idealTriangle_nonneg (ψ y).2 i) (fun y => ?_)
      (by simpa using h1.const_sub 1)
    change (ψ y : Fin 3 → ℝ) i ≤ 1 - (ψ y : Fin 3 → ℝ) j
    obtain ⟨h0, h1, h2, hs, -, -, -⟩ := idealTriangle_facts (ψ y)
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- A parametrisation of the standard ideal triangle composed with a homeomorphism of the ideal
triangle which maps every side into itself. -/
theorem IsStandardFace.comp_homeomorph {c : idealTriangle → ℍ} {k : Fin 3}
    (h : IsStandardFace c k) (ψ : idealTriangle ≃ₜ idealTriangle)
    (hψ : ∀ (k : Fin 3) (y : idealTriangle), (y : Fin 3 → ℝ) k = 0 → (ψ y : Fin 3 → ℝ) k = 0) :
    IsStandardFace (fun y => c (ψ y)) k :=
  ⟨h.1.comp ψ.injective, (ψ.surjective.range_comp c).trans h.2.1,
    h.2.2.1.comp (tendsto_comap_single ψ hψ k), h.2.2.2.1.comp (tendsto_comap_single ψ hψ _),
    h.2.2.2.2.comp (tendsto_comap_single ψ hψ _)⟩

/-! ### Stretching the rays from a vertex -/

/-- The factor `exp (μ q)`, for the ratio `q = y 1 / (y 1 + y 2)` that tells on which ray from the
vertex `0` the point `y` lies. -/
def rayFactor (μ : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Real.exp (μ * (y 1 / (y 1 + y 2)))

/-- The point `y` moved on its ray from the vertex `0`: the coordinate at this vertex is multiplied
by the factor of the ray, and the sum of the coordinates is brought back to one. -/
def rayPoint (μ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (rayFactor μ y * y 0 + y 1 + y 2)⁻¹ • ![rayFactor μ y * y 0, y 1, y 2]

/-- The sum of the three coordinates before the normalisation is positive. -/
theorem raySum_pos (μ : ℝ) {y : Fin 3 → ℝ} (hy : y ∈ idealTriangle) :
    0 < rayFactor μ y * y 0 + y 1 + y 2 := by
  have h0 := idealTriangle_nonneg hy 0
  have h12 := idealTriangle_add_pos hy
  have : 0 ≤ rayFactor μ y * y 0 := mul_nonneg (Real.exp_pos _).le h0
  linarith

/-- The coordinate at the vertex `0` of the moved point. -/
theorem rayPoint_zero (μ : ℝ) (y : Fin 3 → ℝ) :
    rayPoint μ y 0 = rayFactor μ y * y 0 / (rayFactor μ y * y 0 + y 1 + y 2) :=
  inv_mul_eq_div _ _

/-- The coordinate at the vertex `1` of the moved point. -/
theorem rayPoint_one (μ : ℝ) (y : Fin 3 → ℝ) :
    rayPoint μ y 1 = y 1 / (rayFactor μ y * y 0 + y 1 + y 2) :=
  inv_mul_eq_div _ _

/-- The coordinate at the vertex `2` of the moved point. -/
theorem rayPoint_two (μ : ℝ) (y : Fin 3 → ℝ) :
    rayPoint μ y 2 = y 2 / (rayFactor μ y * y 0 + y 1 + y 2) :=
  inv_mul_eq_div _ _

/-- The moved point lies in the ideal triangle. -/
theorem rayPoint_mem (μ : ℝ) {y : Fin 3 → ℝ} (hy : y ∈ idealTriangle) :
    rayPoint μ y ∈ idealTriangle := by
  have hd := raySum_pos μ hy
  have hf : 0 < rayFactor μ y := Real.exp_pos _
  obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts ⟨y, hy⟩
  simp only at h0 h1 h2 hs l0 l1 l2
  have h01 := weighted_add_pos hf one_pos h0 h1 (by linarith)
  have h02 := weighted_add_pos hf one_pos h0 h2 (by linarith)
  rw [mem_idealTriangle_iff, rayPoint_zero, rayPoint_one, rayPoint_two]
  refine ⟨fun i => ?_, by field_simp, fun i => ?_⟩
  · fin_cases i
    · exact (rayPoint_zero μ y).symm ▸ div_nonneg (mul_nonneg hf.le h0) hd.le
    · exact (rayPoint_one μ y).symm ▸ div_nonneg h1 hd.le
    · exact (rayPoint_two μ y).symm ▸ div_nonneg h2 hd.le
  · fin_cases i
    · exact (rayPoint_zero μ y).symm ▸ ((div_lt_one hd).2 (by linarith)).ne
    · exact (rayPoint_one μ y).symm ▸ ((div_lt_one hd).2 (by linarith)).ne
    · exact (rayPoint_two μ y).symm ▸ ((div_lt_one hd).2 (by linarith)).ne

/-- The flow and its inverse. -/
theorem rayPoint_neg_rayPoint (μ : ℝ) {y : Fin 3 → ℝ} (hy : y ∈ idealTriangle) :
    rayPoint (-μ) (rayPoint μ y) = y := by
  have hd := (raySum_pos μ hy).ne'
  have hf : 0 < rayFactor μ y := Real.exp_pos _
  have hs := idealTriangle_sum_three hy
  have h12 := idealTriangle_add_pos hy
  have e : rayFactor (-μ) (rayPoint μ y) = (rayFactor μ y)⁻¹ := by
    rw [rayFactor, rayFactor, ← Real.exp_neg, rayPoint_one, rayPoint_two, ← add_div,
      div_div_div_cancel_right₀ hd, neg_mul]
  have e0 : rayFactor (-μ) (rayPoint μ y) * rayPoint μ y 0 =
      y 0 / (rayFactor μ y * y 0 + y 1 + y 2) := by
    rw [e, rayPoint_zero, ← mul_div_assoc, inv_mul_cancel_left₀ hf.ne']
  have e1 : rayFactor (-μ) (rayPoint μ y) * rayPoint μ y 0 + rayPoint μ y 1 + rayPoint μ y 2 =
      1 / (rayFactor μ y * y 0 + y 1 + y 2) := by
    rw [e0, rayPoint_one, rayPoint_two, ← add_div, ← add_div, hs]
  refine fin3_ext_cyclic 0 ?_ ?_ ?_
  · rw [rayPoint_zero, e1, e0, div_div_div_cancel_right₀ hd, div_one]
  · change rayPoint (-μ) (rayPoint μ y) 1 = y 1
    rw [rayPoint_one, e1, rayPoint_one, div_div_div_cancel_right₀ hd, div_one]
  · change rayPoint (-μ) (rayPoint μ y) 2 = y 2
    rw [rayPoint_two, e1, rayPoint_two, div_div_div_cancel_right₀ hd, div_one]

/-- The flow is continuous on the triangle. -/
theorem continuous_rayPoint (μ : ℝ) : Continuous fun y : idealTriangle => rayPoint μ y := by
  have hc : ∀ i : Fin 3, Continuous fun y : idealTriangle => (y : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  have hf : Continuous fun y : idealTriangle => rayFactor μ y :=
    Real.continuous_exp.comp (continuous_const.mul ((hc 1).div ((hc 1).add (hc 2))
      fun y => (idealTriangle_add_pos y.2).ne'))
  have hd : Continuous fun y : idealTriangle =>
      rayFactor μ y * (y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2 :=
    ((hf.mul (hc 0)).add (hc 1)).add (hc 2)
  have hd' := fun y : idealTriangle => (raySum_pos μ y.2).ne'
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((hf.mul (hc 0)).div hd hd').congr fun y => (rayPoint_zero μ y).symm
  · exact ((hc 1).div hd hd').congr fun y => (rayPoint_one μ y).symm
  · exact ((hc 2).div hd hd').congr fun y => (rayPoint_two μ y).symm

/-- The flow on the rays from the vertex `0`, as a homeomorphism of the ideal triangle. -/
def rayHomeomorph (μ : ℝ) : idealTriangle ≃ₜ idealTriangle where
  toFun y := ⟨rayPoint μ y, rayPoint_mem μ y.2⟩
  invFun y := ⟨rayPoint (-μ) y, rayPoint_mem (-μ) y.2⟩
  left_inv y := Subtype.ext (rayPoint_neg_rayPoint μ y.2)
  right_inv y := Subtype.ext (by simpa using rayPoint_neg_rayPoint (-μ) y.2)
  continuous_toFun := (continuous_rayPoint μ).subtype_mk _
  continuous_invFun := (continuous_rayPoint (-μ)).subtype_mk _

/-- The flow maps every side into itself. -/
theorem rayHomeomorph_eq_zero (μ : ℝ) (k : Fin 3) (y : idealTriangle) (hy : (y : Fin 3 → ℝ) k = 0) :
    (rayHomeomorph μ y : Fin 3 → ℝ) k = 0 := by
  change rayPoint μ y k = 0
  fin_cases k
  · exact (rayPoint_zero μ y).trans (by
      rw [show (y : Fin 3 → ℝ) 0 = 0 from hy, mul_zero, zero_div])
  · exact (rayPoint_one μ y).trans (by rw [show (y : Fin 3 → ℝ) 1 = 0 from hy, zero_div])
  · exact (rayPoint_two μ y).trans (by rw [show (y : Fin 3 → ℝ) 2 = 0 from hy, zero_div])

/-! ### The sides of the standard triangle -/

/-- A point of the side `k` of the standard triangle in normal position. -/
theorem triRot_smul_of_sideFn_eq_zero (k : Fin 3) {z : ℍ} (hz : sideFn k z = 0) :
    ((triRot k • z : ℍ) : ℂ) = Real.sqrt (sideFn (k + 2) z / sideFn (k + 1) z) * Complex.I := by
  have him : 0 < (z : ℂ).im := z.coe_im_pos
  have hz0 := z.ne_zero
  fin_cases k
  · change ((triRot 0 • z : ℍ) : ℂ) = Real.sqrt (-(z : ℂ).re / (Complex.normSq z + (z : ℂ).re)) *
      Complex.I
    replace hz : (z : ℂ).re + 1 = 0 := hz
    rw [triRot_zero_smul_coe]
    generalize (z : ℂ) = w at him hz
    have hw : w + 1 = w.im * Complex.I := by
      apply Complex.ext <;> simp [hz]
    have e : -w.re / (Complex.normSq w + w.re) = (w.im⁻¹) ^ 2 := by
      rw [Complex.normSq_apply, eq_neg_of_add_eq_zero_left hz]
      field_simp
      ring
    have : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 him.ne'
    rw [hw, e, Real.sqrt_sq (inv_pos.2 him).le, Complex.ofReal_inv]
    field_simp
    simp
  · change ((triRot 1 • z : ℍ) : ℂ) = Real.sqrt (((z : ℂ).re + 1) / -(z : ℂ).re) * Complex.I
    replace hz : Complex.normSq (z : ℂ) + (z : ℂ).re = 0 := hz
    rw [triRot_one_smul_coe, div_eq_iff hz0]
    generalize (z : ℂ) = w at him hz
    rw [Complex.normSq_apply] at hz
    have hre : 0 < -w.re := by nlinarith
    have e : (w.re + 1) / -w.re = (w.im / -w.re) ^ 2 := by
      rw [div_pow, div_eq_div_iff hre.ne' (pow_pos hre 2).ne']
      linear_combination w.re * hz
    have hre' : w.re ≠ 0 := by linarith
    rw [e, Real.sqrt_sq (div_pos him hre).le]
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.mul_im]
      field_simp
      linear_combination -hz
    · simp only [Complex.neg_im, Complex.add_im, Complex.one_im, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.mul_im]
      field_simp
      ring
  · change ((triRot 2 • z : ℍ) : ℂ) =
      Real.sqrt ((Complex.normSq z + (z : ℂ).re) / ((z : ℂ).re + 1)) * Complex.I
    replace hz : (z : ℂ).re = 0 := neg_eq_zero.1 hz
    rw [triRot_two, one_smul]
    generalize (z : ℂ) = w at him hz
    have e : (Complex.normSq w + w.re) / (w.re + 1) = w.im ^ 2 := by
      rw [Complex.normSq_apply, hz]
      ring
    rw [e, Real.sqrt_sq him.le]
    apply Complex.ext <;> simp [hz]
/-- A parametrisation of the standard ideal triangle that puts the corner `2` at `0`, moved by the
rotation that sends the side `k` of this triangle to the half-line from `0` to `∞`, puts the corner
`k` at `0`. -/
theorem IsStandardFace.triRot_smul {c : idealTriangle → ℍ} (h : IsStandardFace c 2) (k : Fin 3) :
    IsStandardFace (fun y => triRot k • c y) k := by
  have e0 : triRot 0 = standardRotation := rfl
  have e1 : triRot 1 = standardRotation * standardRotation := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [triRot, standardRotation, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases k
  · change IsStandardFace (fun y => triRot 0 • c y) 0
    rw [e0]
    exact h.rotate
  · change IsStandardFace (fun y => triRot 1 • c y) 1
    have h' := h.rotate.rotate
    simp only [smul_smul] at h'
    rw [e1]
    exact h'
  · change IsStandardFace (fun y => triRot 2 • c y) 2
    simpa [triRot_two] using h

/-! ### The smooth parametrisation -/

variable {κ : Fin 3 → ℝ}

/-- The weights of the three vertices for the shifts `κ`. -/
def smoothWeight (κ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![κ 2 ^ 2, (κ 1 ^ 2)⁻¹, 1]

/-- The weights are positive. -/
theorem smoothWeight_pos (hκ : ∀ i, 0 < κ i) (i : Fin 3) : 0 < smoothWeight κ i := by
  have h1 := hκ 1
  have h2 := hκ 2
  fin_cases i
  · exact pow_pos h2 2
  · exact inv_pos.2 (pow_pos h1 2)
  · exact one_pos

/-- The exponent of the flow on the rays for the shifts `κ`. -/
def smoothExponent (κ : Fin 3 → ℝ) : ℝ :=
  -2 * Real.log (κ 0 * κ 1 * κ 2)

/-- The smooth parametrisation of the standard ideal triangle with the shifts `κ`. -/
def smoothFace (κ : Fin 3 → ℝ) (hκ : ∀ i, 0 < κ i) (y : idealTriangle) : ℍ :=
  stdFace (smoothWeight κ) (smoothWeight_pos hκ) 2 (rayHomeomorph (smoothExponent κ) y)

/-- The smooth parametrisation, as a complex number. -/
theorem coe_smoothFace (hκ : ∀ i, 0 < κ i) (y : idealTriangle) :
    (smoothFace κ hκ y : ℂ) = stdTri ((y : Fin 3 → ℝ) 2)
      (κ 2 ^ 2 * (rayFactor (smoothExponent κ) y * (y : Fin 3 → ℝ) 0))
      ((κ 1 ^ 2)⁻¹ * (y : Fin 3 → ℝ) 1) := by
  have hd := raySum_pos (smoothExponent κ) y.2
  change stdTri (1 * rayPoint _ y 2) (κ 2 ^ 2 * rayPoint _ y 0) ((κ 1 ^ 2)⁻¹ * rayPoint _ y 1) = _
  rw [rayPoint_zero, rayPoint_one, rayPoint_two, ← stdTri_smul (inv_pos.2 hd) ((y : Fin 3 → ℝ) 2)]
  congr 1 <;> field_simp

/-- The smooth parametrisation is continuous. -/
theorem continuous_smoothFace (hκ : ∀ i, 0 < κ i) : Continuous (smoothFace κ hκ) := by
  refine Continuous.comp ?_ (rayHomeomorph _).continuous
  refine continuous_of_coe _ (continuous_iff_continuousAt.2 fun y => ?_)
  exact (continuousAt_stdFacePoint (smoothWeight κ) 2
    (stdFace_sideFn (smoothWeight_pos hκ) 2 y).1.ne').comp continuousAt_subtype_val

/-- The smooth parametrisation puts the corner `2` at `0`. -/
theorem isStandardFace_smoothFace (hκ : ∀ i, 0 < κ i) : IsStandardFace (smoothFace κ hκ) 2 :=
  IsStandardFace.comp_homeomorph ⟨stdFace_injective _ 2, range_stdFace _ 2,
    tendsto_stdFace_zero _ 2, tendsto_stdFace_im_atTop _ 2, tendsto_stdFace_neg_one _ 2⟩ _
    (rayHomeomorph_eq_zero _)

/-- The factor of the ray through the vertex `2`. -/
theorem rayFactor_of_one_eq_zero (μ : ℝ) {y : Fin 3 → ℝ} (h : y 1 = 0) : rayFactor μ y = 1 := by
  rw [rayFactor, h, zero_div, mul_zero, Real.exp_zero]

/-- The factor of the ray through the vertex `1`. -/
theorem rayFactor_smoothExponent (hκ : ∀ i, 0 < κ i) {y : Fin 3 → ℝ} (h : y 2 = 0)
    (h1 : y 1 ≠ 0) : rayFactor (smoothExponent κ) y = ((κ 0 * κ 1 * κ 2) ^ 2)⁻¹ := by
  have hp : 0 < κ 0 * κ 1 * κ 2 := mul_pos (mul_pos (hκ 0) (hκ 1)) (hκ 2)
  rw [rayFactor, smoothExponent, h, add_zero, div_self h1, mul_one, neg_mul, Real.exp_neg,
    ← Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (pow_pos hp 2)]

/-- The parametrisation of the side `k` in normal form. -/
theorem triRot_smul_smoothFace (hκ : ∀ i, 0 < κ i) (k : Fin 3) (y : idealTriangle)
    (hy : (y : Fin 3 → ℝ) (k + 2) = 0) :
    ((triRot k • smoothFace κ hκ y : ℍ) : ℂ) =
      (κ k * Real.sqrt ((y : Fin 3 → ℝ) (k + 1) / (y : Fin 3 → ℝ) k) : ℝ) * Complex.I := by
  obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts y
  have hk0 := hκ 0
  have hk1 := hκ 1
  have hk2 := hκ 2
  have hac : 0 < (y : Fin 3 → ℝ) 2 + (κ 1 ^ 2)⁻¹ * (y : Fin 3 → ℝ) 1 := by
    have := weighted_add_pos one_pos (inv_pos.2 (pow_pos hk1 2)) h2 h1 (by linarith)
    linarith
  obtain ⟨s0, s1, s2⟩ := stdTri_sideFn hac (coe_smoothFace hκ y)
  have key : sideFn k (smoothFace κ hκ y) = 0 ∧
      sideFn (k + 2) (smoothFace κ hκ y) / sideFn (k + 1) (smoothFace κ hκ y) =
        κ k ^ 2 * ((y : Fin 3 → ℝ) (k + 1) / (y : Fin 3 → ℝ) k) := by
    obtain ⟨p0, p1⟩ := idealTriangle_pos_of_side y.2 hy
    fin_cases k
    · replace hy : (y : Fin 3 → ℝ) 2 = 0 := hy
      replace p1 : 0 < (y : Fin 3 → ℝ) 1 := p1
      replace p0 : 0 < (y : Fin 3 → ℝ) 0 := p0
      change sideFn 0 (smoothFace κ hκ y) = 0 ∧ sideFn 2 (smoothFace κ hκ y) /
        sideFn 1 (smoothFace κ hκ y) = κ 0 ^ 2 * ((y : Fin 3 → ℝ) 1 / (y : Fin 3 → ℝ) 0)
      refine ⟨(mul_eq_zero.1 (s0.trans hy)).resolve_left hac.ne', ?_⟩
      rw [← mul_div_mul_left _ _ hac.ne', s1, s2, rayFactor_smoothExponent hκ hy p1.ne']
      field_simp
    · replace hy : (y : Fin 3 → ℝ) 0 = 0 := hy
      replace p0 : 0 < (y : Fin 3 → ℝ) 1 := p0
      change sideFn 1 (smoothFace κ hκ y) = 0 ∧ sideFn 0 (smoothFace κ hκ y) /
        sideFn 2 (smoothFace κ hκ y) = κ 1 ^ 2 * ((y : Fin 3 → ℝ) 2 / (y : Fin 3 → ℝ) 1)
      refine ⟨(mul_eq_zero.1 (s1.trans (by rw [hy, mul_zero, mul_zero]))).resolve_left hac.ne', ?_⟩
      rw [← mul_div_mul_left _ _ hac.ne', s0, s2]
      field_simp
    · replace hy : (y : Fin 3 → ℝ) 1 = 0 := hy
      replace p0 : 0 < (y : Fin 3 → ℝ) 2 := p0
      change sideFn 2 (smoothFace κ hκ y) = 0 ∧ sideFn 1 (smoothFace κ hκ y) /
        sideFn 0 (smoothFace κ hκ y) = κ 2 ^ 2 * ((y : Fin 3 → ℝ) 0 / (y : Fin 3 → ℝ) 2)
      refine ⟨(mul_eq_zero.1 (s2.trans (by rw [hy, mul_zero]))).resolve_left hac.ne', ?_⟩
      rw [← mul_div_mul_left _ _ hac.ne', s0, s1, rayFactor_of_one_eq_zero _ hy, one_mul,
        mul_div_assoc]
  rw [triRot_smul_of_sideFn_eq_zero k key.1, key.2, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hκ k).le]

/-- Only the points of the side `k` are sent to the side `k` of the standard triangle. -/
theorem eq_zero_of_triRot_smul_smoothFace_re (hκ : ∀ i, 0 < κ i) (k : Fin 3) (y : idealTriangle)
    (h : ((triRot k • smoothFace κ hκ y : ℍ) : ℂ).re = 0) : (y : Fin 3 → ℝ) (k + 2) = 0 := by
  obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts y
  have hk1 := hκ 1
  have hk2 := hκ 2
  have hac : 0 < (y : Fin 3 → ℝ) 2 + (κ 1 ^ 2)⁻¹ * (y : Fin 3 → ℝ) 1 := by
    have := weighted_add_pos one_pos (inv_pos.2 (pow_pos hk1 2)) h2 h1 (by linarith)
    linarith
  obtain ⟨s0, s1, s2⟩ := stdTri_sideFn hac (coe_smoothFace hκ y)
  have hf : 0 < rayFactor (smoothExponent κ) y := Real.exp_pos _
  have hk := (triRot_smul_re_eq_zero_iff k _).1 h
  fin_cases k
  · have hk' : sideFn 0 (smoothFace κ hκ y : ℂ) = 0 := hk
    exact s0.symm.trans (by rw [hk', mul_zero])
  · have hk' : sideFn 1 (smoothFace κ hκ y : ℂ) = 0 := hk
    rw [hk', mul_zero] at s1
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 s1.symm).resolve_left (pow_pos hk2 2).ne')).resolve_left
      hf.ne')
  · have hk' : sideFn 2 (smoothFace κ hκ y : ℂ) = 0 := hk
    rw [hk', mul_zero] at s2
    exact (mul_eq_zero.1 s2.symm).resolve_left (inv_pos.2 (pow_pos hk1 2)).ne'

/-- The product of the glued points of two sides with the same shift, in normal position. -/
theorem triRot_smul_smoothFace_mul {κ' : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) (hκ' : ∀ i, 0 < κ' i)
    {k k' : Fin 3} {y y' : idealTriangle} (hside : κ k = κ' k') (hy : (y : Fin 3 → ℝ) (k + 2) = 0)
    (hy' : (y' : Fin 3 → ℝ) (k' + 2) = 0) (e1 : (y' : Fin 3 → ℝ) k' = (y : Fin 3 → ℝ) (k + 1))
    (e2 : (y' : Fin 3 → ℝ) (k' + 1) = (y : Fin 3 → ℝ) k) :
    ((triRot k • smoothFace κ hκ y : ℍ) : ℂ) * ((triRot k' • smoothFace κ' hκ' y' : ℍ) : ℂ) =
      -((κ k ^ 2 : ℝ) : ℂ) := by
  obtain ⟨a0, a1⟩ := idealTriangle_pos_of_side y.2 hy
  rw [triRot_smul_smoothFace _ k y hy, triRot_smul_smoothFace _ k' y' hy', ← hside, e1, e2,
    mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, mul_neg_one, mul_mul_mul_comm,
    ← Real.sqrt_mul (div_pos a1 a0).le, div_mul_div_cancel₀ a0.ne', div_self a1.ne', Real.sqrt_one,
    mul_one, sq]

end Teichmuller
