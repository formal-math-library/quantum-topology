/-
The torus `Circle × Circle` is a surface of type `(1, 0, 0)`.
-/
import Canon.Surface.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The torus as a surface of genus one

The standard closed surface of genus one, `Surface.standard 1`, is the surface of revolution
`z² = (1 - x² - y²) (x² + y² - 1/9)` in `ℝ³`.  In terms of `u = x² + y²` the equation reads
`(u - 5/9)² + z² = (4/9)²`, a circle, so the surface is parametrised by two points of the unit
circle of `ℂ`: the direction `a` of `(x, y)` and the point `b = (9/4) (u - 5/9 + i z)`.  This file
turns the parametrisation into a homeomorphism `Circle × Circle ≃ₜ Surface.standard 1`.
-/

open Complex

noncomputable section

namespace Surface

/-- Membership in the standard surface of genus one, with the product over `Fin 1` evaluated. -/
theorem mem_standard_one (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ standard 1 ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9) := by
  simp only [standard, Set.mem_ofPred_eq, Finset.univ_unique, Finset.prod_singleton]
  norm_num

/-- For a point of the unit circle, the squares of real and imaginary part add up to one. -/
theorem circle_re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- The real part of a point of the unit circle lies in `[-1, 1]`. -/
theorem circle_re_mem (b : Circle) : -1 ≤ (b : ℂ).re ∧ (b : ℂ).re ≤ 1 := by
  have h := circle_re_sq_add_im_sq b
  constructor <;> nlinarith [sq_nonneg (b : ℂ).im]

/-- The parametrisation of the torus of revolution `Surface.standard 1` by two angles, as a map
into `ℝ³`. -/
def torusParam (p : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) * (p.1 : ℂ).re,
    Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) * (p.1 : ℂ).im,
    4 / 9 * (p.2 : ℂ).im]

theorem torusParam_mem (p : Circle × Circle) : torusParam p ∈ standard 1 := by
  rw [mem_standard_one]
  have ha := circle_re_sq_add_im_sq p.1
  have hb := circle_re_sq_add_im_sq p.2
  have hb' := circle_re_mem p.2
  have hs : Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) ^ 2 = 5 / 9 + 4 / 9 * (p.2 : ℂ).re :=
    Real.sq_sqrt (by linarith [hb'.1])
  simp only [torusParam, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have e1 : (Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) * (p.1 : ℂ).re) ^ 2 +
      (Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) * (p.1 : ℂ).im) ^ 2 =
      5 / 9 + 4 / 9 * (p.2 : ℂ).re := by
    rw [mul_pow, mul_pow, ← mul_add, ha, mul_one, hs]
  nlinarith [e1, hb]

theorem continuous_torusParam : Continuous torusParam := by
  unfold torusParam
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    fun_prop
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    fun_prop

/-- On the standard surface of genus one, `x² + y²` lies in `[1/9, 1]`. -/
theorem standard_one_bounds {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard 1) :
    1 / 9 ≤ q 0 ^ 2 + q 1 ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
  rw [mem_standard_one] at hq
  have h0 : 0 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9) := by
    rw [← hq]; positivity
  constructor <;> nlinarith [h0]

/-- The direction of `(x, y)` for a point of the standard surface of genus one. -/
def torusAngleOne (q : standard 1) : Circle :=
  ⟨((q : EuclideanSpace ℝ (Fin 3)) 0 / Real.sqrt ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) : ℝ) +
    ((q : EuclideanSpace ℝ (Fin 3)) 1 / Real.sqrt ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) : ℝ) * I, by
    have hb := standard_one_bounds q.2
    have hpos : 0 < (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
      linarith [hb.1]
    have hs : Real.sqrt ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) ^ 2 =
        (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 :=
      Real.sq_sqrt hpos.le
    have hne : Real.sqrt ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    field_simp
    nlinarith [hs]⟩

/-- The position of a point of the standard surface of genus one on its profile circle
`(u - 5/9)² + z² = (4/9)²`, where `u = x² + y²`. -/
def torusAngleTwo (q : standard 1) : Circle :=
  ⟨(9 / 4 * ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 5 / 9) :
      ℝ) + (9 / 4 * (q : EuclideanSpace ℝ (Fin 3)) 2 : ℝ) * I, by
    have hq := (mem_standard_one _).1 q.2
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [hq]⟩

theorem torusParam_apply_zero (p : Circle × Circle) :
    torusParam p 0 = Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) * (p.1 : ℂ).re := rfl

theorem torusParam_apply_one (p : Circle × Circle) :
    torusParam p 1 = Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) * (p.1 : ℂ).im := rfl

theorem torusParam_apply_two (p : Circle × Circle) :
    torusParam p 2 = 4 / 9 * (p.2 : ℂ).im := rfl

/-- Along the parametrisation, `x² + y² = 5/9 + (4/9) Re b`. -/
theorem torusParam_sq_add_sq (p : Circle × Circle) :
    torusParam p 0 ^ 2 + torusParam p 1 ^ 2 = 5 / 9 + 4 / 9 * (p.2 : ℂ).re := by
  have ha := circle_re_sq_add_im_sq p.1
  have hb' := circle_re_mem p.2
  have hs : Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) ^ 2 = 5 / 9 + 4 / 9 * (p.2 : ℂ).re :=
    Real.sq_sqrt (by linarith [hb'.1])
  rw [torusParam_apply_zero, torusParam_apply_one, mul_pow, mul_pow, ← mul_add, ha, mul_one, hs]

/-- The torus `Circle × Circle` is homeomorphic to the standard closed surface of genus one, by
`(a, b) ↦ (ρ · Re a, ρ · Im a, (4/9) Im b)` with `ρ = √(5/9 + (4/9) Re b)`. -/
def torusHomeomorphStandard : Circle × Circle ≃ₜ standard 1 where
  toFun p := ⟨torusParam p, torusParam_mem p⟩
  invFun q := (torusAngleOne q, torusAngleTwo q)
  left_inv p := by
    have hb' := circle_re_mem p.2
    have hpos : 0 < 5 / 9 + 4 / 9 * (p.2 : ℂ).re := by linarith [hb'.1]
    have hne : Real.sqrt (5 / 9 + 4 / 9 * (p.2 : ℂ).re) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine Prod.ext (Circle.ext ?_) (Circle.ext ?_)
    · apply Complex.ext
      · simp only [torusAngleOne, add_re, ofReal_re,
          mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
        rw [torusParam_sq_add_sq, torusParam_apply_zero]
        exact mul_div_cancel_left₀ _ hne
      · simp only [torusAngleOne, add_im, ofReal_im,
          mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        rw [torusParam_sq_add_sq, torusParam_apply_one]
        exact mul_div_cancel_left₀ _ hne
    · apply Complex.ext
      · simp only [torusAngleTwo, add_re, ofReal_re,
          mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
        rw [torusParam_sq_add_sq]
        ring
      · simp only [torusAngleTwo, add_im, ofReal_im,
          mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        rw [torusParam_apply_two]
        ring
  right_inv q := by
    have hb := standard_one_bounds q.2
    have hpos : 0 < (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
      linarith [hb.1]
    have hne : Real.sqrt ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hu : 5 / 9 + 4 / 9 * (9 / 4 * ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 5 / 9)) =
        (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by ring
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, torusParam_apply_zero, torusAngleOne, torusAngleTwo, add_re,
        ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, hu]
      field_simp
    · simp only [Fin.mk_one, torusParam_apply_one, torusAngleOne, torusAngleTwo, add_re, add_im,
        ofReal_re, mul_re, mul_im, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        zero_add, hu]
      field_simp
    · simp only [Fin.reduceFinMk, torusParam_apply_two, torusAngleTwo, add_im,
        ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero, zero_add]
      ring
  continuous_toFun := continuous_torusParam.subtype_mk _
  continuous_invFun := by
    have h0 : Continuous fun q : standard 1 => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
    have h1 : Continuous fun q : standard 1 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
    have h2 : Continuous fun q : standard 1 => (q : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
    have hne : ∀ q : standard 1, Real.sqrt ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) ≠ 0 := fun q =>
      (Real.sqrt_pos.2 (by linarith [(standard_one_bounds q.2).1])).ne'
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact ((Complex.continuous_ofReal.comp (h0.div (by fun_prop) hne)).add
        ((Complex.continuous_ofReal.comp (h1.div (by fun_prop) hne)).mul continuous_const))
    · fun_prop

/-- A space homeomorphic to the standard closed surface of genus `g` is a closed surface of
genus `g`: no discs and no points are removed. -/
theorem isOfType_of_homeomorph_standard {S : Type*} [TopologicalSpace S] {g : ℕ}
    (e : S ≃ₜ standard g) : IsOfType S g 0 0 := by
  refine ⟨fun j => j.elim0, ∅, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, rfl, ⟨?_⟩⟩
  have h : ((⋃ j : Fin 0, (Fin.elim0 j : EuclideanSpace ℝ (Fin 2) → standard g) ''
      Metric.ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = Set.univ := by
    simp
  exact e.trans ((Homeomorph.Set.univ (standard g)).symm.trans (Homeomorph.setCongr h.symm))

/-- The torus `Circle × Circle` is a closed orientable surface of genus one. -/
theorem isOfType_torus : IsOfType (Circle × Circle) 1 0 0 :=
  isOfType_of_homeomorph_standard torusHomeomorphStandard

end Surface
