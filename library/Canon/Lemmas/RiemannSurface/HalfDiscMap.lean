import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The conformal map from the disc onto the half disc

With the roots of positive real part, the quotient of `(1 + i) √(1 + u) - √(2 - 2 u)` by
`(1 + i) √(1 + u) + √(2 - 2 u)` maps the closed unit disc onto its closed upper half.  It is
holomorphic inside and takes the lower half of the unit circle to the diameter.
-/

noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace HalfDisc

/-- The conformal map from the disc onto its upper half. -/
def toHalf (u : ℂ) : ℂ :=
  ((1 + I) * (1 + u).sqrt - (2 * (1 - u)).sqrt) / ((1 + I) * (1 + u).sqrt + (2 * (1 - u)).sqrt)

/-- The inverse map, from the upper half of the disc onto the disc. -/
def ofHalf (z : ℂ) : ℂ :=
  ((1 + z) ^ 2 - I * (1 - z) ^ 2) / ((1 + z) ^ 2 + I * (1 - z) ^ 2)

/-- The square of the root. -/
theorem sqrt_sq (w : ℂ) : w.sqrt ^ 2 = w := by
  simp [Complex.sqrt]

/-- The root has nonnegative real part. -/
theorem sqrt_re_nonneg (w : ℂ) : 0 ≤ w.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  exact Real.sqrt_nonneg _

/-- A root of a number of positive real part lies in the sector around the positive axis. -/
theorem abs_im_sqrt_le {w : ℂ} (hw : 0 ≤ w.re) : |w.sqrt.im| ≤ w.sqrt.re := by
  have h := congrArg re (sqrt_sq w)
  rw [sq, mul_re] at h
  exact abs_le_of_sq_le_sq (by nlinarith) (sqrt_re_nonneg w)

/-- The product of the root of `1 + u` and the conjugate of the root of `2 - 2 u`. -/
theorem exists_product {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ∃ p q : ℝ, (1 + u).sqrt * conj (2 * (1 - u)).sqrt = p + q * I ∧ |q| ≤ p ∧
      p ^ 2 - q ^ 2 = 2 * (1 - ‖u‖ ^ 2) ∧ p * q = 2 * u.im := by
  have h1 : |u.re| ≤ 1 := (abs_re_le_norm u).trans hu
  rw [abs_le] at h1
  have ha := abs_im_sqrt_le (w := 1 + u) (by simp; linarith)
  have hb := abs_im_sqrt_le (w := 2 * (1 - u)) (by simp; linarith)
  set a := (1 + u).sqrt with hadef
  set b := (2 * (1 - u)).sqrt with hbdef
  have hsq : (a * conj b) ^ 2 = 2 * ((1 + u) * (1 - conj u)) := by
    rw [mul_pow, ← map_pow, hadef, hbdef, sqrt_sq, sqrt_sq, map_mul, map_sub, map_one,
      conj_ofNat]
    ring
  have hp : 0 ≤ (a * conj b).re := by
    have h2 := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    rw [← abs_mul] at h2
    have h3 := neg_abs_le (a.im * b.im)
    simp
    linarith
  have hre := congrArg re hsq
  have him := congrArg im hsq
  have hn : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have h4 : (a * conj b).re ^ 2 - (a * conj b).im ^ 2 = 2 * (1 - ‖u‖ ^ 2) := by
    rw [hn]
    rw [sq, mul_re] at hre
    refine (by ring : _ = _).trans (hre.trans ?_)
    simp
    ring
  have h5 : (a * conj b).re * (a * conj b).im = 2 * u.im := by
    rw [sq, mul_im] at him
    have h6 : (2 * ((1 + u) * (1 - conj u))).im = 4 * u.im := by
      simp
      ring
    linarith
  refine ⟨_, _, (re_add_im _).symm, abs_le_of_sq_le_sq ?_ hp, h4, h5⟩
  nlinarith [norm_nonneg u]

/-- The denominator of the map does not vanish, and the map has values in the upper half disc. -/
theorem toHalf_spec {u : ℂ} (hu : ‖u‖ ≤ 1) :
    (1 + I) * (1 + u).sqrt + (2 * (1 - u)).sqrt ≠ 0 ∧ ‖toHalf u‖ ≤ 1 ∧ 0 ≤ (toHalf u).im ∧
      (‖u‖ = 1 → u.im ≤ 0 → (toHalf u).im = 0) := by
  obtain ⟨p, q, hpq, hqp, h1, h2⟩ := exists_product hu
  rw [toHalf]
  have ha := sqrt_sq (1 + u)
  have hb := sqrt_sq (2 * (1 - u))
  set a := (1 + u).sqrt
  set b := (2 * (1 - u)).sqrt
  have hm : (1 + I) * a * conj b = (p - q : ℝ) + (p + q : ℝ) * I := by
    rw [mul_assoc, hpq]
    push_cast
    linear_combination (q : ℂ) * I_sq
  have hre : ((1 + I) * a * conj b).re = p - q := by rw [hm]; simp
  have him : ((1 + I) * a * conj b).im = p + q := by rw [hm]; simp
  have hle : normSq ((1 + I) * a - b) ≤ normSq ((1 + I) * a + b) := by
    rw [normSq_add, normSq_sub, hre]
    linarith [(abs_le.1 hqp).2]
  have hD : (1 + I) * a + b ≠ 0 := by
    intro h
    rw [h, map_zero] at hle
    have hN := normSq_eq_zero.1 (hle.antisymm (normSq_nonneg _))
    have hb0 : b = 0 := by linear_combination (1 / 2) * h - (1 / 2) * hN
    have ha0 : (1 + I) * a = 0 := by linear_combination h - hb0
    have ha' : a = 0 := (mul_eq_zero.1 ha0).resolve_left fun h' => by
      have := congrArg re h'
      simp at this
    rw [ha'] at ha
    rw [hb0] at hb
    have : (4 : ℂ) = 0 := by linear_combination -2 * ha - hb
    norm_num at this
  have hpos := normSq_pos.2 hD
  have h3 : (((1 + I) * a - b) / ((1 + I) * a + b)).im =
      2 * (p + q) / normSq ((1 + I) * a + b) := by
    rw [div_im, ← sub_div, ← him]
    congr 1
    simp only [sub_im, add_re, sub_re, add_im, mul_im, conj_re, conj_im]
    ring
  refine ⟨hD, ?_, ?_, fun hu1 hu2 => ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 hD)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    exact hle
  · rw [h3]
    exact div_nonneg (by linarith [(abs_le.1 hqp).1]) hpos.le
  · rw [h3]
    rw [hu1] at h1
    have h4 : (p + q) * (p - q) = 0 := by linear_combination h1
    have h5 : p + q = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · have hp := (abs_nonneg q).trans hqp
        have : q = p := by linarith
        subst this
        nlinarith
    rw [h5, mul_zero, zero_div]

/-- The map is injective: `ofHalf` is a left inverse. -/
theorem ofHalf_toHalf {u : ℂ} (hu : ‖u‖ ≤ 1) : ofHalf (toHalf u) = u := by
  have hD := (toHalf_spec hu).1
  rw [toHalf]
  have ha := sqrt_sq (1 + u)
  have hb := sqrt_sq (2 * (1 - u))
  set a := (1 + u).sqrt
  set b := (2 * (1 - u)).sqrt
  set D := (1 + I) * a + b with hDdef
  have h1 : 1 + ((1 + I) * a - b) / D = 2 * (1 + I) * a / D := by
    rw [eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD, hDdef]; ring
  have h2 : 1 - ((1 + I) * a - b) / D = 2 * b / D := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD, hDdef]; ring
  have h3 : (1 + ((1 + I) * a - b) / D) ^ 2 = 8 * I * (1 + u) / D ^ 2 := by
    rw [h1, div_pow, ← ha]
    congr 1
    linear_combination 4 * a ^ 2 * I_sq
  have h4 : (1 - ((1 + I) * a - b) / D) ^ 2 = 8 * (1 - u) / D ^ 2 := by
    rw [h2, div_pow]
    congr 1
    linear_combination 4 * hb
  rw [ofHalf, h3, h4]
  have h5 : 8 * I * (1 + u) / D ^ 2 + I * (8 * (1 - u) / D ^ 2) = 16 * I / D ^ 2 := by ring
  have h6 : 8 * I * (1 + u) / D ^ 2 - I * (8 * (1 - u) / D ^ 2) = 16 * I * u / D ^ 2 := by ring
  rw [h5, h6, div_div_div_cancel_right₀ (pow_ne_zero 2 hD),
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) I_ne_zero)]

/-- The denominator of the inverse map does not vanish on the upper half disc, and the inverse map
has values in the disc; it takes the diameter to the lower half of the circle. -/
theorem ofHalf_spec {z : ℂ} (hz : ‖z‖ ≤ 1) (hz' : 0 ≤ z.im) :
    (1 + z) ^ 2 + I * (1 - z) ^ 2 ≠ 0 ∧ ‖ofHalf z‖ ≤ 1 ∧
      (z.im = 0 → ‖ofHalf z‖ = 1 ∧ (ofHalf z).im ≤ 0) := by
  set A := (1 + z) ^ 2 with hA
  set B := (1 - z) ^ 2 with hB
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, normSq_apply] at this
    nlinarith
  have hAB : (A * conj B).im = 4 * (1 - z.re ^ 2 - z.im ^ 2) * z.im := by
    simp only [hA, hB, sq, map_mul, map_sub, map_one, mul_im, mul_re, add_re, add_im, sub_re,
      sub_im, one_re, one_im, conj_re, conj_im]
    ring
  have h0 : 0 ≤ (A * conj B).im := by
    rw [hAB]
    have : 0 ≤ 1 - z.re ^ 2 - z.im ^ 2 := by linarith
    positivity
  have h1 : (A * conj (I * B)).re = (A * conj B).im := by
    simp
    ring
  have hle : normSq (A - I * B) ≤ normSq (A + I * B) := by
    rw [normSq_add, normSq_sub, h1]
    linarith
  have hD : A + I * B ≠ 0 := by
    intro h
    rw [h, map_zero] at hle
    have hN := normSq_eq_zero.1 (hle.antisymm (normSq_nonneg _))
    have h2 : (1 + z) ^ 2 = 0 := by linear_combination (1 / 2) * h + (1 / 2) * hN
    have h3 : I * (1 - z) ^ 2 = 0 := by linear_combination (1 / 2) * h - (1 / 2) * hN
    have h4 := pow_eq_zero_iff two_ne_zero |>.1 h2
    have h5 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_left I_ne_zero)
    have : (2 : ℂ) = 0 := by linear_combination h4 + h5
    norm_num at this
  refine ⟨hD, ?_, fun h => ?_⟩
  · rw [ofHalf, norm_div, div_le_one (norm_pos_iff.2 hD),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    exact hle
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl h⟩
    have hAx : A = ((1 + x) ^ 2 : ℝ) := by rw [hA]; push_cast; rfl
    have hBx : B = ((1 - x) ^ 2 : ℝ) := by rw [hB]; push_cast; rfl
    have heq : normSq (A - I * B) = normSq (A + I * B) := by
      rw [normSq_add, normSq_sub, h1, hAB, h]
      ring
    constructor
    · rw [ofHalf, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hD),
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      exact heq
    · change ((A - I * B) / (A + I * B)).im ≤ 0
      rw [div_im, ← sub_div]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
      rw [hAx, hBx]
      simp only [sub_im, add_re, sub_re, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      nlinarith [mul_nonneg (sq_nonneg (1 + x)) (sq_nonneg (1 - x))]

/-- The inverse map is injective on the upper half disc. -/
theorem ofHalf_injOn : InjOn ofHalf {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := by
  rintro z ⟨hz, hz'⟩ w ⟨hw, hw'⟩ h
  have hD := (ofHalf_spec hz hz').1
  have hE := (ofHalf_spec hw hw').1
  rw [ofHalf, ofHalf, div_eq_div_iff hD hE] at h
  have h1 : ((1 + z) * (1 - w) - (1 + w) * (1 - z)) *
      ((1 + z) * (1 - w) + (1 + w) * (1 - z)) = 0 := by
    have h2 : 2 * I * (((1 + z) * (1 - w)) ^ 2 - ((1 + w) * (1 - z)) ^ 2) = 0 := by
      linear_combination h
    have h3 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination h3
  rcases mul_eq_zero.1 h1 with h | h
  · linear_combination (1 / 2) * h
  · have hzw : z * w = 1 := by linear_combination -(1 / 2) * h
    have hn : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, hzw, norm_one]
    have hz1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
    have hc : w = conj z := by
      have : z * conj z = 1 := by rw [mul_conj, ← Complex.sq_norm, hz1]; simp
      have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz1
      exact mul_left_cancel₀ hz0 (hzw.trans this.symm)
    rw [hc, conj_im] at hw'
    rw [hc]
    exact (conj_eq_iff_im.2 (by linarith)).symm

/-- The map is onto the upper half disc. -/
theorem toHalf_ofHalf {z : ℂ} (hz : ‖z‖ ≤ 1) (hz' : 0 ≤ z.im) : toHalf (ofHalf z) = z := by
  have h := (ofHalf_spec hz hz').2.1
  have h1 := toHalf_spec h
  exact ofHalf_injOn ⟨h1.2.1, h1.2.2.1⟩ ⟨hz, hz'⟩ (ofHalf_toHalf h)

/-- `(1 + i x) / (1 - i x)` is the point of the circle with the angle `2 arctan x`. -/
theorem exp_two_arctan (x : ℝ) :
    exp ((2 * Real.arctan x : ℝ) * I) * (1 - x * I) = 1 + x * I := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hs : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : exp (Real.arctan x * I) * (√(1 + x ^ 2) : ℝ) = 1 + x * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    have : ((√(1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
    push_cast
    field_simp
  have h2 : ((√(1 + x ^ 2) : ℝ) : ℂ) ^ 2 = (1 + x * I) * (1 - x * I) := by
    rw [← ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast
    linear_combination (x : ℂ) ^ 2 * I_sq
  have h3 : (1 + x * I : ℂ) ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
  have h4 : exp ((2 * Real.arctan x : ℝ) * I) = exp (Real.arctan x * I) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  refine mul_left_cancel₀ h3 ?_
  calc (1 + x * I) * (exp ((2 * Real.arctan x : ℝ) * I) * (1 - x * I))
      = (exp (Real.arctan x * I) * (√(1 + x ^ 2) : ℝ)) ^ 2 := by
        rw [mul_pow, h2, h4]; ring
    _ = (1 + x * I) * (1 + x * I) := by rw [h1, sq]

/-- The inverse map takes the point of angle `2 h` to that of angle `2 arctan (tan² h)`. -/
theorem ofHalf_exp {h : ℝ} (hc : Real.cos h ≠ 0) :
    ofHalf (exp ((2 * h : ℝ) * I)) = exp ((2 * Real.arctan (Real.tan h ^ 2) : ℝ) * I) := by
  have hz : exp ((2 * h : ℝ) * I) = exp (h * I) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  set e := exp (h * I) with he
  have he0 : e ≠ 0 := exp_ne_zero _
  have hcs : e = Real.cos h + Real.sin h * I := by
    rw [he, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hone : ((Real.cos h : ℝ) : ℂ) ^ 2 + (Real.sin h : ℝ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq h
  have h1 : 1 + e ^ 2 = 2 * Real.cos h * e := by
    rw [hcs]
    linear_combination (Real.sin h : ℂ) ^ 2 * I_sq - hone
  have h2 : 1 - e ^ 2 = -2 * I * Real.sin h * e := by
    rw [hcs]
    linear_combination (Real.sin h : ℂ) ^ 2 * I_sq - hone
  have hc' : ((Real.cos h : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  have h3 := exp_two_arctan (Real.tan h ^ 2)
  have ht : ((Real.tan h ^ 2 : ℝ) : ℂ) * (Real.cos h : ℝ) ^ 2 = (Real.sin h : ℝ) ^ 2 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul, Real.tan_eq_sin_div_cos, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hc)]
  set E := exp ((2 * Real.arctan (Real.tan h ^ 2) : ℝ) * I)
  set x : ℂ := ((Real.tan h ^ 2 : ℝ) : ℂ)
  set c : ℂ := ((Real.cos h : ℝ) : ℂ)
  set s : ℂ := ((Real.sin h : ℝ) : ℂ)
  have h4 : (1 + e ^ 2) ^ 2 + I * (1 - e ^ 2) ^ 2 = 4 * e ^ 2 * c ^ 2 * (1 - x * I) := by
    rw [h1, h2]
    linear_combination (4 * I * s ^ 2 * e ^ 2) * I_sq + (4 * e ^ 2 * I) * ht
  have h5 : (1 + e ^ 2) ^ 2 - I * (1 - e ^ 2) ^ 2 = 4 * e ^ 2 * c ^ 2 * (1 + x * I) := by
    rw [h1, h2]
    linear_combination -(4 * I * s ^ 2 * e ^ 2) * I_sq - (4 * e ^ 2 * I) * ht
  have h6 : 1 - x * I ≠ 0 := fun h => by
    have := congrArg re h
    rw [sub_re, one_re, re_ofReal_mul, I_re] at this
    simp at this
  rw [hz, ofHalf, h4, h5, ← h3, div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 he0)) (pow_ne_zero 2 hc')) h6)]
  ring

/-- The map is continuous on the closed disc. -/
theorem continuousOn_toHalf : ContinuousOn toHalf {u | ‖u‖ ≤ 1} := by
  intro u hu
  have h1 := abs_le.1 ((abs_re_le_norm u).trans hu)
  have ha : ContinuousAt (fun u : ℂ => (1 + u).sqrt) u :=
    ContinuousAt.comp (f := fun u : ℂ => 1 + u) (continuousAt_sqrt (.inl (by simp; linarith)))
      (by fun_prop)
  have hb : ContinuousAt (fun u : ℂ => (2 * (1 - u)).sqrt) u :=
    ContinuousAt.comp (f := fun u : ℂ => 2 * (1 - u))
      (continuousAt_sqrt (.inl (by simp; linarith))) (by fun_prop)
  exact (((continuousAt_const.mul ha).sub hb).div ((continuousAt_const.mul ha).add hb)
    (toHalf_spec hu).1).continuousWithinAt

/-- The map is holomorphic in the open disc. -/
theorem differentiableAt_toHalf {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ toHalf u := by
  have h1 := abs_lt.1 ((abs_re_le_norm u).trans_lt hu)
  have ha : DifferentiableAt ℂ (fun u : ℂ => (1 + u).sqrt) u :=
    DifferentiableAt.comp (f := fun u : ℂ => 1 + u) u
      (differentiableAt_sqrt (.inl (by simp; linarith))) (by fun_prop)
  have hb : DifferentiableAt ℂ (fun u : ℂ => (2 * (1 - u)).sqrt) u :=
    DifferentiableAt.comp (f := fun u : ℂ => 2 * (1 - u)) u
      (differentiableAt_sqrt (.inl (by simp; linarith))) (by fun_prop)
  exact ((ha.const_mul _).sub hb).div ((ha.const_mul _).add hb) (toHalf_spec hu.le).1

/-- The conformal map from the disc onto its lower half. -/
def toLower (u : ℂ) : ℂ := conj (toHalf (conj u))

/-- The map onto the upper half is injective. -/
theorem injOn_toHalf : InjOn toHalf {z | ‖z‖ ≤ 1} := fun u hu v hv h => by
  rw [← ofHalf_toHalf hu, h, ofHalf_toHalf hv]

/-- The map onto the lower half is injective. -/
theorem injOn_toLower : InjOn toLower {z | ‖z‖ ≤ 1} := fun u hu v hv h =>
  star_injective (injOn_toHalf (show ‖conj u‖ ≤ 1 by rwa [norm_conj])
    (show ‖conj v‖ ≤ 1 by rwa [norm_conj]) (star_injective h))

/-- The map onto the lower half is continuous on the closed disc. -/
theorem continuousOn_toLower : ContinuousOn toLower {u | ‖u‖ ≤ 1} :=
  continuous_conj.comp_continuousOn (continuousOn_toHalf.comp continuous_conj.continuousOn
    fun u hu => by rwa [mem_ofPred_eq, norm_conj])

/-- The map onto the lower half is holomorphic in the open disc. -/
theorem differentiableAt_toLower {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ toLower u := by
  have h := (differentiableAt_toHalf (u := conj u) (by rwa [norm_conj])).conj_conj
  rwa [conj_conj] at h

/-- The first map is onto the upper half. -/
theorem image_toHalf : toHalf '' {z | ‖z‖ ≤ 1} = {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(toHalf_spec hu).2.1, (toHalf_spec hu).2.2.1⟩
  · rintro ⟨hz, hz'⟩
    exact ⟨ofHalf z, (ofHalf_spec hz hz').2.1, toHalf_ofHalf hz hz'⟩

/-- The second map is onto the lower half. -/
theorem image_toLower : toLower '' {z | ‖z‖ ≤ 1} = {z | ‖z‖ ≤ 1 ∧ z.im ≤ 0} := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h := toHalf_spec (u := conj u) (by rwa [norm_conj])
    exact ⟨by rw [toLower, norm_conj]; exact h.2.1,
      by rw [toLower, conj_im]; linarith [h.2.2.1]⟩
  · rintro ⟨hz, hz'⟩
    obtain ⟨u, hu, h⟩ := image_toHalf.symm.subset (show conj z ∈ _ from
      ⟨by rwa [norm_conj], by rw [conj_im]; linarith⟩)
    exact ⟨conj u, by rwa [mem_ofPred_eq, norm_conj],
      by rw [toLower, conj_conj, h, conj_conj]⟩

/-- The lower half of the unit circle, from `1` to `-1`. -/
theorem exists_exp_neg {u : ℂ} (hu : ‖u‖ = 1) (hu' : u.im ≤ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, (Circle.exp (-(0 + Real.pi * t)) : ℂ) = u := by
  refine ⟨arg (conj u) / Real.pi, ⟨div_nonneg (arg_nonneg_iff.2 ?_) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩, ?_⟩
  · rw [conj_im]
    linarith
  · rw [mul_div_cancel₀ _ Real.pi_pos.ne', zero_add, Circle.exp_neg, Circle.coe_inv_eq_conj,
      Circle.coe_exp]
    have h := norm_mul_exp_arg_mul_I (conj u)
    rw [norm_conj, hu, ofReal_one, one_mul] at h
    rw [h, conj_conj]

end HalfDisc
