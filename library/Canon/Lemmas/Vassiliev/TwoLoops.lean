import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A singular knot with two crossed chords

The smooth immersion of the circle in three-space `a + bi ↦ (a² - b², 2ab + ab², a²b + ab²)`
identifies exactly `1` with `-1` and `i` with `-i`, and transversally: going round the circle the
two pairs alternate.

## Main results

* `VassilievWitness.twoLoops_eq_iff`, `VassilievWitness.linearIndependent_deriv_twoLoops`.
-/

noncomputable section

open scoped ContDiff

namespace VassilievWitness

/-- The singular knot `a + bi ↦ (a² - b², 2ab + ab², a²b + ab²)`, whose double points are the
images of `±1` and of `±i`. -/
def twoLoops (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re ^ 2 - (z : ℂ).im ^ 2, 2 * (z : ℂ).re * (z : ℂ).im + (z : ℂ).re * (z : ℂ).im ^ 2,
    (z : ℂ).re ^ 2 * (z : ℂ).im + (z : ℂ).re * (z : ℂ).im ^ 2]

/-- The four marked parameters `0, π/2, π, 3π/2` of `twoLoops`. -/
def quarter (i : ℕ) : ℝ := i * (Real.pi / 2)

/-- The four quarter parameters have cosines `1, 0, -1, 0` and sines `0, 1, 0, -1`. -/
theorem cos_sin_quarter :
    (Real.cos (quarter 0) = 1 ∧ Real.sin (quarter 0) = 0) ∧
    (Real.cos (quarter 1) = 0 ∧ Real.sin (quarter 1) = 1) ∧
    (Real.cos (quarter 2) = -1 ∧ Real.sin (quarter 2) = 0) ∧
    (Real.cos (quarter 3) = 0 ∧ Real.sin (quarter 3) = -1) := by
  have h3 : (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 := by ring
  have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  simp [quarter, h2, h3, Real.cos_add, Real.sin_add]

/-- At the angle `t` the two loops are given by polynomials in `cos t` and `sin t`. -/
theorem twoLoops_exp (t : ℝ) : twoLoops (Circle.exp t) = !₂[Real.cos t ^ 2 - Real.sin t ^ 2,
    2 * Real.cos t * Real.sin t + Real.cos t * Real.sin t ^ 2,
    Real.cos t ^ 2 * Real.sin t + Real.cos t * Real.sin t ^ 2] := by
  simp [twoLoops, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

/-- The velocity of the two loops is given by polynomials in `cos t` and `sin t`. -/
theorem deriv_twoLoops (t : ℝ) : deriv (fun t => twoLoops (Circle.exp t)) t =
    !₂[-4 * Real.cos t * Real.sin t,
      2 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2 - Real.sin t ^ 3 +
        2 * Real.cos t ^ 2 * Real.sin t,
      Real.cos t ^ 3 - 2 * Real.cos t * Real.sin t ^ 2 - Real.sin t ^ 3 +
        2 * Real.cos t ^ 2 * Real.sin t] := by
  simp only [twoLoops_exp]
  have hs := Real.hasDerivAt_sin t
  have hc := Real.hasDerivAt_cos t
  have hd : HasDerivAt (fun t : ℝ => ![Real.cos t ^ 2 - Real.sin t ^ 2,
      2 * Real.cos t * Real.sin t + Real.cos t * Real.sin t ^ 2,
      Real.cos t ^ 2 * Real.sin t + Real.cos t * Real.sin t ^ 2])
      ![-4 * Real.cos t * Real.sin t,
      2 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2 - Real.sin t ^ 3 +
        2 * Real.cos t ^ 2 * Real.sin t,
      Real.cos t ^ 3 - 2 * Real.cos t * Real.sin t ^ 2 - Real.sin t ^ 3 +
        2 * Real.cos t ^ 2 * Real.sin t] t := hasDerivAt_pi.2 fun i => by
    fin_cases i

    · exact ((hc.pow 2).sub (hs.pow 2)).congr_deriv (by simp; ring)
    · exact (((hc.const_mul 2).mul hs).add (hc.mul (hs.pow 2))).congr_deriv (by simp; ring)
    · exact (((hc.pow 2).mul hs).add (hc.mul (hs.pow 2))).congr_deriv (by simp; ring)
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t hd).deriv

/-- Two points of the unit circle with the same image are equal, or opposite with `a b = 0`. -/
theorem eq_or_neg_of_coords {a b c d : ℝ} (hz : a * a + b * b = 1) (hw : c * c + d * d = 1)
    (h0 : a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2)
    (h1 : 2 * a * b + a * b ^ 2 = 2 * c * d + c * d ^ 2)
    (h2 : a ^ 2 * b + a * b ^ 2 = c ^ 2 * d + c * d ^ 2) :
    (c = a ∧ d = b) ∨ (a * b = 0 ∧ c = -a ∧ d = -b) := by
  have e1 : (c - a) * (c + a) = 0 := by linear_combination -h0 / 2 - hz / 2 + hw / 2
  have e2 : (d - b) * (d + b) = 0 := by linear_combination h0 / 2 - hz / 2 + hw / 2
  rcases mul_eq_zero.1 e1 with he | he <;> rcases mul_eq_zero.1 e2 with hf | hf
  · exact .inl ⟨by linarith, by linarith⟩
  · obtain rfl : c = a := by linarith
    obtain rfl : d = -b := by linarith
    rcases mul_eq_zero.1 (show c ^ 2 * b = 0 by linear_combination h2 / 2) with h | h
    · exact .inr ⟨by simp [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h],
        by simp [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h], rfl⟩
    · exact .inl ⟨rfl, by simp [h]⟩
  · obtain rfl : c = -a := by linarith
    obtain rfl : d = b := by linarith
    rcases mul_eq_zero.1 (show a * d ^ 2 = 0 by linear_combination h2 / 2) with h | h
    · exact .inl ⟨by simp [h], rfl⟩
    · have h' : d = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      exact .inr ⟨by simp [h'], rfl, by simp [h']⟩
  · obtain rfl : c = -a := by linarith
    obtain rfl : d = -b := by linarith
    refine .inr ⟨?_, rfl, rfl⟩
    exact (mul_eq_zero.1 (show (a * b) * b = 0 by linear_combination h1 / 2)).elim id
      fun h => by simp [h]

/-- The two loops identify exactly opposite quarter points. -/
theorem twoLoops_eq_iff (z w : Circle) : twoLoops z = twoLoops w ↔ z = w ∨
    ∃ i < 4, z = Circle.exp (quarter i) ∧ w = Circle.exp (quarter ((i + 2) % 4)) := by
  obtain ⟨⟨r0, m0⟩, ⟨r1, m1⟩, ⟨r2, m2⟩, ⟨r3, m3⟩⟩ := cos_sin_quarter
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [twoLoops_exp, twoLoops_exp] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp at h0 h1 h2
    have hs := Real.sin_sq_add_cos_sq s
    have ht := Real.sin_sq_add_cos_sq t
    have hext : ∀ u v : ℝ, Real.cos u = Real.cos v → Real.sin u = Real.sin v →
        Circle.exp u = Circle.exp v := fun u v a b => Circle.ext (Complex.ext
      (by simpa [Circle.coe_exp, Complex.exp_re] using a)
      (by simpa [Circle.coe_exp, Complex.exp_im] using b))
    rcases eq_or_neg_of_coords (by linear_combination hs) (by linear_combination ht) h0 h1 h2
      with ⟨hc, hd⟩ | ⟨hab, hc, hd⟩
    · exact .inl (hext _ _ hc.symm hd.symm)
    refine .inr ?_
    rcases mul_eq_zero.1 hab with h' | h'
    · rcases mul_self_eq_one_iff.1 (show Real.sin s * Real.sin s = 1 by
        rw [h'] at hs; linarith) with hb | hb
      · exact ⟨1, by omega, hext _ _ (by rw [h', r1]) (by rw [hb, m1]),
          hext _ _ (by simp [hc, h', r3]) (by simp [hd, hb, m3])⟩
      · exact ⟨3, by omega, hext _ _ (by rw [h', r3]) (by rw [hb, m3]),
          hext _ _ (by simp [hc, h', r1]) (by simp [hd, hb, m1])⟩
    · rcases mul_self_eq_one_iff.1 (show Real.cos s * Real.cos s = 1 by
        rw [h'] at hs; linarith) with hb | hb
      · exact ⟨0, by omega, hext _ _ (by rw [hb, r0]) (by rw [h', m0]),
          hext _ _ (by simp [hc, hb, r2]) (by simp [hd, h', m2])⟩
      · exact ⟨2, by omega, hext _ _ (by rw [hb, r2]) (by rw [h', m2]),
          hext _ _ (by simp [hc, hb, r0]) (by simp [hd, h', m0])⟩
  · rintro (rfl | ⟨i, hi, rfl, rfl⟩)
    · rfl
    · rw [twoLoops_exp, twoLoops_exp]
      interval_cases i <;> simp [r0, r1, r2, r3, m0, m1, m2, m3]

/-- The curve is smooth. -/
theorem contDiff_twoLoops : ContDiff ℝ ∞ fun t => twoLoops (Circle.exp t) := by
  simp only [twoLoops_exp]
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The curve is an immersion. -/
theorem deriv_twoLoops_ne_zero (t : ℝ) : deriv (fun t => twoLoops (Circle.exp t)) t ≠ 0 := by
  intro h
  rw [deriv_twoLoops] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp at h0 h1
  have := Real.sin_sq_add_cos_sq t
  rcases h0 with hc | hs
  · rw [hc] at h1 this
    rcases mul_self_eq_one_iff.1 (show Real.sin t * Real.sin t = 1 by linarith) with hs | hs <;>
      rw [hs] at h1 <;> norm_num at h1
  · rw [hs] at h1 this
    nlinarith

/-- The parameters increase. -/
theorem strictMono_quarter : StrictMono quarter := by
  intro i j hij
  have : (i : ℝ) < j := Nat.cast_lt.2 hij
  unfold quarter
  nlinarith [Real.pi_pos]

/-- The four parameters lie within one turn. -/
theorem quarter_lt : ∀ i < 4, quarter i < quarter 0 + 2 * Real.pi := by
  intro i (hi : i < 4)
  have : (i : ℝ) < 4 := by exact_mod_cast hi
  unfold quarter
  nlinarith [Real.pi_pos]

/-- The branches cross transversally. -/
theorem linearIndependent_deriv_twoLoops {i : ℕ} (hi : i < 4) :
    LinearIndependent ℝ ![deriv (fun t => twoLoops (Circle.exp t)) (quarter i),
      deriv (fun t => twoLoops (Circle.exp t)) (quarter ((i + 2) % 4))] := by
  obtain ⟨⟨r0, m0⟩, ⟨r1, m1⟩, ⟨r2, m2⟩, ⟨r3, m3⟩⟩ := cos_sin_quarter
  rw [LinearIndependent.pair_iff]
  intro p q h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [deriv_twoLoops] at e1 e2
  interval_cases i <;> simp [r0, r1, r2, r3, m0, m1, m2, m3] at e1 e2 <;>
    constructor <;> linarith

end VassilievWitness

end
