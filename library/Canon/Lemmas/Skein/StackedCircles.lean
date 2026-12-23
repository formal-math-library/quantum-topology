/-
Round circles stacked at different heights: a family of bands in `ℂ × ℝ`.
-/
import Canon.Skein.FramedLink
import Canon.Skein.VerticalBand
import Canon.Lemmas.Skein.VerticalBand
import Canon.Lemmas.Skein.VerticalBandFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Stacked circles

An explicit framed link in the 3-manifold `ℂ × ℝ`: the vertical bands of half-height `1` over the
unit circle of `ℂ`, at the heights `0, 3, 6, …`.  Each band is a round cylinder
`{|z| = 1} × [3 i - 1, 3 i + 1]`, and the link is a union of `n` parallel unknots.  Each circle
may be run counterclockwise or clockwise, which gives several band families sweeping out the
same set.

## Main definitions and results

* `Skein.StackedCircles.curve e`: the unit circle `t ↦ exp (2πi e t)`, of period `1` for `e = ±1`.
* `Skein.StackedCircles.bands e m`: the vertical bands, the `i`-th one at height `m i` and run in
  the direction `e i`.
* `Skein.StackedCircles.isBandFamily_bands`: they form a family of bands.
* `Skein.StackedCircles.bandSet_bands`: the set swept out.
* `Skein.StackedCircles.link n`: the framed link of `n` stacked circles.
* `Skein.StackedCircles.core h`: the circle `z ↦ (z, h)` at height `h`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.StackedCircles

/-- The unit circle of the complex plane as a curve: `t ↦ exp (2πi e t)`.  For `e = 1` it runs
once counterclockwise as `t` goes from `0` to `1`, for `e = -1` once clockwise. -/
def curve (e : ℝ) (t : ℝ) : ℂ := Circle.exp (2 * Real.pi * (e * t))

theorem curve_eq (e t : ℝ) :
    curve e t = Complex.exp ((2 * Real.pi * (e * t) : ℝ) * Complex.I) := by
  simp [curve, Circle.coe_exp]

/-- The curve is smooth. -/
theorem contDiff_curve (e : ℝ) : ContDiff ℝ ∞ (curve e) := by
  have h : curve e = fun t : ℝ => Complex.exp ((2 * Real.pi * (e * t) : ℝ) * Complex.I) :=
    funext (curve_eq e)
  rw [h]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.mul contDiff_id))).mul contDiff_const)

/-- For `e = ±1` the curve has period `1`. -/
theorem curve_periodic {e : ℝ} (he : e = 1 ∨ e = -1) : Function.Periodic (curve e) 1 := by
  intro t
  rcases he with rfl | rfl
  · simp [curve, mul_add, Circle.exp_add]
  · have : 2 * Real.pi * (-1 * (t + 1)) = 2 * Real.pi * (-1 * t) - 2 * Real.pi := by ring
    simp only [curve]
    rw [this, Circle.exp_sub, Circle.exp_two_pi, div_one]

/-- For `e = ±1`, two parameters with the same point on the curve differ by an integer. -/
theorem curve_eq_imp {e : ℝ} (he : e = 1 ∨ e = -1) {t t' : ℝ} (h : curve e t = curve e t') :
    ∃ k : ℤ, t' = t + k := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h' : Circle.exp (2 * Real.pi * (e * t)) = Circle.exp (2 * Real.pi * (e * t')) :=
    Circle.ext h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
  have h2 : e * t = e * t' + m := by
    have : 2 * Real.pi * (e * t) = 2 * Real.pi * (e * t' + m) := by linarith
    exact mul_left_cancel₀ hpi this
  rcases he with rfl | rfl
  · exact ⟨-m, by push_cast; linarith⟩
  · exact ⟨m, by linarith⟩

/-- The velocity of the curve. -/
theorem hasDerivAt_curve (e t : ℝ) :
    HasDerivAt (curve e) (curve e t * ((2 * Real.pi * e : ℝ) * Complex.I)) t := by
  have h : curve e = fun t : ℝ => Complex.exp ((2 * Real.pi * (e * t) : ℝ) * Complex.I) :=
    funext (curve_eq e)
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (e * t)) (2 * Real.pi * e) t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * (e * t) : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * e : ℝ) : ℂ) * Complex.I) t :=
    h1.ofReal_comp.mul_const Complex.I
  have h3 := h2.cexp
  rw [curve_eq, h]
  exact h3

/-- For `e ≠ 0` the velocity of the curve vanishes nowhere. -/
theorem mfderiv_curve_ne_zero {e : ℝ} (he : e ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (curve e) t ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h0
  have h2 : deriv (curve e) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  rw [(hasDerivAt_curve e t).deriv, curve_eq] at h2
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h3 : ((2 * Real.pi * e : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero hpi he)) Complex.I_ne_zero
  exact (mul_ne_zero (Complex.exp_ne_zero _) h3) h2

/-- For `e = ±1` the curve runs over the whole unit circle. -/
theorem range_curve {e : ℝ} (he : e = 1 ∨ e = -1) : range (curve e) = Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_range, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨t, rfl⟩
    exact Circle.norm_coe _
  · intro hz
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle)
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    refine ⟨θ / (2 * Real.pi) / e, ?_⟩
    simp only [curve]
    rw [mul_div_cancel₀ _ he0, mul_div_cancel₀ _ hpi, hθ]

/-- The vertical bands of half-height `1` over the unit circle of `ℂ`, the `i`-th one at the
height `m i` and run in the direction `e i`. -/
def bands {n : ℕ} (e m : Fin n → ℝ) : Fin n → ℝ × ℝ → ℂ × ℝ :=
  fun i => verticalBand (curve (e i)) (fun _ => m i) 1

@[simp]
theorem bands_apply {n : ℕ} (e m : Fin n → ℝ) (i : Fin n) (s t : ℝ) :
    bands e m i (s, t) = (curve (e i) s, m i + t) := by
  simp [bands]

/-- The stacked bands form a family of bands in `ℂ × ℝ`, whatever the directions, as soon as
different heights are more than `2` apart. -/
theorem isBandFamily_bands {n : ℕ} {e m : Fin n → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1)
    (hm : ∀ i j, i ≠ j → 2 < |m i - m j|) :
    IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (bands e m) := by
  have he0 : ∀ i, e i ≠ 0 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  refine isBandFamily_verticalBand_const (m := m) (r := fun _ => 1)
    (fun _ => one_pos) (fun i => contMDiff_iff_contDiff.2 (contDiff_curve (e i)))
    (fun i => curve_periodic (he i)) (fun i t => mfderiv_curve_ne_zero (he0 i) t)
    (fun i t t' h => curve_eq_imp (he i) h) (fun i j hij _ => ?_) (fun i t => ?_)
  · have := hm i j hij
    linarith
  · exact BoundarylessManifold.isInteriorPoint

/-- The set swept out by the stacked bands: the union of the round cylinders
`{|z| = 1} × [m i - 1, m i + 1]`.  It does not depend on the directions. -/
theorem bandSet_bands {n : ℕ} {e : Fin n → ℝ} (m : Fin n → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    bandSet (bands e m) =
      ⋃ i : Fin n, Metric.sphere (0 : ℂ) 1 ×ˢ Icc (m i - 1) (m i + 1) := by
  have h := bandSet_verticalBand_const (fun i => curve (e i)) m (r := fun _ => 1)
    (fun _ => one_pos)
  rw [show bandSet (bands e m) = bandSet (fun i => verticalBand (curve (e i))
    (fun _ => m i) 1) from rfl, h]
  exact iUnion_congr fun i => by rw [range_curve (he i)]

/-- The heights `0, 3, 6, …`. -/
def heights (n : ℕ) : Fin n → ℝ := fun i => 3 * (i : ℝ)

/-- Different heights among `0, 3, 6, …` are more than `2` apart. -/
theorem two_lt_abs_heights_sub (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    2 < |heights n i - heights n j| := by
  have h1 : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have h2 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne h1 with h | h
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have h3 : |heights n i - heights n j| = 3 * |(i : ℝ) - (j : ℝ)| := by
    simp only [heights]
    rw [← mul_sub, abs_mul]
    norm_num
  rw [h3]
  linarith

/-- The framed link of `n` stacked circles in `ℂ × ℝ`: the union of the round cylinders
`{|z| = 1} × [3 i - 1, 3 i + 1]`, `i < n`.  It is a trivial link of `n` components. -/
def link (n : ℕ) : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ) :=
  ⟨bandSet (bands (fun _ => 1) (heights n)), n, bands (fun _ => 1) (heights n),
    isBandFamily_bands (fun _ => Or.inl rfl) (two_lt_abs_heights_sub n), rfl⟩

/-- The link of stacked circles is swept out by the stacked bands with any directions. -/
theorem coe_link_eq_bandSet {n : ℕ} {e : Fin n → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) :
    (link n : Set (ℂ × ℝ)) = bandSet (bands e (heights n)) := by
  rw [bandSet_bands _ he]
  exact bandSet_bands _ fun _ => Or.inl rfl

/-- The underlying set of the link of stacked circles. -/
theorem coe_link (n : ℕ) : (link n : Set (ℂ × ℝ)) =
    ⋃ i : Fin n, Metric.sphere (0 : ℂ) 1 ×ˢ Icc (3 * (i : ℝ) - 1) (3 * (i : ℝ) + 1) :=
  bandSet_bands _ fun _ => Or.inl rfl

/-- The round circle at height `h` in `ℂ × ℝ`, as a map of the circle: `z ↦ (z, h)`. -/
def core (h : ℝ) : C(Circle, ℂ × ℝ) := ⟨fun z => ((z : ℂ), h), by fun_prop⟩

@[simp]
theorem core_apply (h : ℝ) (z : Circle) : core h z = ((z : ℂ), h) := rfl

/-- The round circle at height `m i` is the centre line of the `i`-th band run
counterclockwise. -/
theorem core_exp {n : ℕ} (e m : Fin n → ℝ) (i : Fin n) (hi : e i = 1) (s : ℝ) :
    core (m i) (Circle.exp (2 * Real.pi * s)) = bands e m i (s, 0) := by
  simp [curve, hi]

/-- The round circle at height `m i` run backwards is the centre line of the `i`-th band run
clockwise. -/
theorem core_inv_exp {n : ℕ} (e m : Fin n → ℝ) (i : Fin n) (hi : e i = -1) (s : ℝ) :
    core (m i) (Circle.exp (2 * Real.pi * s))⁻¹ = bands e m i (s, 0) := by
  simp [curve, hi, ← Circle.exp_neg]

end Skein.StackedCircles
