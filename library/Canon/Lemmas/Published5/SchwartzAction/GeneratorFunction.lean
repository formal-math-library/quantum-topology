import Canon.Lemmas.Published5.SchwartzAction.BoundedFamily
import Canon.Lemmas.Published5.SchwartzAction.TubeOrbit

/-!
# Unbounded functions of a generator

A continuous function `p` on the line that grows slower than a Gaussian can be applied to the
self-adjoint generator `A` of a unitary group.  The relation `y = p(A) x` is written with the
bounded functions `exp (-A²)` and `exp (-A²) p(A)`.

## Main definitions

* `UnitaryGroup.IsValue hU p x y`: the relation `y = p(A) x`.

## Main results

* `UnitaryGroup.IsValue.unique`, `UnitaryGroup.IsValue.comp`: its first properties.
* `Published5.SchwartzAction.IsTubeOrbit.isValue`: the values of an extended orbit on the line of a
  generator are exponentials of the generator.
-/

open Complex Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

noncomputable section

namespace UnitaryGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- A bounded function without zeros of a generator is injective. -/
theorem eq_zero_of_calculus_eq_zero (hU : UnitaryGroup U) {g : ℝ →ᵇ ℂ} (hg : ∀ y, g y ≠ 0) {x : H}
    (hx : hU.calculus g x = 0) : x = 0 := by
  have h1 : ⟪x, hU.calculus (star g * g) x⟫_ℂ = 0 := by
    rw [_root_.map_mul, mul_apply_eq_comp, hx, _root_.map_zero, inner_zero_right]
  rw [hU.inner_calculus] at h1
  have h2 : ∀ y, (star g * g) y = ((‖g y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply, RCLike.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp only [h2] at h1
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg
    (fun y => by positivity)] at h1
  · have h3 : hU.spectralMeasure x = 0 := by
      rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
      filter_upwards [h1] with y hy
      exact hg y (by simpa using hy)
    have h4 := hU.measureReal_univ x
    rw [h3] at h4
    simpa using h4.symm
  · refine (integrable_const (‖g‖ ^ 2)).mono' (by fun_prop) (.of_forall fun y => ?_)
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm y) 2

/-- The function `exp (-y² + i z y)` of a real variable `y`, for complex `z`. -/
def gaussian (z : ℂ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y : ℝ => cexp (-(y : ℂ) ^ 2 + I * z * y))
    (by fun_prop) (Real.exp (z.im ^ 2 / 4)) fun y => by
      rw [norm_exp, Real.exp_le_exp]
      have h : (-(y : ℂ) ^ 2 + I * z * y).re = -y ^ 2 - z.im * y := by
        have : (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) := by push_cast; ring
        simp only [add_re, neg_re, this, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_im]
        ring
      rw [h]
      nlinarith [sq_nonneg (y + z.im / 2)]

/-- The values of the Gaussian functions. -/
theorem gaussian_apply (z : ℂ) (y : ℝ) : gaussian z y = cexp (-(y : ℂ) ^ 2 + I * z * y) := rfl

/-- The Gaussian functions depend holomorphically on their linear term. -/
theorem differentiable_gaussian : Differentiable ℂ gaussian := by
  rw [← differentiableOn_univ]
  refine BoundedContinuousFunction.differentiableOn_of_apply isOpen_univ (fun y => ?_)
    fun z _ => ⟨Real.exp ((|z.im| + 1) ^ 2 / 4), ?_⟩
  · simp only [gaussian_apply]
    exact Differentiable.differentiableOn (by fun_prop)
  · filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
    refine (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (Real.exp_pos _).le _).trans
      (Real.exp_le_exp.2 ?_)
    have h1 : |w.im| ≤ |z.im| + 1 := by
      have h2 := (abs_im_le_norm (w - z)).trans (mem_ball_iff_norm.1 hw).le
      rw [sub_im] at h2
      linarith [abs_sub_abs_le_abs_sub w.im z.im]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith

/-- The vector `y` is the value at `x` of the function `p` of the generator. -/
def IsValue (hU : UnitaryGroup U) (p : ℝ → ℂ) (x y : H) : Prop :=
  ∃ g : ℝ →ᵇ ℂ, (∀ t, g t = gaussian 0 t * p t) ∧ hU.calculus (gaussian 0) y = hU.calculus g x

namespace IsValue

variable {hU : UnitaryGroup U} {p p' : ℝ → ℂ} {x x' y y' : H}

/-- The value is unique. -/
theorem unique (h : hU.IsValue p x y) (h' : hU.IsValue p x y') : y = y' := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  have : g = g' := BoundedContinuousFunction.ext fun t => by rw [hg, hg']
  rw [← sub_eq_zero]
  refine hU.eq_zero_of_calculus_eq_zero (g := gaussian 0) (fun t => exp_ne_zero _) ?_
  rw [map_sub, h, h', this, sub_self]

/-- The values of a bounded function are those of the functional calculus. -/
theorem of_bounded (f : ℝ →ᵇ ℂ) (x : H) : hU.IsValue f x (hU.calculus f x) :=
  ⟨gaussian 0 * f, fun _ => rfl, by rw [_root_.map_mul]; rfl⟩

/-- The value of a sum of two functions. -/
theorem add (h : hU.IsValue p x y) (h' : hU.IsValue p' x y') :
    hU.IsValue (p + p') x (y + y') := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  exact ⟨g + g', fun t => by simp [hg, hg', mul_add], by simp [h, h']⟩

/-- The value of a multiple of a function. -/
theorem smul (c : ℂ) (h : hU.IsValue p x y) : hU.IsValue (c • p) x (c • y) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨c • g, fun t => by simp [hg]; ring, by simp [h]⟩

/-- The value of a finite sum of functions. -/
theorem sum {κ : Type*} (s : Finset κ) {p : κ → ℝ → ℂ} {y : κ → H}
    (h : ∀ j ∈ s, hU.IsValue (p j) x (y j)) :
    hU.IsValue (∑ j ∈ s, p j) x (∑ j ∈ s, y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun t => by simp, by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Two functions in turn. -/
theorem comp (h : hU.IsValue p x y) (h' : hU.IsValue p' y y') {g : ℝ →ᵇ ℂ}
    (hg : ∀ t, g t = gaussian 0 t * (p' t * p t)) : hU.IsValue (p' * p) x y' := by
  obtain ⟨g₁, hg₁, h⟩ := h
  obtain ⟨g₂, hg₂, h'⟩ := h'
  refine ⟨g, hg, ?_⟩
  rw [← sub_eq_zero]
  refine hU.eq_zero_of_calculus_eq_zero (g := gaussian 0) (fun t => exp_ne_zero _) ?_
  rw [map_sub, h', sub_eq_zero]
  have h1 : hU.calculus (gaussian 0) (hU.calculus g₂ y) =
      hU.calculus g₂ (hU.calculus (gaussian 0) y) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← _root_.map_mul, ← _root_.map_mul, mul_comm]
  have h2 : g₂ * g₁ = gaussian 0 * g := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.mul_apply, hg₁, hg₂, hg]
    ring
  rw [h1, h, ← mul_apply_eq_comp, ← _root_.map_mul, h2, _root_.map_mul, mul_apply_eq_comp]

/-- A bounded function after an unbounded one. -/
theorem bounded_comp (h : hU.IsValue p x y) (f : ℝ →ᵇ ℂ) :
    hU.IsValue (f * p) x (hU.calculus f y) := by
  obtain ⟨g, hg, -⟩ := id h
  refine h.comp (of_bounded f y) (g := f * g) fun t => ?_
  rw [BoundedContinuousFunction.mul_apply, hg]
  ring

end IsValue

end UnitaryGroup

namespace Published5.SchwartzAction.IsTubeOrbit

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : (ι → ℝ) → H →L[ℂ] H} {k : ι → ℝ} {r : ℝ} {x : H} {F : (ι → ℂ) → H}

/-- The values of the extended orbit on the line of a generator are its exponentials. -/
theorem isValue (hr : 0 < r) (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hF : IsTubeOrbit W r x F)
    {z : ℂ} (hz : (fun i => z * k i) ∈ tube ι r) :
    hU.IsValue (fun y => cexp (I * z * y)) x (F fun i => z * k i) := by
  refine ⟨UnitaryGroup.gaussian z, fun t => ?_, ?_⟩
  · rw [UnitaryGroup.gaussian_apply, UnitaryGroup.gaussian_apply, ← exp_add]
    congr 1
    ring
  · refine eqOn_tubeLine hr 0 k
      (f := fun z => hU.calculus (UnitaryGroup.gaussian 0) (F fun i => z * k i))
      (g := fun z => hU.calculus (UnitaryGroup.gaussian z) x) ?_ ?_ (fun t => ?_) (x := z) ?_
    · refine (hU.calculus (UnitaryGroup.gaussian 0)).differentiable.comp_differentiableOn
        (hF.1.comp (by fun_prop) fun z hz => ?_)
      simpa [tubeLine] using hz
    · exact Differentiable.differentiableOn (((calculusCLM hU).differentiable.comp
        UnitaryGroup.differentiable_gaussian).clm_apply (differentiable_const x))
    · have h1 := hF.2 (t • k)
      simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul] at h1
      rw [h1, ← hU.calculus_char, ← mul_apply_eq_comp, ← _root_.map_mul]
      congr 2
      ext y
      rw [BoundedContinuousFunction.mul_apply, UnitaryGroup.gaussian_apply,
        UnitaryGroup.gaussian_apply, TrigPoly.char_apply, ← exp_add]
      congr 1
      push_cast
      ring
    · simpa [tubeLine] using hz

end Published5.SchwartzAction.IsTubeOrbit
