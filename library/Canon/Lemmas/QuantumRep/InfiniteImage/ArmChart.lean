/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straightening an arm of a surface `z² = F (u, v)` to a surface of revolution

Let `F` be a function of two variables which, for `u` in an interval `(lo, hi)` and `|v| < vmax`,
factors as `F (u, v) = (h u ^ 2 - v ^ 2) * P (u, v)` with `P > 0`: over this strip the surface
`z² = F (u, v)` of `ℝ³` is an arm joining the two curves `v = ± h u`.  Given a function `c ≥ 0`
and a monotone odd step `σ` (equal to `±1` beyond `±v₂`, where `v₂ < h u`), the chart

`(u, v, z) ↦ (u, v + c u * σ v, z / √(W (u, v)))`

with a suitable positive smooth weight `W` turns the function `z² - F (u, v)` into
`W (u, v) * (V² + w² - (h u + c u)²)`: in the new coordinates `(u, V, w)` the arm is the surface
of revolution of radius `h u + c u` about the `u`-axis, and the level sets of `(z² - F) / W` are
the coaxial surfaces of revolution.  Rotations about the axis then give diffeomorphisms of a
neighbourhood of the arm which preserve `(z² - F) / W` exactly.

## Main definitions and statements

* `QuantumRep.InfiniteImage.isOpen_image_and_contDiffOn_invFunOn`: the inverse function theorem
  on an open set, for an injective smooth map with invertible derivative.
* `QuantumRep.InfiniteImage.Arm`: the data `lo, hi, vmax, v₂, h, c, σ, P, F` and their properties.
* `Arm.weight`, `Arm.weight_pos`, `Arm.weight_mul`: the weight `W`, which is positive and
  satisfies `W * ((h + c)² - (v + c σ v)²) = F`.
* `Arm.chart`, `Arm.dom`, `Arm.img`: the chart, its domain `lo < u < hi`, `|v| < vmax` and its
  image `lo < u < hi`, `|V| < vmax + c u`.
* `Arm.sq_sub_fn_eq`: `z² - F (u, v) = W (u, v) * (V² + w² - (h u + c u)²)`.
* `Arm.injOn_chart`, `Arm.contDiffAt_chart`, `Arm.exists_hasFDerivAt_chart`, `Arm.image_chart`:
  the chart is injective and smooth on its domain, with invertible derivative, and maps the
  domain onto its image; so it is a diffeomorphism from its domain onto its image.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace QuantumRep.InfiniteImage

/-- **The inverse function theorem on an open set.**  A smooth map which is injective on an open
set and has an invertible derivative at each of its points maps the set onto an open set, and
its inverse is smooth there. -/
theorem isOpen_image_and_contDiffOn_invFunOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hinj : InjOn f Ω)
    (hderiv : ∀ x ∈ Ω, ∃ f' : E ≃L[ℝ] E, HasFDerivAt f (f' : E →L[ℝ] E) x) :
    IsOpen (f '' Ω) ∧ ContDiffOn ℝ ∞ (Function.invFunOn f Ω) (f '' Ω) := by
  have key : ∀ x ∈ Ω, f '' Ω ∈ 𝓝 (f x) ∧ ContDiffAt ℝ ∞ (Function.invFunOn f Ω) (f x) := by
    intro x hx
    obtain ⟨f', hf'⟩ := hderiv x hx
    have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hΩ.mem_nhds hx)
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    set e := hfx.toOpenPartialHomeomorph f hf' hn with he
    have hcoe : (e : E → E) = f := hfx.toOpenPartialHomeomorph_coe hf' hn
    have hxe : x ∈ e.source := hfx.mem_toOpenPartialHomeomorph_source hf' hn
    set e' := e.restrOpen Ω hΩ with he'
    have hxe' : x ∈ e'.source := ⟨hxe, hx⟩
    have hcoe' : ∀ y, e' y = f y := fun y => congrFun hcoe y
    have hfxt : f x ∈ e'.target := by
      have h := e'.map_source hxe'
      rwa [hcoe'] at h
    have hmem : ∀ z ∈ e'.target, e'.symm z ∈ Ω ∧ f (e'.symm z) = z := by
      intro z hz
      refine ⟨(e'.map_target hz).2, ?_⟩
      have h := e'.right_inv hz
      rwa [hcoe'] at h
    have hsub : e'.target ⊆ f '' Ω := fun z hz => ⟨e'.symm z, (hmem z hz).1, (hmem z hz).2⟩
    refine ⟨Filter.mem_of_superset (e'.open_target.mem_nhds hfxt) hsub, ?_⟩
    have hsx : e'.symm (f x) = x := by
      have h := e'.left_inv hxe'
      rwa [hcoe'] at h
    have hsymm : ContDiffAt ℝ ∞ e'.symm (f x) := by
      refine e'.contDiffAt_symm (f₀' := f') hfxt ?_ ?_
      · rw [hsx]
        exact hf'.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoe')
      · rw [hsx]
        exact hfx.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoe')
    refine hsymm.congr_of_eventuallyEq ?_
    filter_upwards [e'.open_target.mem_nhds hfxt] with z hz
    have h3 : z ∈ f '' Ω := hsub hz
    exact hinj (Function.invFunOn_mem h3) (hmem z hz).1
      ((Function.invFunOn_eq h3).trans (hmem z hz).2.symm)
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).2.contDiffWithinAt

/-- The odd smooth monotone step which vanishes on `[-v₁, v₁]`, equals `1` from `v₂` on and `-1`
up to `-v₂`. -/
def armStep (v₁ v₂ v : ℝ) : ℝ :=
  MonotoneInterpolation.switch v₁ v₂ v - MonotoneInterpolation.switch v₁ v₂ (-v)

/-- The step is smooth. -/
theorem contDiff_armStep (v₁ v₂ : ℝ) : ContDiff ℝ ∞ (armStep v₁ v₂) :=
  (MonotoneInterpolation.contDiff_switch v₁ v₂).sub
    ((MonotoneInterpolation.contDiff_switch v₁ v₂).comp contDiff_neg)

/-- The step is monotone. -/
theorem monotone_armStep {v₁ v₂ : ℝ} (h : v₁ < v₂) : Monotone (armStep v₁ v₂) := by
  intro v v' hv
  have h1 := MonotoneInterpolation.monotone_switch h hv
  have h2 := MonotoneInterpolation.monotone_switch h (neg_le_neg hv)
  rw [armStep, armStep]
  linarith

/-- The step equals `1` from `v₂` on. -/
theorem armStep_of_ge {v₁ v₂ : ℝ} (h0 : 0 ≤ v₁) (h : v₁ < v₂) {v : ℝ} (hv : v₂ ≤ v) :
    armStep v₁ v₂ v = 1 := by
  rw [armStep, MonotoneInterpolation.switch_of_ge h hv,
    MonotoneInterpolation.switch_of_le h (by linarith), sub_zero]

/-- The step equals `-1` up to `-v₂`. -/
theorem armStep_of_le {v₁ v₂ : ℝ} (h0 : 0 ≤ v₁) (h : v₁ < v₂) {v : ℝ} (hv : v ≤ -v₂) :
    armStep v₁ v₂ v = -1 := by
  rw [armStep, MonotoneInterpolation.switch_of_le h (by linarith),
    MonotoneInterpolation.switch_of_ge h (by linarith), zero_sub]

/-- The step vanishes on `[-v₁, v₁]`. -/
theorem armStep_of_abs_le {v₁ v₂ : ℝ} (h : v₁ < v₂) {v : ℝ} (hv : |v| ≤ v₁) :
    armStep v₁ v₂ v = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rw [armStep, MonotoneInterpolation.switch_of_le h h2,
    MonotoneInterpolation.switch_of_le h (by linarith), sub_zero]

/-- The data of an arm of a surface `z² = F (u, v)`: for `lo < u < hi` and `|v| < vmax` the
function `F` factors as `(half u ^ 2 - v ^ 2) * factor u v` with a positive smooth `factor`, so
that the arm lies over the strip `|v| ≤ half u`; together with a non-negative smooth function
`gap` and a smooth monotone function `step` equal to `1` from `v₂` on and to `-1` up to `-v₂`,
where `v₂ < half u < vmax`.  The chart `Arm.chart` turns the arm into the surface of revolution
of radius `half u + gap u` about the `u`-axis. -/
structure Arm where
  /-- The left end of the interval of the axis coordinate `u`. -/
  lo : ℝ
  /-- The right end of the interval of the axis coordinate `u`. -/
  hi : ℝ
  /-- The bound of the fibre coordinate `v`. -/
  vmax : ℝ
  /-- The step function is `±1` beyond `±v₂`. -/
  v₂ : ℝ
  /-- The half-width of the arm: the surface meets the plane `z = 0` at `v = ± half u`. -/
  half : ℝ → ℝ
  /-- The amount by which the half-width is increased in the chart. -/
  gap : ℝ → ℝ
  /-- The step function. -/
  step : ℝ → ℝ
  /-- The positive cofactor of `half u ^ 2 - v ^ 2` in `fn u v`. -/
  factor : ℝ → ℝ → ℝ
  /-- The function `F` of the surface `z² = F (u, v)`. -/
  fn : ℝ → ℝ → ℝ
  v₂_lt_half : ∀ u ∈ Ioo lo hi, v₂ < half u
  half_lt_vmax : ∀ u ∈ Ioo lo hi, half u < vmax
  gap_nonneg : ∀ u ∈ Ioo lo hi, 0 ≤ gap u
  contDiffOn_half : ContDiffOn ℝ ∞ half (Ioo lo hi)
  contDiffOn_gap : ContDiffOn ℝ ∞ gap (Ioo lo hi)
  contDiff_step : ContDiff ℝ ∞ step
  monotone_step : Monotone step
  step_of_ge : ∀ v, v₂ ≤ v → step v = 1
  step_of_le : ∀ v, v ≤ -v₂ → step v = -1
  contDiffOn_factor :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => factor p.1 p.2) (Ioo lo hi ×ˢ Ioo (-vmax) vmax)
  factor_pos : ∀ u ∈ Ioo lo hi, ∀ v ∈ Ioo (-vmax) vmax, 0 < factor u v
  fn_eq : ∀ u ∈ Ioo lo hi, ∀ v ∈ Ioo (-vmax) vmax,
    fn u v = (half u ^ 2 - v ^ 2) * factor u v

namespace Arm

variable (a : Arm)

/-- The step function takes values at most `1`. -/
theorem step_le_one (v : ℝ) : a.step v ≤ 1 := by
  rw [← a.step_of_ge (max v a.v₂) (le_max_right _ _)]
  exact a.monotone_step (le_max_left _ _)

/-- The step function takes values at least `-1`. -/
theorem neg_one_le_step (v : ℝ) : -1 ≤ a.step v := by
  rw [← a.step_of_le (min v (-a.v₂)) (min_le_right _ _)]
  exact a.monotone_step (min_le_left _ _)

/-- The new fibre coordinate `V = v + gap u * step v`. -/
def fibre (u v : ℝ) : ℝ := v + a.gap u * a.step v

/-- The radius `half u + gap u` of the surface of revolution. -/
def radius (u : ℝ) : ℝ := a.half u + a.gap u

/-- The correction factor of the edge `v = half u`: it equals
`(half u - v) / (half u - v + gap u * (1 - step v))` where the denominator does not vanish, and
`1` where `step v = 1`. -/
def corrLeft (u v : ℝ) : ℝ :=
  1 - a.gap u * (1 - a.step v) / (a.half u - v + a.gap u * (1 - a.step v))

/-- The correction factor of the edge `v = -half u`. -/
def corrRight (u v : ℝ) : ℝ :=
  1 - a.gap u * (1 + a.step v) / (a.half u + v + a.gap u * (1 + a.step v))

/-- The weight `W`: the function `z² - fn u v` is `W` times the function
`V² + w² - (half u + gap u)²` of the chart coordinates. -/
def weight (u v : ℝ) : ℝ := a.factor u v * a.corrLeft u v * a.corrRight u v

variable {a}

/-- The correction factor of the edge `v = half u` times its denominator is `half u - v`. -/
theorem corrLeft_mul {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) (v : ℝ) :
    a.corrLeft u v * (a.half u - v + a.gap u * (1 - a.step v)) = a.half u - v := by
  by_cases hD : a.half u - v + a.gap u * (1 - a.step v) = 0
  · have h1 : 0 ≤ a.gap u * (1 - a.step v) :=
      mul_nonneg (a.gap_nonneg u hu) (by linarith [a.step_le_one v])
    have hv : a.v₂ ≤ v := by linarith [a.v₂_lt_half u hu]
    rw [hD, mul_zero]
    rw [a.step_of_ge v hv] at hD
    linarith
  · rw [corrLeft, sub_mul, one_mul, div_mul_cancel₀ _ hD]
    ring

/-- The correction factor of the edge `v = half u` is positive. -/
theorem corrLeft_pos {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) (v : ℝ) : 0 < a.corrLeft u v := by
  rcases lt_or_ge v (a.half u) with hv | hv
  · have h1 : 0 ≤ a.gap u * (1 - a.step v) :=
      mul_nonneg (a.gap_nonneg u hu) (by linarith [a.step_le_one v])
    have hD : 0 < a.half u - v + a.gap u * (1 - a.step v) := by linarith
    have h := corrLeft_mul hu v
    have h2 : 0 < a.corrLeft u v * (a.half u - v + a.gap u * (1 - a.step v)) := by
      rw [h]
      linarith
    exact (mul_pos_iff_of_pos_right hD).1 h2
  · have hv' : a.v₂ ≤ v := by linarith [a.v₂_lt_half u hu]
    rw [corrLeft, a.step_of_ge v hv']
    simp

/-- The correction factor of the edge `v = -half u` times its denominator is `half u + v`. -/
theorem corrRight_mul {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) (v : ℝ) :
    a.corrRight u v * (a.half u + v + a.gap u * (1 + a.step v)) = a.half u + v := by
  by_cases hD : a.half u + v + a.gap u * (1 + a.step v) = 0
  · have h1 : 0 ≤ a.gap u * (1 + a.step v) :=
      mul_nonneg (a.gap_nonneg u hu) (by linarith [a.neg_one_le_step v])
    have hv : v ≤ -a.v₂ := by linarith [a.v₂_lt_half u hu]
    rw [hD, mul_zero]
    rw [a.step_of_le v hv] at hD
    linarith
  · rw [corrRight, sub_mul, one_mul, div_mul_cancel₀ _ hD]
    ring

/-- The correction factor of the edge `v = -half u` is positive. -/
theorem corrRight_pos {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) (v : ℝ) : 0 < a.corrRight u v := by
  rcases lt_or_ge (-a.half u) v with hv | hv
  · have h1 : 0 ≤ a.gap u * (1 + a.step v) :=
      mul_nonneg (a.gap_nonneg u hu) (by linarith [a.neg_one_le_step v])
    have hD : 0 < a.half u + v + a.gap u * (1 + a.step v) := by linarith
    have h := corrRight_mul hu v
    have h2 : 0 < a.corrRight u v * (a.half u + v + a.gap u * (1 + a.step v)) := by
      rw [h]
      linarith
    exact (mul_pos_iff_of_pos_right hD).1 h2
  · have hv' : v ≤ -a.v₂ := by linarith [a.v₂_lt_half u hu]
    rw [corrRight, a.step_of_le v hv']
    simp

/-- The weight is positive. -/
theorem weight_pos {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) {v : ℝ} (hv : v ∈ Ioo (-a.vmax) a.vmax) :
    0 < a.weight u v :=
  mul_pos (mul_pos (a.factor_pos u hu v hv) (corrLeft_pos hu v)) (corrRight_pos hu v)

/-- **The key identity of the weight**: `W * ((half + gap)² - V²) = F`. -/
theorem weight_mul {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) {v : ℝ} (hv : v ∈ Ioo (-a.vmax) a.vmax) :
    a.weight u v * (a.radius u ^ 2 - a.fibre u v ^ 2) = a.fn u v := by
  have h1 := corrLeft_mul hu v
  have h2 := corrRight_mul hu v
  have h3 : a.radius u ^ 2 - a.fibre u v ^ 2 =
      (a.half u - v + a.gap u * (1 - a.step v)) * (a.half u + v + a.gap u * (1 + a.step v)) := by
    rw [radius, fibre]
    ring
  rw [a.fn_eq u hu v hv, h3, weight]
  calc a.factor u v * a.corrLeft u v * a.corrRight u v *
        ((a.half u - v + a.gap u * (1 - a.step v)) * (a.half u + v + a.gap u * (1 + a.step v)))
      = a.factor u v * (a.corrLeft u v * (a.half u - v + a.gap u * (1 - a.step v))) *
        (a.corrRight u v * (a.half u + v + a.gap u * (1 + a.step v))) := by ring
    _ = (a.half u ^ 2 - v ^ 2) * a.factor u v := by
      rw [h1, h2]
      ring

/-- The new fibre coordinate is strictly increasing in the old one. -/
theorem strictMono_fibre {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) : StrictMono (a.fibre u) := by
  intro v v' h
  have h1 : a.gap u * a.step v ≤ a.gap u * a.step v' :=
    mul_le_mul_of_nonneg_left (a.monotone_step h.le) (a.gap_nonneg u hu)
  rw [fibre, fibre]
  linarith

/-- The bound of the fibre coordinate is beyond the step. -/
theorem v₂_lt_vmax {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) : a.v₂ < a.vmax :=
  (a.v₂_lt_half u hu).trans (a.half_lt_vmax u hu)

/-- The new fibre coordinate at the upper bound of the old one. -/
theorem fibre_vmax {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) : a.fibre u a.vmax = a.vmax + a.gap u := by
  rw [fibre, a.step_of_ge _ (v₂_lt_vmax hu).le, mul_one]

/-- The new fibre coordinate at the lower bound of the old one. -/
theorem fibre_neg_vmax {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) :
    a.fibre u (-a.vmax) = -(a.vmax + a.gap u) := by
  rw [fibre, a.step_of_le _ (neg_le_neg (v₂_lt_vmax hu).le)]
  ring

/-- The new fibre coordinate is bounded by `vmax + gap u`. -/
theorem abs_fibre_lt {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) {v : ℝ} (hv : v ∈ Ioo (-a.vmax) a.vmax) :
    |a.fibre u v| < a.vmax + a.gap u := by
  rw [abs_lt, ← fibre_neg_vmax hu, ← fibre_vmax hu]
  exact ⟨strictMono_fibre hu hv.1, strictMono_fibre hu hv.2⟩

/-- Every value of absolute value less than `vmax + gap u` is taken by the new fibre
coordinate. -/
theorem exists_fibre_eq {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) {V : ℝ} (hV : |V| < a.vmax + a.gap u) :
    ∃ v ∈ Ioo (-a.vmax) a.vmax, a.fibre u v = V := by
  have hpos : 0 < a.vmax := by
    have h1 := a.v₂_lt_half u hu
    have h2 := a.half_lt_vmax u hu
    have h3 : (1 : ℝ) = a.step a.v₂ := (a.step_of_ge _ le_rfl).symm
    have h4 : a.step (-a.v₂) = -1 := a.step_of_le _ le_rfl
    have h5 : 0 < a.v₂ := by
      by_contra h
      have h6 : a.step a.v₂ ≤ a.step (-a.v₂) := a.monotone_step (by linarith)
      rw [h4, ← h3] at h6
      linarith
    linarith
  have hcont : ContinuousOn (a.fibre u) (Icc (-a.vmax) a.vmax) := by
    unfold fibre
    exact (continuous_id.add (continuous_const.mul a.contDiff_step.continuous)).continuousOn
  have h := intermediate_value_Ioo (by linarith : -a.vmax ≤ a.vmax) hcont
  rw [fibre_neg_vmax hu, fibre_vmax hu] at h
  obtain ⟨v, hv, hvV⟩ := h (abs_lt.1 hV)
  exact ⟨v, hv, hvV⟩

/-- The derivative of the new fibre coordinate in the old one is at least `1`. -/
theorem hasDerivAt_fibre {u : ℝ} (hu : u ∈ Ioo a.lo a.hi) (v : ℝ) :
    HasDerivAt (a.fibre u) (1 + a.gap u * deriv a.step v) v ∧ 1 ≤ 1 + a.gap u * deriv a.step v := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt a.step (deriv a.step v) v :=
      (a.contDiff_step.differentiable (by simp) v).hasDerivAt
    exact (hasDerivAt_id v).add (h1.const_mul (a.gap u))
  · have h2 : 0 ≤ deriv a.step v := a.monotone_step.deriv_nonneg
    have h3 := mul_nonneg (a.gap_nonneg u hu) h2
    linarith

/-- The half-width composed with the first projection is smooth. -/
theorem contDiffAt_half_fst {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a.lo a.hi) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.half p.1) p :=
  ContDiffAt.comp p (a.contDiffOn_half.contDiffAt (Ioo_mem_nhds hp.1 hp.2)) contDiffAt_fst

/-- The gap composed with the first projection is smooth. -/
theorem contDiffAt_gap_fst {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a.lo a.hi) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.gap p.1) p :=
  ContDiffAt.comp p (a.contDiffOn_gap.contDiffAt (Ioo_mem_nhds hp.1 hp.2)) contDiffAt_fst

/-- The step composed with the second projection is smooth. -/
theorem contDiffAt_step_snd (p : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.step p.2) p :=
  (a.contDiff_step.comp contDiff_snd).contDiffAt

/-- The new fibre coordinate is a smooth function of the two variables. -/
theorem contDiffAt_fibre {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a.lo a.hi) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.fibre p.1 p.2) p :=
  contDiffAt_snd.add ((contDiffAt_gap_fst hp).mul (contDiffAt_step_snd p))

/-- The correction factor of the edge `v = half u` is a smooth function of the two variables. -/
theorem contDiffAt_corrLeft {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a.lo a.hi) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.corrLeft p.1 p.2) p := by
  rcases lt_or_ge p.2 (a.half p.1) with hv | hv
  · have h1 : 0 ≤ a.gap p.1 * (1 - a.step p.2) :=
      mul_nonneg (a.gap_nonneg _ hp) (by linarith [a.step_le_one p.2])
    have hD : a.half p.1 - p.2 + a.gap p.1 * (1 - a.step p.2) ≠ 0 := by
      have : 0 < a.half p.1 - p.2 + a.gap p.1 * (1 - a.step p.2) := by linarith
      exact this.ne'
    have hnum : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.gap p.1 * (1 - a.step p.2)) p :=
      (contDiffAt_gap_fst hp).mul (contDiffAt_const.sub (contDiffAt_step_snd p))
    have hden : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => a.half p.1 - p.2 + a.gap p.1 * (1 - a.step p.2)) p :=
      ((contDiffAt_half_fst hp).sub contDiffAt_snd).add hnum
    exact contDiffAt_const.sub (hnum.div hden hD)
  · have hv' : a.v₂ < p.2 := lt_of_lt_of_le (a.v₂_lt_half _ hp) hv
    have hev : (fun p : ℝ × ℝ => a.corrLeft p.1 p.2) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {q : ℝ × ℝ | a.v₂ < q.2} := isOpen_lt continuous_const continuous_snd
      filter_upwards [hopen.mem_nhds hv'] with q hq
      rw [corrLeft, a.step_of_ge q.2 (le_of_lt hq)]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The correction factor of the edge `v = -half u` is a smooth function of the two
variables. -/
theorem contDiffAt_corrRight {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a.lo a.hi) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.corrRight p.1 p.2) p := by
  rcases lt_or_ge (-a.half p.1) p.2 with hv | hv
  · have h1 : 0 ≤ a.gap p.1 * (1 + a.step p.2) :=
      mul_nonneg (a.gap_nonneg _ hp) (by linarith [a.neg_one_le_step p.2])
    have hD : a.half p.1 + p.2 + a.gap p.1 * (1 + a.step p.2) ≠ 0 := by
      have : 0 < a.half p.1 + p.2 + a.gap p.1 * (1 + a.step p.2) := by linarith
      exact this.ne'
    have hnum : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.gap p.1 * (1 + a.step p.2)) p :=
      (contDiffAt_gap_fst hp).mul (contDiffAt_const.add (contDiffAt_step_snd p))
    have hden : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => a.half p.1 + p.2 + a.gap p.1 * (1 + a.step p.2)) p :=
      ((contDiffAt_half_fst hp).add contDiffAt_snd).add hnum
    exact contDiffAt_const.sub (hnum.div hden hD)
  · have hv' : p.2 < -a.v₂ := by linarith [a.v₂_lt_half _ hp]
    have hev : (fun p : ℝ × ℝ => a.corrRight p.1 p.2) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {q : ℝ × ℝ | q.2 < -a.v₂} := isOpen_lt continuous_snd continuous_const
      filter_upwards [hopen.mem_nhds hv'] with q hq
      rw [corrRight, a.step_of_le q.2 (le_of_lt hq)]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The weight is a smooth function of the two variables. -/
theorem contDiffAt_weight {p : ℝ × ℝ} (hp : p ∈ Ioo a.lo a.hi ×ˢ Ioo (-a.vmax) a.vmax) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.weight p.1 p.2) p :=
  ((a.contDiffOn_factor.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).mul
    (contDiffAt_corrLeft hp.1)).mul (contDiffAt_corrRight hp.1)

end Arm

/-- The first two coordinates of a point of three-space, as a continuous linear map. -/
def coords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

/-- The first two coordinates of a point of three-space. -/
@[simp]
theorem coords_apply (q : EuclideanSpace ℝ (Fin 3)) : coords q = (q 0, q 1) := rfl

namespace Arm

variable (a : Arm)

/-- The domain of the chart of an arm: the points `(u, v, z)` of three-space with `lo < u < hi`
and `|v| < vmax`. -/
def dom : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ∈ Ioo a.lo a.hi ∧ q 1 ∈ Ioo (-a.vmax) a.vmax}

/-- The image of the chart of an arm: the points `(u, V, w)` of three-space with `lo < u < hi`
and `|V| < vmax + gap u`. -/
def img : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Ioo a.lo a.hi ∧ |p 1| < a.vmax + a.gap (p 0)}

/-- The chart of an arm: `(u, v, z) ↦ (u, v + gap u * step v, z / √(W (u, v)))`. -/
def chart (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, a.fibre (q 0) (q 1), q 2 / √(a.weight (q 0) (q 1))]

/-- The chart keeps the axis coordinate. -/
@[simp]
theorem chart_apply_zero (q : EuclideanSpace ℝ (Fin 3)) : a.chart q 0 = q 0 := rfl

/-- The fibre coordinate of the chart. -/
@[simp]
theorem chart_apply_one (q : EuclideanSpace ℝ (Fin 3)) :
    a.chart q 1 = a.fibre (q 0) (q 1) := rfl

/-- The height coordinate of the chart. -/
@[simp]
theorem chart_apply_two (q : EuclideanSpace ℝ (Fin 3)) :
    a.chart q 2 = q 2 / √(a.weight (q 0) (q 1)) := rfl

variable {a}

/-- **The defining function in the chart.**  On the domain of the chart, `z² - F (u, v)` is the
weight times `V² + w² - (half u + gap u)²`, where `(u, V, w)` are the chart coordinates. -/
theorem sq_sub_fn_eq {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ a.dom) :
    q 2 ^ 2 - a.fn (q 0) (q 1) = a.weight (q 0) (q 1) *
      (a.chart q 1 ^ 2 + a.chart q 2 ^ 2 - a.radius (a.chart q 0) ^ 2) := by
  have hW := weight_pos hq.1 hq.2
  have h := weight_mul hq.1 hq.2
  rw [chart_apply_zero, chart_apply_one, chart_apply_two, div_pow, Real.sq_sqrt hW.le, ← h]
  field_simp
  ring

/-- The chart is injective on its domain. -/
theorem injOn_chart : InjOn a.chart a.dom := by
  intro q hq q' hq' h
  have h0 : q 0 = q' 0 := by
    rw [← a.chart_apply_zero q, h, chart_apply_zero]
  have h1 : a.fibre (q 0) (q 1) = a.fibre (q' 0) (q' 1) := by
    rw [← a.chart_apply_one q, h, chart_apply_one]
  have h2 : q 2 / √(a.weight (q 0) (q 1)) = q' 2 / √(a.weight (q' 0) (q' 1)) := by
    rw [← a.chart_apply_two q, h, chart_apply_two]
  rw [← h0] at h1 h2
  have h1' : q 1 = q' 1 := (strictMono_fibre hq.1).injective h1
  rw [← h1'] at h2
  have hW : √(a.weight (q 0) (q 1)) ≠ 0 := (Real.sqrt_pos.2 (weight_pos hq.1 hq.2)).ne'
  have h2' : q 2 = q' 2 := by
    field_simp at h2
    exact h2
  ext i
  fin_cases i
  · exact h0
  · exact h1'
  · exact h2'

/-- The reciprocal of the square root of the weight is a smooth function of the two
variables. -/
theorem contDiffAt_inv_sqrt_weight {p : ℝ × ℝ} (hp : p ∈ Ioo a.lo a.hi ×ˢ Ioo (-a.vmax) a.vmax) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (√(a.weight p.1 p.2))⁻¹) p := by
  have hW := weight_pos hp.1 hp.2
  exact ((contDiffAt_weight hp).sqrt hW.ne').inv (Real.sqrt_pos.2 hW).ne'

/-- The chart is smooth at the points of its domain. -/
theorem contDiffAt_chart {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ a.dom) :
    ContDiffAt ℝ ∞ a.chart q := by
  have hc : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => coords q) q :=
    coords.contDiff.contDiffAt
  have hp : coords q ∈ Ioo a.lo a.hi ×ˢ Ioo (-a.vmax) a.vmax := hq
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
  · exact ContDiffAt.comp q (contDiffAt_fibre hp.1) hc
  · have h2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 2) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
    have h3 : ContDiffAt ℝ ∞ ((fun p : ℝ × ℝ => (√(a.weight p.1 p.2))⁻¹) ∘
        fun q : EuclideanSpace ℝ (Fin 3) => coords q) q :=
      ContDiffAt.comp q (contDiffAt_inv_sqrt_weight hp) hc
    exact (h2.mul h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => div_eq_mul_inv _ _)

/-- **The components of the derivative of the chart**: the derivative is triangular. -/
theorem fderiv_chart_apply {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ a.dom)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ a.chart q v 0 = v 0 ∧
    fderiv ℝ a.chart q v 1 =
      fderiv ℝ (fun p : ℝ × ℝ => a.fibre p.1 p.2) (coords q) (coords v) ∧
    fderiv ℝ a.chart q v 2 =
      q 2 * fderiv ℝ (fun p : ℝ × ℝ => (√(a.weight p.1 p.2))⁻¹) (coords q) (coords v) +
        (√(a.weight (q 0) (q 1)))⁻¹ * v 2 := by
  have hL : HasFDerivAt a.chart (fderiv ℝ a.chart q) q :=
    ((contDiffAt_chart hq).differentiableAt (by simp)).hasFDerivAt
  have hp : coords q ∈ Ioo a.lo a.hi ×ˢ Ioo (-a.vmax) a.vmax := hq
  have hcomp : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => a.chart q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ a.chart q)) q :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hL
  refine ⟨?_, ?_, ?_⟩
  · have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => a.chart q 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hcomp 0).unique h0)
  · have hF : HasFDerivAt (fun p : ℝ × ℝ => a.fibre p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => a.fibre p.1 p.2) (coords q)) (coords q) :=
      ((contDiffAt_fibre hp.1).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => a.chart q 1)
        ((fderiv ℝ (fun p : ℝ × ℝ => a.fibre p.1 p.2) (coords q)).comp coords) q :=
      hF.comp q coords.hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hcomp 1).unique h1)
  · have hω : HasFDerivAt (fun p : ℝ × ℝ => (√(a.weight p.1 p.2))⁻¹)
        (fderiv ℝ (fun p : ℝ × ℝ => (√(a.weight p.1 p.2))⁻¹) (coords q)) (coords q) :=
      ((contDiffAt_inv_sqrt_weight hp).differentiableAt (by simp)).hasFDerivAt
    have hω' : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (√(a.weight (q 0) (q 1)))⁻¹)
        ((fderiv ℝ (fun p : ℝ × ℝ => (√(a.weight p.1 p.2))⁻¹) (coords q)).comp coords) q :=
      hω.comp q coords.hasFDerivAt
    have hz : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => a.chart q 2) _ q :=
      (hz.mul hω').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => div_eq_mul_inv _ _)
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      ((hcomp 2).unique h2)
    simpa using h3

/-- The derivative of the new fibre coordinate in the direction of the old one. -/
theorem fderiv_fibre_apply {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a.lo a.hi) (t : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => a.fibre p.1 p.2) p (0, t) =
      t * (1 + a.gap p.1 * deriv a.step p.2) := by
  have hF : HasFDerivAt (fun p : ℝ × ℝ => a.fibre p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => a.fibre p.1 p.2) p) p :=
    ((contDiffAt_fibre hp).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => a.fibre (p + s • ((0 : ℝ), (1 : ℝ))).1
      (p + s • ((0 : ℝ), (1 : ℝ))).2)
      (fderiv ℝ (fun p : ℝ × ℝ => a.fibre p.1 p.2) p (0, 1)) 0 := hF.hasLineDerivAt (0, 1)
  have h2 : HasDerivAt (fun s : ℝ => a.fibre p.1 (p.2 + s))
      (1 + a.gap p.1 * deriv a.step p.2) 0 :=
    HasDerivAt.comp_const_add p.2 0 (by rw [add_zero]; exact (hasDerivAt_fibre hp p.2).1)
  have h3 : (fun s : ℝ => a.fibre (p + s • ((0 : ℝ), (1 : ℝ))).1
      (p + s • ((0 : ℝ), (1 : ℝ))).2) = fun s : ℝ => a.fibre p.1 (p.2 + s) := by
    funext s
    simp
  rw [h3] at h1
  have h4 : ((0 : ℝ), t) = t • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h4, map_smul, h1.unique h2, smul_eq_mul]

/-- The derivative of the chart at a point of its domain is injective. -/
theorem injective_fderiv_chart {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ a.dom) :
    Function.Injective (fderiv ℝ a.chart q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨h0, h1, h2⟩ := fderiv_chart_apply hq v
  rw [hv] at h0 h1 h2
  have hv0 : v 0 = 0 := h0.symm
  have hv1 : v 1 = 0 := by
    have hc : coords v = (0, v 1) := by rw [coords_apply, hv0]
    rw [hc, fderiv_fibre_apply (p := coords q) hq.1] at h1
    have hpos := (hasDerivAt_fibre hq.1 (q 1)).2
    have h1' : v 1 * (1 + a.gap (q 0) * deriv a.step (q 1)) = 0 := h1.symm
    rcases mul_eq_zero.1 h1' with h | h
    · exact h
    · exfalso
      change 1 ≤ 1 + a.gap (q 0) * deriv a.step (q 1) at hpos
      linarith
  have hv2 : v 2 = 0 := by
    have hc : coords v = 0 := by rw [coords_apply, hv0, hv1]; rfl
    rw [hc, map_zero, mul_zero, zero_add] at h2
    have hW : (√(a.weight (q 0) (q 1)))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.2 (weight_pos hq.1 hq.2)).ne'
    exact (mul_eq_zero.1 h2.symm).resolve_left hW
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- The derivative of the chart at a point of its domain is invertible. -/
theorem exists_hasFDerivAt_chart {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ a.dom) :
    ∃ f' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt a.chart (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q := by
  have hL : HasFDerivAt a.chart (fderiv ℝ a.chart q) q :=
    ((contDiffAt_chart hq).differentiableAt (by simp)).hasFDerivAt
  let e := LinearEquiv.ofInjectiveEndo
    (fderiv ℝ a.chart q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (injective_fderiv_chart hq)
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  have he : (e.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) = fderiv ℝ a.chart q := by
    ext v : 1
    exact congrFun (LinearEquiv.coe_ofInjectiveEndo
      (fderiv ℝ a.chart q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (injective_fderiv_chart hq)) v
  rw [he]
  exact hL

/-- **The chart preserves the orientation**: the determinant of its derivative in the standard
basis is positive. -/
theorem det_fderiv_chart_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ a.dom) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ a.chart q (EuclideanSpace.single j (1 : ℝ)) := by
  have hA : ∀ j : Fin 3, fderiv ℝ a.chart q (EuclideanSpace.single j (1 : ℝ)) 0 =
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 :=
    fun j => (fderiv_chart_apply hq _).1
  have hB := (fderiv_chart_apply hq (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).2.1
  have hC := (fderiv_chart_apply hq (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).2
  have hc1 : coords (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = (0, 1) := by
    simp [coords_apply]
  have hc2 : coords (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    simp [coords_apply]
  rw [hc1, fderiv_fibre_apply (p := coords q) hq.1, one_mul] at hB
  rw [hc2, map_zero, map_zero, mul_zero, zero_add] at hC
  have hpos := (hasDerivAt_fibre hq.1 (q 1)).2
  have hW : 0 < (√(a.weight (q 0) (q 1)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (weight_pos hq.1 hq.2))
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hA, hB, hC.1, hC.2]
  simp only [coords_apply, PiLp.single_apply]
  norm_num
  rw [if_neg (by decide), if_neg (by decide), add_zero]
  exact mul_pos (by linarith) hW

/-- The chart maps its domain onto the set `img`. -/
theorem image_chart : a.chart '' a.dom = a.img := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, abs_fibre_lt hq.1 hq.2⟩
  · intro hp
    obtain ⟨v, hv, hvV⟩ := exists_fibre_eq hp.1 hp.2
    have hW : √(a.weight (p 0) v) ≠ 0 := (Real.sqrt_pos.2 (weight_pos hp.1 hv)).ne'
    refine ⟨!₂[p 0, v, p 2 * √(a.weight (p 0) v)], ⟨hp.1, hv⟩, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hvV
    · change p 2 * √(a.weight (p 0) v) / √(a.weight (p 0) v) = p 2
      field_simp

/-- The chart maps its domain into its image. -/
theorem chart_mem_img {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ a.dom) : a.chart q ∈ a.img := by
  rw [← image_chart]
  exact mem_image_of_mem _ hq

end Arm

end QuantumRep.InfiniteImage
