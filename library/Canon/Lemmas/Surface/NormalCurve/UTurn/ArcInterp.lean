/-
The U-turn move, the new arc: interpolation of the two strands in coordinates.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The new arc of a U-turn: interpolation in coordinates

The U-turn move replaces a piece of a curve which crosses an edge and comes back by an arc which
stays on the far side of the edge.  In suitable coordinates `(Θ, μ)` near the edge (`μ` the
height above the edge, `Θ` a position along it) the two strands of the curve next to the piece
have increasing position, and the new arc is obtained by blending them with an affine function
in the middle: its position is still increasing, so it is regular and injective.  This file
holds this one-dimensional interpolation.

## Main definitions

* `Surface.UTurnArc.step a b`: a smooth nondecreasing step from `0` (up to `a`) to `1` (from `b`).
* `Surface.UTurnArc.blend t₁ t₂ ε A M B`: the function which is `A` up to `t₁ - 5 ε`, `M`
  between `t₁ - 4 ε` and `t₂ + 4 ε` and `B` from `t₂ + 5 ε` on.

## Main statements

* `Surface.UTurnArc.exists_uturn_coords`: the two strands, given in coordinates, are joined by a
  smooth curve with increasing position and positive height, close to the segment between their
  ends, which leaves the first strand for good and meets the second only where it joins it.
-/

open Set
open scoped ContDiff Topology

namespace Surface.UTurnArc

/-! ### A smooth step -/

/-- A smooth step: `0` up to `a`, `1` from `b` on, nondecreasing in between. -/
noncomputable def step (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem monotone_step {a b : ℝ} (hab : a < b) : Monotone (step a b) := fun _ _ hst =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hst a) (sub_pos.2 hab).le)

theorem step_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : step a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 hab).le)

theorem step_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : step a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right h a))

theorem step_nonneg (a b t : ℝ) : 0 ≤ step a b t := Real.smoothTransition.nonneg _

theorem step_le_one (a b t : ℝ) : step a b t ≤ 1 := Real.smoothTransition.le_one _

theorem step_pos {a b t : ℝ} (hab : a < b) (h : a < t) : 0 < step a b t :=
  Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 h) (sub_pos.2 hab))

theorem step_lt_one {a b t : ℝ} (hab : a < b) (h : t < b) : step a b t < 1 :=
  Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (sub_pos.2 hab)).2 (sub_lt_sub_right h a))

theorem deriv_step_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ deriv (step a b) t :=
  (monotone_step hab).deriv_nonneg

/-! ### Convex combinations of two numbers -/

theorem lerp_pos {x a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : x < 1 → 0 < a)
    (hb : 0 < x → 0 < b) : 0 < (1 - x) * a + x * b := by
  rcases hx0.eq_or_lt with rfl | h0
  · simpa using ha one_pos
  · rcases hx1.eq_or_lt with rfl | h1
    · simpa using hb one_pos
    · exact add_pos (mul_pos (sub_pos.2 h1) (ha h1)) (mul_pos h0 (hb h0))

theorem lerp_le {x a b c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : x < 1 → a ≤ c)
    (hb : 0 < x → b ≤ c) : (1 - x) * a + x * b ≤ c := by
  rcases hx0.eq_or_lt with rfl | h0
  · simpa using ha one_pos
  · rcases hx1.eq_or_lt with rfl | h1
    · simpa using hb one_pos
    · nlinarith [mul_le_mul_of_nonneg_left (ha h1) (sub_pos.2 h1).le,
        mul_le_mul_of_nonneg_left (hb h0) h0.le]

theorem le_lerp_of_le {x a b c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ (1 - x) * a + x * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 ha), mul_nonneg hx0 (sub_nonneg.2 hb)]

theorem lt_lerp {x a b : ℝ} (hx : 0 < x) (hab : a < b) : a < (1 - x) * a + x * b := by
  nlinarith [mul_pos hx (sub_pos.2 hab)]

theorem le_lerp {x a b : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) : a ≤ (1 - x) * a + x * b := by
  nlinarith [mul_nonneg hx (sub_nonneg.2 hab)]

theorem lerp_lt {x a b : ℝ} (hx : x < 1) (hab : a < b) : (1 - x) * a + x * b < b := by
  nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hab)]

theorem le_lerp' {x a b : ℝ} (hx : x ≤ 1) (hba : b ≤ a) : b ≤ (1 - x) * a + x * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hba)]

/-! ### Closeness to the value at an end of an interval -/

/-- Closeness to the value at the right end of an interval. -/
theorem exists_pos_forall_abs_lt_right {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousWithinAt f (Icc a b) b) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ t ∈ Icc a b, b - r < t → |f t - f b| < η := by
  obtain ⟨r, hr, h⟩ := Metric.continuousWithinAt_iff.1 hf η hη
  refine ⟨r, hr, fun t ht htr => ?_⟩
  have := h ht (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  rwa [Real.dist_eq] at this

/-- Closeness to the value at the left end of an interval. -/
theorem exists_pos_forall_abs_lt_left {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousWithinAt f (Icc a b) a) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ t ∈ Icc a b, t < a + r → |f t - f a| < η := by
  obtain ⟨r, hr, h⟩ := Metric.continuousWithinAt_iff.1 hf η hη
  refine ⟨r, hr, fun t ht htr => ?_⟩
  have := h ht (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
  rwa [Real.dist_eq] at this

/-! ### Blending three functions -/

/-- The function which is `A` up to `t₁ - 5 ε`, `M` between `t₁ - 4 ε` and `t₂ + 4 ε`, and `B`
from `t₂ + 5 ε` on, with smooth monotone transitions in between. -/
noncomputable def blend (t₁ t₂ ε : ℝ) (A M B : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - step (t₁ - 5 * ε) (t₁ - 4 * ε) t) * A t + step (t₁ - 5 * ε) (t₁ - 4 * ε) t *
    ((1 - step (t₂ + 4 * ε) (t₂ + 5 * ε) t) * M t + step (t₂ + 4 * ε) (t₂ + 5 * ε) t * B t)

variable {t₁ t₂ ε : ℝ} {A M B : ℝ → ℝ}

theorem blend_left (hε : 0 < ε) {t : ℝ} (h : t ≤ t₁ - 5 * ε) : blend t₁ t₂ ε A M B t = A t := by
  simp [blend, step_of_le (show t₁ - 5 * ε < t₁ - 4 * ε by linarith) h]

theorem blend_of_lt (hε : 0 < ε) {t : ℝ} (h : t < t₂ + 4 * ε) :
    blend t₁ t₂ ε A M B t = (1 - step (t₁ - 5 * ε) (t₁ - 4 * ε) t) * A t +
      step (t₁ - 5 * ε) (t₁ - 4 * ε) t * M t := by
  simp [blend, step_of_le (show t₂ + 4 * ε < t₂ + 5 * ε by linarith) h.le]

theorem blend_of_gt (hε : 0 < ε) {t : ℝ} (h : t₁ - 4 * ε < t) :
    blend t₁ t₂ ε A M B t = (1 - step (t₂ + 4 * ε) (t₂ + 5 * ε) t) * M t +
      step (t₂ + 4 * ε) (t₂ + 5 * ε) t * B t := by
  simp [blend, step_of_ge (show t₁ - 5 * ε < t₁ - 4 * ε by linarith) h.le]

theorem blend_mid (hε : 0 < ε) {t : ℝ} (h : t₁ - 4 * ε < t)
    (h' : t < t₂ + 4 * ε) : blend t₁ t₂ ε A M B t = M t := by
  rw [blend_of_gt hε h]
  simp [step_of_le (show t₂ + 4 * ε < t₂ + 5 * ε by linarith) h'.le]

theorem blend_right (ht : t₁ < t₂) (hε : 0 < ε) {t : ℝ} (h : t₂ + 5 * ε ≤ t) :
    blend t₁ t₂ ε A M B t = B t := by
  rw [blend_of_gt hε (by linarith)]
  simp [step_of_ge (show t₂ + 4 * ε < t₂ + 5 * ε by linarith) h]

/-- A blend is smooth where its pieces are. -/
theorem contDiffAt_blend (ht : t₁ < t₂) (hε : 0 < ε) (hM : ContDiff ℝ ∞ M) {t : ℝ}
    (hA : t < t₁ - 3 * ε → ContDiffAt ℝ ∞ A t) (hB : t₂ + 3 * ε < t → ContDiffAt ℝ ∞ B t) :
    ContDiffAt ℝ ∞ (blend t₁ t₂ ε A M B) t := by
  rcases lt_or_ge t (t₁ - 3 * ε) with h | h
  · have he : blend t₁ t₂ ε A M B =ᶠ[𝓝 t] fun s => (1 - step (t₁ - 5 * ε) (t₁ - 4 * ε) s) * A s +
        step (t₁ - 5 * ε) (t₁ - 4 * ε) s * M s := by
      filter_upwards [Iio_mem_nhds (show t < t₂ + 4 * ε by linarith)] with s hs
        using blend_of_lt hε hs
    exact (((contDiffAt_const.sub (contDiff_step _ _).contDiffAt).mul (hA h)).add
      ((contDiff_step _ _).contDiffAt.mul hM.contDiffAt)).congr_of_eventuallyEq he
  · rcases lt_or_ge (t₂ + 3 * ε) t with h' | h'
    · have he : blend t₁ t₂ ε A M B =ᶠ[𝓝 t] fun s =>
          (1 - step (t₂ + 4 * ε) (t₂ + 5 * ε) s) * M s +
            step (t₂ + 4 * ε) (t₂ + 5 * ε) s * B s := by
        filter_upwards [Ioi_mem_nhds (show t₁ - 4 * ε < t by linarith)] with s hs
          using blend_of_gt hε hs
      exact (((contDiffAt_const.sub (contDiff_step _ _).contDiffAt).mul hM.contDiffAt).add
        ((contDiff_step _ _).contDiffAt.mul (hB h'))).congr_of_eventuallyEq he
    · have he : blend t₁ t₂ ε A M B =ᶠ[𝓝 t] M := by
        filter_upwards [Ioo_mem_nhds (show t₁ - 4 * ε < t by linarith)
          (show t < t₂ + 4 * ε by linarith)] with s hs using blend_mid hε hs.1 hs.2
      exact hM.contDiffAt.congr_of_eventuallyEq he

/-- A blend of increasing functions, the middle one between the two others, has positive
derivative. -/
theorem deriv_blend_pos (ht : t₁ < t₂) (hε : 0 < ε) {β : ℝ} (hβ : 0 < β)
    (hM : ∀ t, HasDerivAt M β t) {t : ℝ}
    (hA : t < t₁ - 3 * ε → DifferentiableAt ℝ A t ∧ 0 < deriv A t ∧ A t ≤ M t)
    (hB : t₂ + 3 * ε < t → DifferentiableAt ℝ B t ∧ 0 < deriv B t ∧ M t ≤ B t) :
    0 < deriv (blend t₁ t₂ ε A M B) t := by
  have h₁ab : t₁ - 5 * ε < t₁ - 4 * ε := by linarith
  have h₂ab : t₂ + 4 * ε < t₂ + 5 * ε := by linarith
  rcases lt_or_ge t (t₁ - 3 * ε) with h | h
  · have he : blend t₁ t₂ ε A M B =ᶠ[𝓝 t] fun s => (1 - step (t₁ - 5 * ε) (t₁ - 4 * ε) s) * A s +
        step (t₁ - 5 * ε) (t₁ - 4 * ε) s * M s := by
      filter_upwards [Iio_mem_nhds (show t < t₂ + 4 * ε by linarith)] with s hs
        using blend_of_lt hε hs
    obtain ⟨hAd, hA', hAM⟩ := hA h
    have hχd : HasDerivAt (step (t₁ - 5 * ε) (t₁ - 4 * ε))
        (deriv (step (t₁ - 5 * ε) (t₁ - 4 * ε)) t) t :=
      ((contDiff_step _ _).differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun s => (1 - step (t₁ - 5 * ε) (t₁ - 4 * ε) s) * A s +
        step (t₁ - 5 * ε) (t₁ - 4 * ε) s * M s)
        (-deriv (step (t₁ - 5 * ε) (t₁ - 4 * ε)) t * A t +
          (1 - step (t₁ - 5 * ε) (t₁ - 4 * ε) t) * deriv A t +
          (deriv (step (t₁ - 5 * ε) (t₁ - 4 * ε)) t * M t +
            step (t₁ - 5 * ε) (t₁ - 4 * ε) t * β)) t :=
      ((hχd.const_sub 1).mul hAd.hasDerivAt).add (hχd.mul (hM t))
    rw [he.deriv_eq, hd.deriv]
    have h0 := deriv_step_nonneg h₁ab t
    have hpos := lerp_pos (step_nonneg _ _ t) (step_le_one _ _ t) (fun _ => hA')
      (fun _ => hβ) (x := step (t₁ - 5 * ε) (t₁ - 4 * ε) t)
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hAM)]
  · rcases lt_or_ge (t₂ + 3 * ε) t with h' | h'
    · have he : blend t₁ t₂ ε A M B =ᶠ[𝓝 t] fun s =>
          (1 - step (t₂ + 4 * ε) (t₂ + 5 * ε) s) * M s +
            step (t₂ + 4 * ε) (t₂ + 5 * ε) s * B s := by
        filter_upwards [Ioi_mem_nhds (show t₁ - 4 * ε < t by linarith)] with s hs
          using blend_of_gt hε hs
      obtain ⟨hBd, hB', hMB⟩ := hB h'
      have hχd : HasDerivAt (step (t₂ + 4 * ε) (t₂ + 5 * ε))
          (deriv (step (t₂ + 4 * ε) (t₂ + 5 * ε)) t) t :=
        ((contDiff_step _ _).differentiable (by simp) t).hasDerivAt
      have hd : HasDerivAt (fun s => (1 - step (t₂ + 4 * ε) (t₂ + 5 * ε) s) * M s +
          step (t₂ + 4 * ε) (t₂ + 5 * ε) s * B s)
          (-deriv (step (t₂ + 4 * ε) (t₂ + 5 * ε)) t * M t +
            (1 - step (t₂ + 4 * ε) (t₂ + 5 * ε) t) * β +
            (deriv (step (t₂ + 4 * ε) (t₂ + 5 * ε)) t * B t +
              step (t₂ + 4 * ε) (t₂ + 5 * ε) t * deriv B t)) t :=
        ((hχd.const_sub 1).mul (hM t)).add (hχd.mul hBd.hasDerivAt)
      rw [he.deriv_eq, hd.deriv]
      have h0 := deriv_step_nonneg h₂ab t
      have hpos := lerp_pos (step_nonneg _ _ t) (step_le_one _ _ t) (fun _ => hβ)
        (fun _ => hB') (x := step (t₂ + 4 * ε) (t₂ + 5 * ε) t)
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hMB)]
    · have he : blend t₁ t₂ ε A M B =ᶠ[𝓝 t] M := by
        filter_upwards [Ioo_mem_nhds (show t₁ - 4 * ε < t by linarith)
          (show t < t₂ + 4 * ε by linarith)] with s hs using blend_mid hε hs.1 hs.2
      rw [he.deriv_eq, (hM t).deriv]
      exact hβ

/-- A blend of positive functions is positive. -/
theorem blend_pos (hε : 0 < ε) {t : ℝ} (hA : t < t₁ - 4 * ε → 0 < A t)
    (hM : 0 < M t) (hB : t₂ + 4 * ε < t → 0 < B t) : 0 < blend t₁ t₂ ε A M B t := by
  refine lerp_pos (step_nonneg _ _ t) (step_le_one _ _ t) (fun hx => hA ?_) fun _ =>
    lerp_pos (step_nonneg _ _ t) (step_le_one _ _ t) (fun _ => hM) fun hx => hB ?_
  · by_contra hcon
    exact hx.ne (step_of_ge (by linarith) (not_lt.1 hcon))
  · by_contra hcon
    exact hx.ne' (step_of_le (by linarith) (not_lt.1 hcon))

/-- A blend of functions bounded by `c` is bounded by `c`. -/
theorem blend_le (hε : 0 < ε) {c t : ℝ} (hA : t < t₁ - 4 * ε → A t ≤ c)
    (hM : M t ≤ c) (hB : t₂ + 4 * ε < t → B t ≤ c) : blend t₁ t₂ ε A M B t ≤ c := by
  refine lerp_le (step_nonneg _ _ t) (step_le_one _ _ t) (fun hx => hA ?_) fun _ =>
    lerp_le (step_nonneg _ _ t) (step_le_one _ _ t) (fun _ => hM) fun hx => hB ?_
  · by_contra hcon
    exact hx.ne (step_of_ge (by linarith) (not_lt.1 hcon))
  · by_contra hcon
    exact hx.ne' (step_of_le (by linarith) (not_lt.1 hcon))

/-! ### The U-turn in coordinates -/

/-- **The U-turn in coordinates.**  Two pieces of curves `(Θ₁, μ₁)` on `[t₁ - δ₀, t₁]` and
`(Θ₂, μ₂)` on `[t₂, t₂ + δ₀]`, with increasing first coordinate, the second coordinate
decreasing to `0` at `t₁` on the first and increasing from `0` at `t₂` on the second, and
`Θ₁ t₁ < Θ₂ t₂`, are joined by a smooth curve `(θ, μ)` on `[t₁ - δ, t₂ + δ]` which follows them
on `[t₁ - δ, t₁ - δ']` and on `[t₂ + δ', t₂ + δ]`, has increasing first coordinate and positive
second coordinate, stays in the `η`-neighbourhood of the segment from `(Θ₁ t₁, 0)` to
`(Θ₂ t₂, 0)`, and between `t₁ - δ'` and `t₂ + δ'` does not meet the two given pieces. -/
theorem exists_uturn_coords {t₁ t₂ δ₀ : ℝ} (ht : t₁ < t₂) (hδ₀ : 0 < δ₀) {Θ₁ μ₁ Θ₂ μ₂ : ℝ → ℝ}
    (hΘ₁ : ContDiffOn ℝ ∞ Θ₁ (Icc (t₁ - δ₀) t₁)) (hμ₁ : ContDiffOn ℝ ∞ μ₁ (Icc (t₁ - δ₀) t₁))
    (hΘ₂ : ContDiffOn ℝ ∞ Θ₂ (Icc t₂ (t₂ + δ₀))) (hμ₂ : ContDiffOn ℝ ∞ μ₂ (Icc t₂ (t₂ + δ₀)))
    (hd₁ : ∀ t ∈ Ioo (t₁ - δ₀) t₁, 0 < deriv Θ₁ t) (hd₂ : ∀ t ∈ Ioo t₂ (t₂ + δ₀), 0 < deriv Θ₂ t)
    (hlt : Θ₁ t₁ < Θ₂ t₂) (h₁ : μ₁ t₁ = 0) (h₂ : μ₂ t₂ = 0)
    (ha₁ : StrictAntiOn μ₁ (Icc (t₁ - δ₀) t₁)) (ha₂ : StrictMonoOn μ₂ (Icc t₂ (t₂ + δ₀)))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧ δ < δ₀ ∧ ∃ θ μ : ℝ → ℝ,
      (∀ t ∈ Icc (t₁ - δ) (t₂ + δ), ContDiffAt ℝ ∞ θ t ∧ ContDiffAt ℝ ∞ μ t) ∧
      (∀ t ∈ Icc (t₁ - δ) (t₁ - δ'), θ t = Θ₁ t ∧ μ t = μ₁ t) ∧
      (∀ t ∈ Icc (t₂ + δ') (t₂ + δ), θ t = Θ₂ t ∧ μ t = μ₂ t) ∧
      (∀ t ∈ Ioo (t₁ - δ) (t₂ + δ), 0 < deriv θ t) ∧
      StrictMonoOn θ (Icc (t₁ - δ) (t₂ + δ)) ∧
      (∀ t ∈ Icc (t₁ - δ) (t₂ + δ), 0 < μ t ∧ μ t ≤ η) ∧
      (∀ t ∈ Icc (t₁ - δ) (t₂ + δ), Θ₁ t₁ - η ≤ θ t ∧ θ t ≤ Θ₂ t₂ + η) ∧
      ∀ t ∈ Ioo (t₁ - δ') (t₂ + δ'),
        (∀ s ∈ Icc (t₁ - δ₀) t₁, θ t = Θ₁ s → μ t ≠ μ₁ s) ∧
        ∀ s ∈ Icc t₂ (t₂ + δ₀), θ t = Θ₂ s → μ t ≠ μ₂ s := by
  have ht₁ : t₁ ∈ Icc (t₁ - δ₀) t₁ := ⟨by linarith, le_rfl⟩
  have ht₂ : t₂ ∈ Icc t₂ (t₂ + δ₀) := ⟨le_rfl, by linarith⟩
  have hp₁ : ∀ t ∈ Ico (t₁ - δ₀) t₁, 0 < μ₁ t := fun t h => by
    have := ha₁ ⟨h.1, h.2.le⟩ ht₁ h.2
    rwa [h₁] at this
  have hp₂ : ∀ t ∈ Ioc t₂ (t₂ + δ₀), 0 < μ₂ t := fun t h => by
    have := ha₂ ht₂ ⟨h.1.le, h.2⟩ h.1
    rwa [h₂] at this
  have hη2 : 0 < η / 2 := by positivity
  -- monotonicity of the given first coordinates
  have hm₁ : StrictMonoOn Θ₁ (Icc (t₁ - δ₀) t₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hΘ₁.continuousOn (by rwa [interior_Icc])
  have hm₂ : StrictMonoOn Θ₂ (Icc t₂ (t₂ + δ₀)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hΘ₂.continuousOn (by rwa [interior_Icc])
  -- the size of the window
  obtain ⟨r₁, hr₁, hc₁⟩ := exists_pos_forall_abs_lt_right (hμ₁.continuousOn t₁ ht₁) hη2
  obtain ⟨r₂, hr₂, hc₂⟩ := exists_pos_forall_abs_lt_right (hΘ₁.continuousOn t₁ ht₁) hη
  obtain ⟨r₃, hr₃, hc₃⟩ := exists_pos_forall_abs_lt_left (hμ₂.continuousOn t₂ ht₂) hη2
  obtain ⟨r₄, hr₄, hc₄⟩ := exists_pos_forall_abs_lt_left (hΘ₂.continuousOn t₂ ht₂) hη
  obtain ⟨ε, hε0, hεδ, hεr₁, hεr₂, hεr₃, hεr₄⟩ : ∃ ε : ℝ, 0 < ε ∧ 7 * ε ≤ δ₀ ∧ 7 * ε ≤ r₁ ∧
      7 * ε ≤ r₂ ∧ 7 * ε ≤ r₃ ∧ 7 * ε ≤ r₄ := by
    refine ⟨min δ₀ (min (min r₁ r₂) (min r₃ r₄)) / 7,
      div_pos (lt_min hδ₀ (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄))) (by norm_num), ?_, ?_, ?_,
      ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ (by norm_num : (7 : ℝ) ≠ 0)]
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear hr₁ hr₂ hr₃ hr₄
  -- the affine middle part
  obtain ⟨L, hLs, β, hβ0, hLd, hL₁, hL₂⟩ : ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ ∃ β : ℝ, 0 < β ∧
      (∀ t, HasDerivAt L β t) ∧ (∀ t, t₁ - 6 * ε ≤ t → Θ₁ t₁ < L t) ∧
      ∀ t, t ≤ t₂ + 6 * ε → L t < Θ₂ t₂ := by
    have hΔ0 : 0 < Θ₂ t₂ - Θ₁ t₁ := sub_pos.2 hlt
    have hden : 0 < t₂ - t₁ + 12 * ε := by linarith
    set β : ℝ := (Θ₂ t₂ - Θ₁ t₁) / 3 / (t₂ - t₁ + 12 * ε) with hβ
    have hβ0 : 0 < β := div_pos (by linarith) hden
    have hβden : β * (t₂ - t₁ + 12 * ε) = (Θ₂ t₂ - Θ₁ t₁) / 3 := by rw [hβ]; field_simp
    refine ⟨fun t => Θ₁ t₁ + (Θ₂ t₂ - Θ₁ t₁) / 3 + β * (t - (t₁ - 6 * ε)), by fun_prop, β, hβ0,
      fun t => ?_, fun t h => ?_, fun t h => ?_⟩
    · have := ((hasDerivAt_id t).sub_const (t₁ - 6 * ε)).const_mul β
      simpa using this.const_add (Θ₁ t₁ + (Θ₂ t₂ - Θ₁ t₁) / 3)
    · have : 0 ≤ β * (t - (t₁ - 6 * ε)) := mul_nonneg hβ0.le (by linarith)
      simp only; linarith
    · have : β * (t - (t₁ - 6 * ε)) ≤ β * (t₂ - t₁ + 12 * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ0.le
      rw [hβden] at this
      simp only; linarith
  -- smoothness of the given pieces inside their intervals
  have hs₁ : ∀ t ∈ Ioo (t₁ - δ₀) t₁, ContDiffAt ℝ ∞ Θ₁ t ∧ ContDiffAt ℝ ∞ μ₁ t := fun t h =>
    ⟨hΘ₁.contDiffAt (Icc_mem_nhds h.1 h.2), hμ₁.contDiffAt (Icc_mem_nhds h.1 h.2)⟩
  have hs₂ : ∀ t ∈ Ioo t₂ (t₂ + δ₀), ContDiffAt ℝ ∞ Θ₂ t ∧ ContDiffAt ℝ ∞ μ₂ t := fun t h =>
    ⟨hΘ₂.contDiffAt (Icc_mem_nhds h.1 h.2), hμ₂.contDiffAt (Icc_mem_nhds h.1 h.2)⟩
  set c : ℝ := η / 2 with hc
  -- the given second coordinates are below `c` near their ends
  have hμ₁c : ∀ t ∈ Icc (t₁ - 6 * ε) t₁, μ₁ t ≤ c := fun t h => by
    have := hc₁ t ⟨by linarith [h.1], h.2⟩ (by linarith [h.1])
    rw [h₁, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hμ₂c : ∀ t ∈ Icc t₂ (t₂ + 6 * ε), μ₂ t ≤ c := fun t h => by
    have := hc₃ t ⟨h.1, by linarith [h.2]⟩ (by linarith [h.2])
    rw [h₂, sub_zero] at this
    exact (le_abs_self _).trans this.le
  clear hc₁ hc₃
  set θ : ℝ → ℝ := blend t₁ t₂ ε Θ₁ L Θ₂ with hθ
  set μ : ℝ → ℝ := blend t₁ t₂ ε μ₁ (fun _ => c) μ₂ with hμ
  have hsm : ∀ t ∈ Icc (t₁ - 6 * ε) (t₂ + 6 * ε), ContDiffAt ℝ ∞ θ t ∧ ContDiffAt ℝ ∞ μ t :=
    fun t h => ⟨contDiffAt_blend ht hε0 hLs
        (fun h' => (hs₁ t ⟨by linarith [h.1], by linarith⟩).1)
        (fun h' => (hs₂ t ⟨by linarith, by linarith [h.2]⟩).1),
      contDiffAt_blend ht hε0 contDiff_const
        (fun h' => (hs₁ t ⟨by linarith [h.1], by linarith⟩).2)
        (fun h' => (hs₂ t ⟨by linarith, by linarith [h.2]⟩).2)⟩
  have hder : ∀ t ∈ Ioo (t₁ - 6 * ε) (t₂ + 6 * ε), 0 < deriv θ t := fun t h =>
    deriv_blend_pos ht hε0 hβ0 hLd
      (fun h' => by
        have hI : t ∈ Ioo (t₁ - δ₀) t₁ := ⟨by linarith [h.1], by linarith⟩
        exact ⟨(hs₁ t hI).1.differentiableAt (by simp), hd₁ t hI,
          (hm₁.monotoneOn ⟨hI.1.le, hI.2.le⟩ ht₁ hI.2.le).trans (hL₁ t h.1.le).le⟩)
      (fun h' => by
        have hI : t ∈ Ioo t₂ (t₂ + δ₀) := ⟨by linarith, by linarith [h.2]⟩
        exact ⟨(hs₂ t hI).1.differentiableAt (by simp), hd₂ t hI,
          (hL₂ t h.2.le).le.trans (hm₂.monotoneOn ht₂ ⟨hI.1.le, hI.2.le⟩ hI.1.le)⟩)
  have hmono : StrictMonoOn θ (Icc (t₁ - 6 * ε) (t₂ + 6 * ε)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t h => (hsm t h).1.continuousAt.continuousWithinAt) (by rwa [interior_Icc])
  have hleft : ∀ t ∈ Icc (t₁ - 6 * ε) (t₁ - 5 * ε), θ t = Θ₁ t ∧ μ t = μ₁ t := fun t h =>
    ⟨blend_left hε0 h.2, blend_left hε0 h.2⟩
  have hright : ∀ t ∈ Icc (t₂ + 5 * ε) (t₂ + 6 * ε), θ t = Θ₂ t ∧ μ t = μ₂ t := fun t h =>
    ⟨blend_right ht hε0 h.1, blend_right ht hε0 h.1⟩
  have hJl : t₁ - 6 * ε ∈ Icc (t₁ - 6 * ε) (t₂ + 6 * ε) := ⟨le_rfl, by linarith⟩
  have hJr : t₂ + 6 * ε ∈ Icc (t₁ - 6 * ε) (t₂ + 6 * ε) := ⟨by linarith, le_rfl⟩
  refine ⟨6 * ε, 5 * ε, by linarith, by linarith, by linarith, θ, μ, hsm, hleft, hright, hder,
    hmono, fun t htt => ⟨?_, ?_⟩, fun t htt => ⟨?_, ?_⟩,
    fun t htt => ⟨fun s hs hθs hμs => ?_, fun s hs hθs hμs => ?_⟩⟩
  · exact blend_pos hε0 (fun h => hp₁ t ⟨by linarith [htt.1], by linarith⟩) hη2
      fun h => hp₂ t ⟨by linarith, by linarith [htt.2]⟩
  · exact blend_le hε0 (fun h => (hμ₁c t ⟨htt.1, by linarith⟩).trans (by rw [hc]; linarith))
      (by rw [hc]; linarith)
      fun h => (hμ₂c t ⟨by linarith, htt.2⟩).trans (by rw [hc]; linarith)
  · have h1 := hmono.monotoneOn hJl htt htt.1
    rw [(hleft _ ⟨le_rfl, by linarith⟩).1] at h1
    have h2 := hc₂ (t₁ - 6 * ε) ⟨by linarith, by linarith⟩ (by linarith)
    rw [abs_lt] at h2
    linarith [h2.1]
  · have h1 := hmono.monotoneOn htt hJr htt.2
    rw [(hright _ ⟨by linarith, le_rfl⟩).1] at h1
    have h2 := hc₄ (t₂ + 6 * ε) ⟨by linarith, by linarith⟩ (by linarith)
    rw [abs_lt] at h2
    linarith [h2.2]
  · -- the new curve does not meet the first piece
    have htJ : t ∈ Icc (t₁ - 6 * ε) (t₂ + 6 * ε) := ⟨by linarith [htt.1], by linarith [htt.2]⟩
    have hs₁' : Θ₁ s ≤ Θ₁ t₁ := hm₁.monotoneOn hs ht₁ hs.2
    rcases lt_or_ge t (t₁ - 3 * ε) with h | h
    · have hI : t ∈ Icc (t₁ - δ₀) t₁ := ⟨by linarith [htt.1], by linarith⟩
      have hχ : 0 < step (t₁ - 5 * ε) (t₁ - 4 * ε) t := step_pos (by linarith) htt.1
      have hLt : Θ₁ t < L t := (hm₁.monotoneOn hI ht₁ hI.2).trans_lt (hL₁ t (by linarith [htt.1]))
      have hθt : Θ₁ t < θ t := by
        rw [hθ, blend_of_lt hε0 (by linarith)]
        exact lt_lerp hχ hLt
      have hμt : μ₁ t ≤ μ t := by
        rw [hμ, blend_of_lt hε0 (by linarith)]
        exact le_lerp hχ.le (hμ₁c t ⟨by linarith [htt.1], hI.2⟩)
      rcases le_or_gt s t with hst | hst
      · exact absurd hθs ((hm₁.monotoneOn hs hI hst).trans_lt hθt).ne'
      · exact absurd hμs ((ha₁ hI hs hst).trans_le hμt).ne'
    · have h1 := hmono.monotoneOn (show t₁ - 3 * ε ∈ Icc (t₁ - 6 * ε) (t₂ + 6 * ε) from
        ⟨by linarith, by linarith⟩) htJ h
      rw [hθ, blend_mid hε0 (by linarith) (by linarith), ← hθ] at h1
      exact absurd hθs ((hs₁'.trans_lt (hL₁ (t₁ - 3 * ε) (by linarith))).trans_le h1).ne'
  · -- the new curve does not meet the second piece
    have htJ : t ∈ Icc (t₁ - 6 * ε) (t₂ + 6 * ε) := ⟨by linarith [htt.1], by linarith [htt.2]⟩
    have hs₂' : Θ₂ t₂ ≤ Θ₂ s := hm₂.monotoneOn ht₂ hs hs.1
    rcases lt_or_ge (t₂ + 3 * ε) t with h | h
    · have hI : t ∈ Icc t₂ (t₂ + δ₀) := ⟨by linarith, by linarith [htt.2]⟩
      have hχ : step (t₂ + 4 * ε) (t₂ + 5 * ε) t < 1 := step_lt_one (by linarith) htt.2
      have hLt : L t < Θ₂ t := (hL₂ t (by linarith [htt.2])).trans_le (hm₂.monotoneOn ht₂ hI hI.1)
      have hθt : θ t < Θ₂ t := by
        rw [hθ, blend_of_gt hε0 (by linarith)]
        exact lerp_lt hχ hLt
      have hμt : μ₂ t ≤ μ t := by
        rw [hμ, blend_of_gt hε0 (by linarith)]
        exact le_lerp' (step_le_one _ _ t) (hμ₂c t ⟨hI.1, by linarith [htt.2]⟩)
      rcases le_or_gt t s with hst | hst
      · exact absurd hθs (hθt.trans_le (hm₂.monotoneOn hI hs hst)).ne
      · exact absurd hμs ((ha₂ hs hI hst).trans_le hμt).ne'
    · have h1 := hmono.monotoneOn htJ (show t₂ + 3 * ε ∈ Icc (t₁ - 6 * ε) (t₂ + 6 * ε) from
        ⟨by linarith, by linarith⟩) h
      rw [hθ, blend_mid (t := t₂ + 3 * ε) hε0 (by linarith) (by linarith), ← hθ] at h1
      exact absurd hθs (h1.trans_lt ((hL₂ (t₂ + 3 * ε) (by linarith)).trans_le hs₂')).ne

end Surface.UTurnArc
