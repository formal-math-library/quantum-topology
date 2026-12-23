import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Replacing a stretch of a periodic curve

A periodic family of curves is changed on a short window round one parameter by a family that
agrees with it towards the two rims of the window. The profile of a finger is a bump that rises
strictly and falls strictly.

## Main definitions

* `Canon.replaceWindow`: the changed family.
* `Canon.fingerBump`: the profile of a finger.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- The signed distance from `c` modulo one. -/
def windowOffset (c t : ℝ) : ℝ := t - c - round (t - c)

lemma windowOffset_add_int (c t : ℝ) (k : ℤ) : windowOffset c (t + k) = windowOffset c t := by
  rw [windowOffset, windowOffset, show t + k - c = t - c + k by ring, round_add_intCast]
  push_cast
  ring

lemma windowOffset_eq {c t : ℝ} {m : ℤ} (h : |t - c - m| < 1 / 2) :
    windowOffset c t = t - c - m := by
  have hr : round (t - c) = m := by
    rw [round_eq_iff]
    obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    exact ⟨by linarith, by linarith⟩
  rw [windowOffset, hr]

lemma continuous_abs_windowOffset (c : ℝ) : Continuous fun t => |windowOffset c t| := by
  have : Continuous fun t : ℝ => ‖((t - c : ℝ) : UnitAddCircle)‖ :=
    continuous_norm.comp ((AddCircle.continuous_mk' _).comp (continuous_id.sub continuous_const))
  exact this.congr fun t => UnitAddCircle.norm_eq

variable {X : Type*}

/-- The family `f` changed within distance `|r|` of `c` modulo one to `g`, read with `c` at zero and
`c + r` at one. -/
def replaceWindow (f g : ℝ × ℝ → X) (c r : ℝ) (p : ℝ × ℝ) : X :=
  if |windowOffset c p.2| < |r| then g (p.1, windowOffset c p.2 / r) else f p

variable {f g : ℝ × ℝ → X} {c r : ℝ}

lemma replaceWindow_periodic (hf : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) :
    replaceWindow f g c r (s, t + 1) = replaceWindow f g c r (s, t) := by
  have h : windowOffset c (t + 1) = windowOffset c t := by
    simpa using windowOffset_add_int c t 1
  simp [replaceWindow, h, hf]

/-- Outside the window nothing is changed. -/
lemma replaceWindow_of_le {p : ℝ × ℝ} (h : |r| ≤ |windowOffset c p.2|) :
    replaceWindow f g c r p = f p :=
  if_neg h.not_gt

/-- In the window the replacing family is read. -/
lemma replaceWindow_of_lt {s y : ℝ} {m : ℤ} (hr : r ≠ 0) (hr' : |r| ≤ 1 / 2) (hy : |y| < 1) :
    replaceWindow f g c r (s, c + r * y + m) = g (s, y) := by
  have hlt : |r * y| < |r| := by
    rw [abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.2 hr) hy
  have h : windowOffset c (c + r * y + m) = r * y := by
    rw [windowOffset_eq (m := m) (by
      rw [show c + r * y + m - c - m = r * y by ring]
      exact hlt.trans_le hr')]
    ring
  simp only [replaceWindow, h, hlt, if_true, mul_div_cancel_left₀ y hr]

/-- A parameter is in the window or leaves the family unchanged. -/
lemma replaceWindow_cases (hr : r ≠ 0) (t : ℝ) :
    (∃ (y : ℝ) (m : ℤ), |y| < 1 ∧ t = c + r * y + m) ∨
      ∀ s, replaceWindow f g c r (s, t) = f (s, t) := by
  rcases lt_or_ge |windowOffset c t| |r| with h | h
  · refine .inl ⟨windowOffset c t / r, round (t - c), ?_, ?_⟩
    · rw [abs_div]
      exact (div_lt_one (abs_pos.2 hr)).2 h
    · rw [mul_div_cancel₀ _ hr, windowOffset]
      ring
  · exact .inr fun s => replaceWindow_of_le h

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- The changed family is smooth when the replacing one agrees with the given one on the outer
quarters of the window. -/
theorem contMDiff_replaceWindow (hr : r ≠ 0) (hr' : |r| ≤ 1 / 4)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hg : ∀ s, ∀ y : ℝ, |y| < 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, y))
    (hfg : ∀ s y : ℝ, ∀ m : ℤ, 3 / 4 ≤ |y| → |y| < 1 → g (s, y) = f (s, c + r * y + m)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (replaceWindow f g c r) := by
  rintro ⟨s₀, t₀⟩
  have hcont : Continuous fun p : ℝ × ℝ => |windowOffset c p.2| :=
    (continuous_abs_windowOffset c).comp continuous_snd
  by_cases h : |windowOffset c t₀| < |r|
  · set m := round (t₀ - c) with hm
    set ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (p.2 - c - m) / r) with hψ
    have hy : |(t₀ - c - m) / r| < 1 := by
      rw [abs_div]
      exact (div_lt_one (abs_pos.2 hr)).2 h
    have hev : replaceWindow f g c r =ᶠ[𝓝 (s₀, t₀)] g ∘ ψ := by
      have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, t₀), |p.2 - c - m| < |r| :=
        ((continuous_snd.sub continuous_const).sub
          continuous_const).abs.continuousAt.eventually_lt_const h
      filter_upwards [h₁] with p hp
      have he := windowOffset_eq (c := c) (t := p.2) (m := m) (by linarith)
      simp [replaceWindow, he, hp, hψ]
    have hψs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ (s₀, t₀) :=
      (contDiff_fst.prodMk (((contDiff_snd.sub contDiff_const).sub
        contDiff_const).div_const r)).contMDiff.contMDiffAt
    exact ((hg s₀ _ hy).comp (s₀, t₀) hψs).congr_of_eventuallyEq hev
  · refine hf.contMDiffAt.congr_of_eventuallyEq ?_
    have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, t₀), 3 / 4 * |r| < |windowOffset c p.2| :=
      hcont.continuousAt.eventually_const_lt (by
        have := abs_pos.2 hr
        show 3 / 4 * |r| < |windowOffset c t₀|
        linarith [not_lt.1 h])
    filter_upwards [h₁] with p hp
    rcases lt_or_ge |windowOffset c p.2| |r| with hlt | hge
    · simp only [replaceWindow, if_pos hlt]
      rw [hfg p.1 _ (round (p.2 - c)) ?_ ?_]
      · rw [mul_div_cancel₀ _ hr, windowOffset]
        congr 1
        ext1
        · rfl
        · show c + (p.2 - c - round (p.2 - c)) + round (p.2 - c) = p.2
          ring
      · rw [abs_div, le_div_iff₀ (abs_pos.2 hr)]
        exact hp.le
      · rw [abs_div]
        exact (div_lt_one (abs_pos.2 hr)).2 hlt
    · exact replaceWindow_of_le hge

end Smooth

/-- The profile of a finger: zero off the middle half of the window, one at the middle. -/
def fingerBump (y : ℝ) : ℝ := smoothTransition (1 - 4 * y ^ 2)

/-- The parameter at which the profile is one half. -/
def fingerEdge : ℝ := Real.sqrt (1 / 8)

lemma fingerEdge_pos : 0 < fingerEdge := Real.sqrt_pos.2 (by norm_num)

lemma fingerEdge_sq : fingerEdge ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)

lemma fingerEdge_lt : fingerEdge < 1 / 2 := by
  nlinarith [fingerEdge_sq, fingerEdge_pos]

lemma contDiff_fingerBump : ContDiff ℝ ∞ fingerBump :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma fingerBump_nonneg (y : ℝ) : 0 ≤ fingerBump y := smoothTransition.nonneg _

lemma fingerBump_le_one (y : ℝ) : fingerBump y ≤ 1 := smoothTransition.le_one _

lemma fingerBump_eq_zero {y : ℝ} (h : 1 / 2 ≤ |y|) : fingerBump y = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs y, abs_nonneg y])

/-- The profile is one half exactly at the two edges. -/
lemma fingerBump_eq_half_iff {y : ℝ} :
    fingerBump y = 1 / 2 ↔ y = fingerEdge ∨ y = -fingerEdge := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, fingerEdge_sq]
  constructor
  · intro h
    have hnn : 0 ≤ 1 - 4 * y ^ 2 := by
      by_contra hneg
      rw [fingerBump, smoothTransition.zero_of_nonpos (not_le.1 hneg).le] at h
      norm_num at h
    have := smoothTransition_strictMonoOn.injOn ⟨hnn, by nlinarith⟩
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (h.trans smoothTransition_half.symm)
    linarith
  · intro h
    rw [fingerBump, h, show (1 : ℝ) - 4 * (1 / 8) = 1 / 2 by norm_num, smoothTransition_half]

/-- Where the profile is one half it is not stationary: it rises at the first edge and falls at
the second. -/
lemma deriv_fingerBump_ne_zero {y : ℝ} (hy : y ≠ 0) (hy' : |y| < 1 / 2) :
    deriv fingerBump y ≠ 0 := by
  have hd : HasDerivAt fingerBump
      (deriv smoothTransition (1 - 4 * y ^ 2) * (-(4 * (2 * y)))) y := by
    have h₁ : HasDerivAt (fun z : ℝ => 1 - 4 * z ^ 2) (-(4 * (2 * y))) y := by
      simpa using ((hasDerivAt_pow 2 y).const_mul 4).const_sub 1
    exact ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp y h₁
  rw [hd.deriv]
  refine mul_ne_zero (deriv_smoothTransition_pos ?_ ?_).ne' (by simpa using hy)
  · nlinarith [sq_abs y, abs_nonneg y]
  · have : 0 < y ^ 2 := by positivity
    linarith

/-- The sign of the slope of the profile at an edge. -/
lemma deriv_fingerBump_sign {y : ℝ} (hy' : |y| < 1 / 2) :
    (y < 0 → 0 < deriv fingerBump y) ∧ (0 < y → deriv fingerBump y < 0) := by
  have h₁ : HasDerivAt (fun z : ℝ => 1 - 4 * z ^ 2) (-(4 * (2 * y))) y := by
    simpa using ((hasDerivAt_pow 2 y).const_mul 4).const_sub 1
  have hd : HasDerivAt fingerBump
      (deriv smoothTransition (1 - 4 * y ^ 2) * (-(4 * (2 * y)))) y :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp y h₁
  constructor <;> intro hy <;> rw [hd.deriv]
  · refine mul_pos (deriv_smoothTransition_pos ?_ ?_) (by linarith) <;>
      nlinarith [sq_abs y, abs_nonneg y]
  · refine mul_neg_of_pos_of_neg (deriv_smoothTransition_pos ?_ ?_) (by linarith) <;>
      nlinarith [sq_abs y, abs_nonneg y]

end Canon
