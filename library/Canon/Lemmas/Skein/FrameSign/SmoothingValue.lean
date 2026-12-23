/-
The frames of a band of a smoothing of a crossing.
-/
import Canon.Lemmas.Skein.FrameSign.CutEnds
import Canon.Lemmas.Skein.FrameSign.PlanarStrip
import Canon.Lemmas.Skein.FrameSign.FlipTable

/-!
# The frames of a band of a smoothing

Each band of a smoothing of a standard crossing is the strip
`Skein.KauffmanSphere.smoothingStrip (axis d) (axis d')` of the horizontal plane of `ℝ³`, which
enters the box of the crossing along the axis `d`, turns a rounded corner and leaves the box
along a neighbouring axis `d'`.  Seen through a smooth chart of a parallelized manifold, such a
band lies face up and its direction of travel stays in an open half-plane, so that its frames
along its core are the frames, in the chart, of the horizontal unit vectors at a continuous
angle `α` and at `α + π / 2`.  The angle `α` is `d + 2` quarter turns where the strip enters
the box, and it has changed by one quarter turn, to the right if `d' = d + 1` and to the left
if `d' = d + 3`, where the strip leaves it (`Skein.FrameSign.exists_angle_smoothingStrip`).

The strip lies face up because it is immersed and lies face up at its beginning
(`Skein.FrameSign.smoothingStrip_det_pos`), and its direction of travel has a positive scalar
product with the difference of its two axes (`Skein.FrameSign.smoothingStrip_travel`).
-/

open scoped Manifold ContDiff Topology
open Matrix Set Real

noncomputable section

namespace Skein.FrameSign

open KauffmanSphere

/-- A coordinate of the derivative of a map to `ℝ³` whose corresponding coordinate vanishes
identically is zero. -/
theorem fderiv_apply_eq_zero_of_forall {F : ℝ × ℝ → E3} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F q) {k : Fin 3} (h : ∀ p, F p k = 0) (w : ℝ × ℝ) :
    fderiv ℝ F q w k = 0 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hF.hasFDerivAt
  have h2 : (EuclideanSpace.proj (𝕜 := ℝ) k : E3 → ℝ) ∘ F = fun _ => (0 : ℝ) := by
    funext p
    exact h p
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_const (0 : ℝ) q)
  exact congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D w) h3

/-- The derivative of a map of the plane to `ℝ³` which is affine near a point. -/
theorem fderiv_of_eventuallyEq_affine {F : ℝ × ℝ → E3} {q₀ : ℝ × ℝ} {p₀ e₁ e₂ : E3} {c k : ℝ}
    (h : ∀ᶠ q in 𝓝 q₀, F q = p₀ + (c * (q.1 - q₀.1)) • e₁ + (k * (q.2 - q₀.2)) • e₂)
    (w : ℝ × ℝ) : fderiv ℝ F q₀ w = (c * w.1) • e₁ + (k * w.2) • e₂ := by
  have hS : HasFDerivAt (fun q : ℝ × ℝ => p₀ + (c * (q.1 - q₀.1)) • e₁ +
      (k * (q.2 - q₀.2)) • e₂)
      ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₁ +
        (k • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂) q₀ := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => c * (q.1 - q₀.1))
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ) q₀ :=
      (hasFDerivAt_fst.sub_const _).const_mul c
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => k * (q.2 - q₀.2))
        (k • ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ :=
      (hasFDerivAt_snd.sub_const _).const_mul k
    exact ((h1.smul_const e₁).const_add p₀).add (h2.smul_const e₂)
  have h3 : F =ᶠ[𝓝 q₀] fun q : ℝ × ℝ => p₀ + (c * (q.1 - q₀.1)) • e₁ +
      (k * (q.2 - q₀.2)) • e₂ := h
  rw [h3.fderiv_eq, hS.fderiv]
  simp

/-- The two derivatives of an immersion of the plane in the horizontal plane of `ℝ³` are
independent. -/
theorem det_ne_zero_of_injective {L : ℝ × ℝ →L[ℝ] E3} (hL : Function.Injective L)
    (h1 : L (1, 0) 2 = 0) (h2 : L (0, 1) 2 = 0) :
    L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0 ≠ 0 := by
  intro h
  have hz : ∀ x y : ℝ, L (x, y) = x • L (1, 0) + y • L (0, 1) := by
    intro x y
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have e1 : L (L (0, 1) 1, -L (1, 0) 1) = 0 := by
    rw [hz]
    ext i
    fin_cases i
    · simp
      linarith
    · simp
      ring
    · simp [h1, h2]
  have e2 : L (L (0, 1) 0, -L (1, 0) 0) = 0 := by
    rw [hz]
    ext i
    fin_cases i
    · simp
      ring
    · simp
      linarith
    · simp [h1, h2]
  have e3 := hL (e1.trans (map_zero L).symm)
  have e4 := hL (e2.trans (map_zero L).symm)
  have a0 : L (1, 0) 0 = 0 := by simpa using congrArg Prod.snd e4
  have a1 : L (1, 0) 1 = 0 := by simpa using congrArg Prod.snd e3
  have e5 : L (1, 0) = 0 := by
    ext i
    fin_cases i
    · exact a0
    · exact a1
    · exact h1
  have e6 := hL (e5.trans (map_zero L).symm)
  exact one_ne_zero (congrArg Prod.fst e6)

/-! ### The strip of a smoothing along its core -/

/-- The turning function of the strips of the smoothings is smooth. -/
theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep := by
  unfold turnStep
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

/-- The turning function of the strips of the smoothings is monotone. -/
theorem monotone_turnStep : Monotone turnStep := fun a b h => by
  have := Real.smoothTransition.monotone (show (a + 1) / 2 ≤ (b + 1) / 2 by linarith)
  simp only [turnStep]
  linarith

/-- The axis after an axis of the plane is the axis turned by a quarter turn. -/
theorem axis_add_one (d : Fin 4) : axis (d + 1) = (-(axis d).2, (axis d).1) := by
  fin_cases d <;> simp [axis]

/-- The axis before an axis of the plane is the axis turned back by a quarter turn. -/
theorem axis_add_three (d : Fin 4) : axis (d + 3) = ((axis d).2, -(axis d).1) := by
  fin_cases d <;> simp [axis]

/-- The strip of a smoothing is differentiable. -/
theorem differentiableAt_smoothingStrip (v v' : ℝ × ℝ) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (smoothingStrip v v') q :=
  ((contDiff_smoothingStrip v v').differentiable (by simp)).differentiableAt

/-- The derivatives of the strip of a smoothing are horizontal. -/
theorem fderiv_smoothingStrip_apply_two (v v' : ℝ × ℝ) (q w : ℝ × ℝ) :
    fderiv ℝ (smoothingStrip v v') q w 2 = 0 :=
  fderiv_apply_eq_zero_of_forall (differentiableAt_smoothingStrip v v' q)
    (smoothingStrip_apply_two v v') w

/-- The core of the strip of a smoothing which turns from the axis `d` to a neighbouring axis
`d'`, measured along the difference of the two axes. -/
theorem smoothingStrip_core_sub {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    smoothingStrip (axis d) (axis d') (T, 0) 0 * ((axis d').1 - (axis d).1) +
      smoothingStrip (axis d) (axis d') (T, 0) 1 * ((axis d').2 - (axis d).2) =
        T + turnStep T * (1 / 4) := by
  rcases hd with rfl | rfl <;> fin_cases d <;> simp [smoothingStrip, axis] <;> ring

/-- The core of the strip of a smoothing travels forwards along the difference of its two
axes. -/
theorem smoothingStrip_travel {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    0 < fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0) 0 *
        ((axis d').1 - (axis d).1) +
      fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0) 1 *
        ((axis d').2 - (axis d).2) := by
  have hγ : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) T :=
    (hasDerivAt_id T).prodMk (hasDerivAt_const T 0)
  have hc : HasDerivAt (fun s : ℝ => smoothingStrip (axis d) (axis d') (s, 0))
      (fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0)) T :=
    HasFDerivAt.comp_hasDerivAt (l := smoothingStrip (axis d) (axis d')) T
      (differentiableAt_smoothingStrip _ _ _).hasFDerivAt hγ
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt T hc
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt T hc
  have h2 := (h0.mul_const ((axis d').1 - (axis d).1)).add
    (h1.mul_const ((axis d').2 - (axis d).2))
  have hturn : HasDerivAt turnStep (deriv turnStep T) T :=
    ((contDiff_turnStep.differentiable (by simp)).differentiableAt).hasDerivAt
  have h3 : HasDerivAt (fun s : ℝ => s + turnStep s * (1 / 4))
      (1 + deriv turnStep T * (1 / 4)) T := (hasDerivAt_id T).add (hturn.mul_const _)
  have h4 : (fun s : ℝ => s + turnStep s * (1 / 4)) = fun s : ℝ =>
      smoothingStrip (axis d) (axis d') (s, 0) 0 * ((axis d').1 - (axis d).1) +
        smoothingStrip (axis d) (axis d') (s, 0) 1 * ((axis d').2 - (axis d).2) := by
    funext s
    exact (smoothingStrip_core_sub hd s).symm
  rw [h4] at h3
  have h5 := h2.unique h3
  have h6 : 0 ≤ deriv turnStep T := monotone_turnStep.deriv_nonneg
  change 0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      (fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0)) * ((axis d').1 - (axis d).1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
      (fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0)) * ((axis d').2 - (axis d).2)
  rw [h5]
  linarith

/-- Before it turns, the strip of a smoothing is the flat strip along its first axis, run
through inwards: its derivative. -/
theorem fderiv_smoothingStrip_of_lt {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) {T : ℝ}
    (hT : T < -(3 / 2)) (w : ℝ × ℝ) :
    fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) w =
      w.1 • planeDir (((d : ℕ) : ℝ) * (π / 2) + π) +
        (w.2 / 4) • planeDir (((d : ℕ) : ℝ) * (π / 2) + π + π / 2) := by
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (T, 0), q.1 < -(3 / 2) ∧ |q.2| < 1 := by
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => q.1) (T, 0) := by fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (T, 0) := by fun_prop
    exact (hc1.eventually_lt continuousAt_const hT).and
      (hc2.eventually_lt continuousAt_const (by simp))
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (T, 0), smoothingStrip (axis d) (axis d') q =
      (1 / 4 - T) • planeDir (((d : ℕ) : ℝ) * (π / 2)) +
        (-1 * (q.1 - (T, (0 : ℝ)).1)) • planeDir (((d : ℕ) : ℝ) * (π / 2)) +
        (-(1 / 4) * (q.2 - (T, (0 : ℝ)).2)) • planeDir (((d : ℕ) : ℝ) * (π / 2) + π / 2) := by
    filter_upwards [h1] with q hq
    rw [show q = (q.1, q.2) from rfl, smoothingStrip_of_le hd hq.1.le hq.2.le, flatEnd_axis]
    module
  have h3 : ((d : ℕ) : ℝ) * (π / 2) + π + π / 2 = ((d : ℕ) : ℝ) * (π / 2) + π / 2 + π := by ring
  rw [fderiv_of_eventuallyEq_affine h2, h3, planeDir_add_pi, planeDir_add_pi]
  module

/-- After it has turned, the strip of a smoothing is the flat strip along its second axis, run
through outwards: its derivative. -/
theorem fderiv_smoothingStrip_of_gt {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) {T : ℝ}
    (hT : 3 / 2 < T) (w : ℝ × ℝ) :
    fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) w =
      w.1 • planeDir (((d' : ℕ) : ℝ) * (π / 2)) +
        (w.2 / 4) • planeDir (((d' : ℕ) : ℝ) * (π / 2) + π / 2) := by
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (T, 0), 3 / 2 < q.1 ∧ |q.2| < 1 := by
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => q.1) (T, 0) := by fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (T, 0) := by fun_prop
    exact (continuousAt_const.eventually_lt hc1 hT).and
      (hc2.eventually_lt continuousAt_const (by simp))
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (T, 0), smoothingStrip (axis d) (axis d') q =
      (T + 1 / 4) • planeDir (((d' : ℕ) : ℝ) * (π / 2)) +
        (1 * (q.1 - (T, (0 : ℝ)).1)) • planeDir (((d' : ℕ) : ℝ) * (π / 2)) +
        (1 / 4 * (q.2 - (T, (0 : ℝ)).2)) • planeDir (((d' : ℕ) : ℝ) * (π / 2) + π / 2) := by
    filter_upwards [h1] with q hq
    rw [show q = (q.1, q.2) from rfl, smoothingStrip_of_ge hd hq.1.le hq.2.le, flatEnd_axis]
    module
  rw [fderiv_of_eventuallyEq_affine h2]
  module

/-- The strip of a smoothing lies face up along its core: its lengthwise and crosswise
derivatives form a positively oriented pair of horizontal vectors. -/
theorem smoothingStrip_det_pos {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    0 < fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0) 0 *
        fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (0, 1) 1 -
      fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0) 1 *
        fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (0, 1) 0 := by
  set f : ℝ → ℝ := fun T => fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0) 0 *
        fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (0, 1) 1 -
      fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (1, 0) 1 *
        fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (0, 1) 0 with hf
  have hcont : ∀ (w : ℝ × ℝ) (k : Fin 3), Continuous fun T : ℝ =>
      fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) w k := by
    intro w k
    have h1 : Continuous fun T : ℝ => fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) :=
      ((contDiff_smoothingStrip (axis d) (axis d')).continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (h1.clm_apply continuous_const)
  have hfc : Continuous f :=
    ((hcont _ _).mul (hcont _ _)).sub ((hcont _ _).mul (hcont _ _))
  have hne : ∀ T, f T ≠ 0 := fun T =>
    det_ne_zero_of_injective (injective_fderiv_smoothingStrip hd (by simp))
      (fderiv_smoothingStrip_apply_two _ _ _ _) (fderiv_smoothingStrip_apply_two _ _ _ _)
  have h0 : 0 < f (-2) := by
    have h1 := sin_sq_add_cos_sq (((d : ℕ) : ℝ) * (π / 2))
    simp only [hf, fderiv_smoothingStrip_of_lt hd (show (-2 : ℝ) < -(3 / 2) by norm_num),
      planeDir, cos_add_pi_div_two, sin_add_pi_div_two]
    simp
    nlinarith
  by_contra hneg
  have hle : f T ≤ 0 := not_lt.1 hneg
  have h1 := intermediate_value_uIcc (a := (-2 : ℝ)) (b := T) hfc.continuousOn
  obtain ⟨T', -, hT'⟩ := h1 (mem_uIcc.2 (Or.inr ⟨hle, h0.le⟩))
  exact hne T' hT'

/-! ### The frames of the band of a smoothing -/

/-- The derivative of a strip run through with a change of its lengthwise parameter. -/
theorem fderiv_comp_speedChange {σ : ℝ × ℝ → E3} (hσ : Differentiable ℝ σ) {θ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) (x t : ℝ) (w : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, t) w =
      fderiv ℝ σ (θ x, t) (deriv θ x * w.1, w.2) := by
  have hΘ : HasFDerivAt (fun q : ℝ × ℝ => (θ q.1, q.2))
      ((deriv θ x • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (x, t) :=
    ((hθ x).hasDerivAt.comp_hasFDerivAt (x, t) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h := ((hσ (θ x, t)).hasFDerivAt.comp (x, t) hΘ).fderiv
  have h1 : (fun q : ℝ × ℝ => σ (θ q.1, q.2)) = σ ∘ fun q : ℝ × ℝ => (θ q.1, q.2) := rfl
  rw [h1, h]
  simp

/-- The direction half way between the direction in which the strip of a smoothing enters the
box and the direction in which it leaves it, in terms of the two axes of the strip. -/
theorem cos_sin_bisector {d d' : Fin 4} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hv : axis d' = (ε * (axis d).2, -ε * (axis d).1)) :
    cos (((d : ℕ) : ℝ) * (π / 2) + π + ε * (π / 4)) = √2 / 2 * ((axis d').1 - (axis d).1) ∧
      sin (((d : ℕ) : ℝ) * (π / 2) + π + ε * (π / 4)) =
        √2 / 2 * ((axis d').2 - (axis d).2) := by
  have h1 : (axis d).1 = cos (((d : ℕ) : ℝ) * (π / 2)) := congrArg Prod.fst (axis_eq d)
  have h2 : (axis d).2 = sin (((d : ℕ) : ℝ) * (π / 2)) := congrArg Prod.snd (axis_eq d)
  have e : ((d : ℕ) : ℝ) * (π / 2) + π + ε * (π / 4) =
      ((d : ℕ) : ℝ) * (π / 2) + ε * (π / 4) + π := by ring
  rw [hv, h1, h2, e, cos_add_pi, sin_add_pi, cos_add, sin_add]
  rcases hε with rfl | rfl
  · rw [one_mul, cos_pi_div_four, sin_pi_div_four]
    constructor <;> ring
  · rw [neg_one_mul, cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four]
    constructor <;> ring

/-- The direction in which the strip of a smoothing leaves the box, with the angle counted from
the direction in which it enters. -/
theorem planeDir_exit {d d' : Fin 4} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hv : axis d' = (ε * (axis d).2, -ε * (axis d).1)) :
    planeDir (((d' : ℕ) : ℝ) * (π / 2)) = planeDir ((((d : ℕ) : ℝ) + 2 + ε) * (π / 2)) := by
  have h1 : (axis d).1 = cos (((d : ℕ) : ℝ) * (π / 2)) := congrArg Prod.fst (axis_eq d)
  have h2 : (axis d).2 = sin (((d : ℕ) : ℝ) * (π / 2)) := congrArg Prod.snd (axis_eq d)
  have h3 : cos (((d' : ℕ) : ℝ) * (π / 2)) = (axis d').1 := (congrArg Prod.fst (axis_eq d')).symm
  have h4 : sin (((d' : ℕ) : ℝ) * (π / 2)) = (axis d').2 := (congrArg Prod.snd (axis_eq d')).symm
  have e : (((d : ℕ) : ℝ) + 2 + ε) * (π / 2) =
      ((d : ℕ) : ℝ) * (π / 2) + ε * (π / 2) + π := by ring
  rw [planeDir, planeDir, h3, h4, hv, h1, h2, e, cos_add_pi, sin_add_pi, cos_add, sin_add]
  rcases hε with rfl | rfl
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M}

/-- The frames of the band of a smoothing, with the number `ε` of quarter turns to the left
made by the band. -/
theorem exists_angle_smoothingStrip_aux (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, E3) J ∞ φ) {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hv : axis d' = (ε * (axis d).2, -ε * (axis d).1)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ x, 0 < deriv θ x) :
    ∃ α : ℝ → ℝ, Continuous α ∧
      (∀ x, θ x < -(3 / 2) → α x = (((d : ℕ) : ℝ) + 2) * (π / 2)) ∧
      (∀ x, 3 / 2 < θ x → α x = (((d : ℕ) : ℝ) + 2 + ε) * (π / 2)) ∧
      ∀ x, bandFrame J τ
          (fun q : ℝ × ℝ => φ (smoothingStrip (axis d) (axis d') (θ q.1, q.2))) (x, 0) =
        chartFrame J τ φ (smoothingStrip (axis d) (axis d') (θ x, 0)) (planeDir (α x))
          (planeDir (α x + π / 2)) := by
  set σ := smoothingStrip (axis d) (axis d') with hσdef
  set ψ : ℝ := ((d : ℕ) : ℝ) * (π / 2) + π + ε * (π / 4) with hψdef
  have hε' : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hσd : Differentiable ℝ σ := (contDiff_smoothingStrip _ _).differentiable (by simp)
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hS : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ (θ q.1, q.2) :=
    (contDiff_smoothingStrip _ _).comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)
  have hD1 : ∀ x, fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (1, 0) =
      deriv θ x • fderiv ℝ σ (θ x, 0) (1, 0) := by
    intro x
    rw [fderiv_comp_speedChange hσd hθd, mul_one, ← map_smul]
    congr 1
    ext <;> simp
  have hD2 : ∀ x, fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (0, 1) =
      fderiv ℝ σ (θ x, 0) (0, 1) := by
    intro x
    rw [fderiv_comp_speedChange hσd hθd, mul_zero]
  obtain ⟨hcos, hsin⟩ := cos_sin_bisector hε hv
  have hψ : ∀ x, 0 < fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (1, 0) 0 * cos ψ +
      fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (1, 0) 1 * sin ψ := by
    intro x
    rw [hD1, hψdef, hcos, hsin]
    have h1 := smoothingStrip_travel hd (θ x)
    have h2 : (0 : ℝ) < √2 / 2 := by positivity
    have h3 := mul_pos (mul_pos (hθ' x) h2) h1
    simp only [PiLp.smul_apply, smul_eq_mul]
    linarith
  refine ⟨fun x => planeAngle ψ (fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (1, 0)),
    ?_, ?_, ?_, ?_⟩
  · have hc : Continuous fun x : ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (1, 0) :=
      ((hS.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    exact (continuousOn_planeAngle ψ).comp_continuous hc hψ
  · intro x hx
    have h1 : |((d : ℕ) : ℝ) * (π / 2) + π - ψ| < π / 2 := by
      rw [show ((d : ℕ) : ℝ) * (π / 2) + π - ψ = -(ε * (π / 4)) by rw [hψdef]; ring, abs_neg,
        abs_mul, hε', one_mul, abs_of_pos (by positivity)]
      linarith [pi_pos]
    change planeAngle ψ (fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (1, 0)) = _
    rw [hD1, fderiv_smoothingStrip_of_lt hd hx]
    simp only [zero_div, zero_smul, add_zero, one_smul]
    rw [planeAngle_smul_planeDir (hθ' x) h1]
    ring
  · intro x hx
    have h1 : |(((d : ℕ) : ℝ) + 2 + ε) * (π / 2) - ψ| < π / 2 := by
      rw [show (((d : ℕ) : ℝ) + 2 + ε) * (π / 2) - ψ = ε * (π / 4) by rw [hψdef]; ring,
        abs_mul, hε', one_mul, abs_of_pos (by positivity)]
      linarith [pi_pos]
    change planeAngle ψ (fderiv ℝ (fun q : ℝ × ℝ => σ (θ q.1, q.2)) (x, 0) (1, 0)) = _
    rw [hD1, fderiv_smoothingStrip_of_gt hd hx]
    simp only [zero_div, zero_smul, add_zero, one_smul]
    rw [planeDir_exit hε hv, planeAngle_smul_planeDir (hθ' x) h1]
  · intro x
    have hdet := smoothingStrip_det_pos hd (θ x)
    refine hτ.bandFrame_chart_comp_of_planar (hφ.mdifferentiableAt (by simp))
      (hS.differentiable (by simp)).differentiableAt ?_ ?_ ?_ (hψ x)
    · exact fderiv_apply_eq_zero_of_forall (hS.differentiable (by simp)).differentiableAt
        (fun p => smoothingStrip_apply_two _ _ _) _
    · exact fderiv_apply_eq_zero_of_forall (hS.differentiable (by simp)).differentiableAt
        (fun p => smoothingStrip_apply_two _ _ _) _
    · rw [hD1, hD2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have h3 := mul_pos (hθ' x) hdet
      linarith

/-- **The frames of the band of a smoothing.**  Let the strip of a smoothing which turns from
the axis `d` to a neighbouring axis `d'`, run through with a change `θ` of its lengthwise
parameter of positive speed, be seen through a smooth chart `φ` of a parallelized manifold.
Along its core, the frame of this band is the frame in the chart of the horizontal unit vectors
at the angles `α` and `α + π / 2`, for a continuous angle `α` which is `d + 2` quarter turns
where the strip enters the box and has changed by the quarter turn of the strip where it leaves
the box. -/
theorem exists_angle_smoothingStrip (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, E3) J ∞ φ) {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ x, 0 < deriv θ x) :
    ∃ α : ℝ → ℝ, Continuous α ∧
      (∀ x, θ x < -(3 / 2) → α x = (((d : ℕ) : ℝ) + 2) * (π / 2)) ∧
      (∀ x, 3 / 2 < θ x →
        α x = (((d : ℕ) : ℝ) + 2 + ((Flip.quarterTurn d d' : ℤ) : ℝ)) * (π / 2)) ∧
      ∀ x, bandFrame J τ
          (fun q : ℝ × ℝ => φ (smoothingStrip (axis d) (axis d') (θ q.1, q.2))) (x, 0) =
        chartFrame J τ φ (smoothingStrip (axis d) (axis d') (θ x, 0)) (planeDir (α x))
          (planeDir (α x + π / 2)) := by
  have hq1 : ∀ d : Fin 4, Flip.quarterTurn d (d + 1) = -1 := by decide
  have hq3 : ∀ d : Fin 4, Flip.quarterTurn d (d + 3) = 1 := by decide
  rcases hd with rfl | rfl
  · have h := exists_angle_smoothingStrip_aux hτ hφ (d := d) (Or.inl rfl) (ε := -1)
      (Or.inr rfl) (by rw [axis_add_one]; simp) hθ hθ'
    simpa [hq1] using h
  · have h := exists_angle_smoothingStrip_aux hτ hφ (d := d) (Or.inr rfl) (ε := 1)
      (Or.inl rfl) (by rw [axis_add_three]; simp) hθ hθ'
    simpa [hq3] using h

end Skein.FrameSign
