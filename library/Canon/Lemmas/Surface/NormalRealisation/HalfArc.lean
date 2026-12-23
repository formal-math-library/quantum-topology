/-
Half of an arc of the triangle: from a whisker at a side to the chord towards another side.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Canon.Lemmas.Surface.IdealRealization.Quotient

/-!
# Half arcs of the triangle

Let `P` be a point of the side `k` of the triangle, `Q` a point off that side, and `y` a smooth
path of the triangle which starts at `P` and leaves the side `k` with positive speed (the lift
of a whisker).  The *half arc* follows `y` at first, then moves over to the straight chord from
`P` to `Q`, and from the parameter `ε` on runs along the chord at constant speed, being at the
point `P + (1 / 4 + s / 2) (Q - P)` at the parameter `s`.  While it moves over, it stays at the
height of `y` above the side `k`, so the height is a strictly increasing function of the
parameter, the half arc is regular, and it does not cross itself.

## Main definitions

* `Surface.HalfArc.cutIn ε`, `Surface.HalfArc.cutOut ε`: the two cut-off functions.
* `Surface.HalfArc.param k Q y ε`: the parameter along the chord.
* `Surface.HalfArc.arc k P Q y ε`: the half arc.

## Main statements

* `Surface.HalfArc.arc_of_le`, `Surface.HalfArc.arc_of_ge`: the half arc follows `y` up to the
  parameter `ε / 4` and runs along the chord from the parameter `ε / 2` on.
* `Surface.HalfArc.arc_apply_add_two`: the height of the half arc above the side `k`.
* `Surface.HalfArc.exists_hasDerivAt_param`, `Surface.HalfArc.strictMonoOn_param`: the parameter
  along the chord increases strictly.
* `Surface.HalfArc.contDiffAt_arc`, `Surface.HalfArc.deriv_arc_ne_zero`,
  `Surface.HalfArc.arc_pos`: the half arc is smooth and regular, and runs in the open triangle.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Surface

namespace HalfArc

/-- The cut-off function which vanishes up to `ε / 4` and is `1` from `ε / 2` on. -/
def cutIn (ε s : ℝ) : ℝ :=
  Real.smoothTransition (4 * s / ε - 1)

/-- The cut-off function which is `1` up to `ε / 2` and vanishes from `ε` on. -/
def cutOut (ε s : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * s / ε - 1)

/-- The cut-off function `cutIn ε` vanishes up to `ε / 4`. -/
theorem cutIn_of_le {ε s : ℝ} (hε : 0 < ε) (h : s ≤ ε / 4) : cutIn ε s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, div_le_one hε]
  linarith

/-- The cut-off function `cutIn ε` is `1` from `ε / 2` on. -/
theorem cutIn_of_ge {ε s : ℝ} (hε : 0 < ε) (h : ε / 2 ≤ s) : cutIn ε s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hε]
  linarith

/-- The cut-off function `cutIn ε` is nonnegative. -/
theorem cutIn_nonneg (ε s : ℝ) : 0 ≤ cutIn ε s :=
  Real.smoothTransition.nonneg _

/-- The cut-off function `cutIn ε` is at most `1`. -/
theorem cutIn_le_one (ε s : ℝ) : cutIn ε s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off function `cutIn ε` is smooth. -/
theorem contDiff_cutIn (ε : ℝ) : ContDiff ℝ ∞ (cutIn ε) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const)

/-- The cut-off function `cutOut ε` is `1` up to `ε / 2`. -/
theorem cutOut_of_le {ε s : ℝ} (hε : 0 < ε) (h : s ≤ ε / 2) : cutOut ε s = 1 := by
  have : Real.smoothTransition (2 * s / ε - 1) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_one hε]
    linarith
  rw [cutOut, this, sub_zero]

/-- The cut-off function `cutOut ε` vanishes from `ε` on. -/
theorem cutOut_of_ge {ε s : ℝ} (hε : 0 < ε) (h : ε ≤ s) : cutOut ε s = 0 := by
  have : Real.smoothTransition (2 * s / ε - 1) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith
  rw [cutOut, this, sub_self]

/-- The cut-off function `cutOut ε` is nonnegative. -/
theorem cutOut_nonneg (ε s : ℝ) : 0 ≤ cutOut ε s :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- The cut-off function `cutOut ε` is at most `1`. -/
theorem cutOut_le_one (ε s : ℝ) : cutOut ε s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

/-- The cut-off function `cutOut ε` is smooth. -/
theorem contDiff_cutOut (ε : ℝ) : ContDiff ℝ ∞ (cutOut ε) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const))

/-- The cut-off function `cutOut ε` is decreasing. -/
theorem antitone_cutOut {ε : ℝ} (hε : 0 < ε) : Antitone (cutOut ε) := by
  intro s t hst
  unfold cutOut
  refine sub_le_sub_left (Real.smoothTransition.monotone ?_) 1
  have : 2 * s / ε ≤ 2 * t / ε := div_le_div_of_nonneg_right (by linarith) hε.le
  linarith

/-- The parameter along the chord of the half arc which starts on the side `k` and goes towards
the point `Q`: the height of `y` above the side `k` divided by that of `Q` at first, and
`1 / 4 + s / 2` from the parameter `ε` on. -/
def param (k : Fin 3) (Q : Fin 3 → ℝ) (y : ℝ → Fin 3 → ℝ) (ε s : ℝ) : ℝ :=
  cutOut ε s * (y s (k + 2) / Q (k + 2)) + (1 - cutOut ε s) * (1 / 4 + s / 2)

/-- The half arc from the point `P` of the side `k` towards the point `Q`, along the path `y`
at first. -/
def arc (k : Fin 3) (P Q : Fin 3 → ℝ) (y : ℝ → Fin 3 → ℝ) (ε s : ℝ) : Fin 3 → ℝ :=
  cutIn ε s • (P + param k Q y ε s • (Q - P)) + (1 - cutIn ε s) • y s

variable {k : Fin 3} {P Q : Fin 3 → ℝ} {y : ℝ → Fin 3 → ℝ} {ε s : ℝ}

/-- Up to `ε / 2` the parameter along the chord is the height of the path above the side `k` divided
by that of `Q`. -/
theorem param_of_le (hε : 0 < ε) (h : s ≤ ε / 2) :
    param k Q y ε s = y s (k + 2) / Q (k + 2) := by
  rw [param, cutOut_of_le hε h]
  ring

/-- From `ε` on the parameter along the chord is `1 / 4 + s / 2`. -/
theorem param_of_ge (hε : 0 < ε) (h : ε ≤ s) : param k Q y ε s = 1 / 4 + s / 2 := by
  rw [param, cutOut_of_ge hε h]
  ring

/-- Up to the parameter `ε / 4` the half arc is the path `y`. -/
theorem arc_of_le (hε : 0 < ε) (h : s ≤ ε / 4) : arc k P Q y ε s = y s := by
  rw [arc, cutIn_of_le hε h]
  simp

/-- From the parameter `ε / 2` on the half arc runs on the chord. -/
theorem arc_of_ge (hε : 0 < ε) (h : ε / 2 ≤ s) :
    arc k P Q y ε s = P + param k Q y ε s • (Q - P) := by
  rw [arc, cutIn_of_ge hε h]
  simp

/-- From the parameter `ε` on the half arc runs on the chord at constant speed. -/
theorem arc_of_ge' (hε : 0 < ε) (h : ε ≤ s) :
    arc k P Q y ε s = P + (1 / 4 + s / 2 : ℝ) • (Q - P) := by
  rw [arc_of_ge hε (by linarith), param_of_ge hε h]

/-- The height of the half arc above the side `k` is the parameter along the chord times the
height of `Q`. -/
theorem arc_apply_add_two (hε : 0 < ε) (hP : P (k + 2) = 0) (hQ : Q (k + 2) ≠ 0) :
    arc k P Q y ε s (k + 2) = Q (k + 2) * param k Q y ε s := by
  rcases le_total s (ε / 2) with h | h
  · rw [param_of_le hε h, arc]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hP, param_of_le hε h]
    field_simp
    ring
  · rw [arc_of_ge hε h]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hP]
    ring

/-- The hypotheses on the data of a half arc: `P` is a point of the side `k` of the ideal
triangle, `Q` a point of the ideal triangle off that side, and `y` a path of the triangle, smooth
on `[0, 1]`, which starts at `P` and runs in the open triangle afterwards; on `[0, ε]` the path
leaves the side `k` with positive speed and stays below a quarter of the height of `Q`. -/
structure IsData (k : Fin 3) (P Q : Fin 3 → ℝ) (y : ℝ → Fin 3 → ℝ) (ε : ℝ) : Prop where
  /-- The size `ε` is positive. -/
  eps_pos : 0 < ε
  /-- The size `ε` is at most a quarter. -/
  eps_le : ε ≤ 1 / 4
  /-- The starting point is a point of the ideal triangle. -/
  left_mem : P ∈ idealTriangle
  /-- The target is a point of the ideal triangle. -/
  right_mem : Q ∈ idealTriangle
  /-- The starting point lies on the side `k`. -/
  left_side : P (k + 2) = 0
  /-- The target does not lie on the side `k`. -/
  right_pos : 0 < Q (k + 2)
  /-- The path is smooth up to its ends. -/
  contDiffOn : ContDiffOn ℝ ∞ y (Icc 0 1)
  /-- The path starts at the starting point. -/
  zero : y 0 = P
  /-- The path runs in the ideal triangle. -/
  mem : ∀ x ∈ Icc (0 : ℝ) 1, y x ∈ idealTriangle
  /-- After its start the path runs in the open triangle. -/
  pos : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y x i
  /-- On `[0, ε]` the height of the path above the side `k` increases. -/
  deriv_pos : ∀ x ∈ Icc (0 : ℝ) ε, 0 < derivWithin (fun x => y x (k + 2)) (Icc 0 1) x
  /-- On `[0, ε]` the path stays below a quarter of the height of the target. -/
  le_quarter : ∀ x ∈ Icc (0 : ℝ) ε, y x (k + 2) ≤ Q (k + 2) / 4

namespace IsData

variable (h : IsData k P Q y ε)
include h

/-- The path of the data of a half arc is smooth at every parameter of the open interval `(0, 1)`.
-/
theorem contDiffAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ y s :=
  h.contDiffOn.contDiffAt (Icc_mem_nhds hs.1 hs.2)

/-- Every coordinate of the path of the data of a half arc is smooth at every parameter of the open
interval `(0, 1)`. -/
theorem contDiffAt_apply {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => y x i) s :=
  contDiffAt_pi.1 (h.contDiffAt hs) i

/-- Every coordinate of the path of the data of a half arc is continuous on `[0, 1]`. -/
theorem continuousOn_apply (i : Fin 3) : ContinuousOn (fun x => y x i) (Icc 0 1) :=
  (continuous_apply i).comp_continuousOn h.contDiffOn.continuousOn

/-- The height of the path above the side `k` is non-negative. -/
theorem height_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ y x (k + 2) :=
  idealTriangle_nonneg (h.mem x hx) _

/-- **The parameter along the chord has a positive derivative.** -/
theorem exists_hasDerivAt_param {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ d, 0 < d ∧ HasDerivAt (param k Q y ε) d s := by
  have hε := h.eps_pos
  have hQ := h.right_pos
  have hψ : HasDerivAt (cutOut ε) (deriv (cutOut ε) s) s :=
    ((contDiff_cutOut ε).differentiable (by simp) s).hasDerivAt
  have hψ0 : deriv (cutOut ε) s ≤ 0 := (antitone_cutOut hε).deriv_nonpos
  have hv : HasDerivAt (fun x => y x (k + 2)) (deriv (fun x => y x (k + 2)) s) s :=
    ((h.contDiffAt_apply hs (k + 2)).differentiableAt (by simp)).hasDerivAt
  have hg := hv.div_const (Q (k + 2))
  have hA : HasDerivAt (fun x : ℝ => 1 / 4 + x / 2) (1 / 2) s := by
    have := ((hasDerivAt_id s).div_const 2).const_add (1 / 4)
    simpa using this
  have hψ' : HasDerivAt (fun x => 1 - cutOut ε x) (-deriv (cutOut ε) s) s := by
    simpa using hψ.const_sub 1
  have hd := (hψ.mul hg).add (hψ'.mul hA)
  refine ⟨_, ?_, hd⟩
  rcases le_or_gt s ε with hle | hgt
  · -- the height increases and is below that of the line
    have hvpos : 0 < deriv (fun x => y x (k + 2)) s := by
      have := h.deriv_pos s ⟨hs.1.le, hle⟩
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at this
    have hg4 : y s (k + 2) / Q (k + 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ hQ]
      have := h.le_quarter s ⟨hs.1.le, hle⟩
      linarith
    have h1 : 0 < deriv (fun x => y x (k + 2)) s / Q (k + 2) := div_pos hvpos hQ
    have hc0 := cutOut_nonneg ε s
    have hc1 := cutOut_le_one ε s
    have hs0 := hs.1
    have key : 0 < cutOut ε s * (deriv (fun x => y x (k + 2)) s / Q (k + 2)) +
        (1 - cutOut ε s) * (1 / 2) := by
      rcases eq_or_lt_of_le hc0 with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 h1
        have h2 : 0 ≤ (1 - cutOut ε s) * (1 / 2) := mul_nonneg (by linarith) (by norm_num)
        linarith
    have key2 : 0 ≤ -deriv (cutOut ε) s * (1 / 4 + s / 2 - y s (k + 2) / Q (k + 2)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · -- beyond `ε` the parameter is that of the line
    have hev : cutOut ε =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact cutOut_of_ge hε (le_of_lt hx)
    have hd0 : deriv (cutOut ε) s = 0 := by
      rw [hev.deriv_eq]
      simp
    rw [hd0, cutOut_of_ge hε hgt.le]
    norm_num

/-- The parameter along the chord is continuous on `[0, 1]`. -/
theorem continuousOn_param : ContinuousOn (param k Q y ε) (Icc 0 1) := by
  have hc : Continuous (cutOut ε) := (contDiff_cutOut ε).continuous
  unfold param
  exact (hc.continuousOn.mul ((h.continuousOn_apply (k + 2)).div_const _)).add
    ((continuous_const.sub hc).continuousOn.mul (by fun_prop))

/-- **The parameter along the chord increases strictly.** -/
theorem strictMonoOn_param : StrictMonoOn (param k Q y ε) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) h.continuousOn_param fun x hx => ?_
  rw [interior_Icc] at hx
  obtain ⟨d, hd, hder⟩ := h.exists_hasDerivAt_param hx
  rw [hder.deriv]
  exact hd

/-- The parameter along the chord vanishes at the start. -/
theorem param_zero : param k Q y ε 0 = 0 := by
  rw [param_of_le h.eps_pos (by linarith [h.eps_pos]), h.zero, h.left_side, zero_div]

/-- After the start the parameter along the chord is positive. -/
theorem param_pos {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 0 < param k Q y ε s := by
  have := h.strictMonoOn_param (left_mem_Icc.2 zero_le_one) ⟨hs.1.le, hs.2⟩ hs.1
  rwa [h.param_zero] at this

/-- Up to the parameter `ε` the parameter along the chord is at most `3 / 8`. -/
theorem param_le_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ ε) : param k Q y ε s ≤ 3 / 8 := by
  have hε := h.eps_pos
  have hε4 := h.eps_le
  have hQ := h.right_pos
  have hg4 : y s (k + 2) / Q (k + 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ hQ]
    have := h.le_quarter s ⟨hs0, hs⟩
    linarith
  have hc0 := cutOut_nonneg ε s
  have hc1 := cutOut_le_one ε s
  unfold param
  have h1 : cutOut ε s * (y s (k + 2) / Q (k + 2)) ≤ cutOut ε s * (3 / 8) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  have h2 : (1 - cutOut ε s) * (1 / 4 + s / 2) ≤ (1 - cutOut ε s) * (3 / 8) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- The parameter along the chord is at most `3 / 4`. -/
theorem param_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : param k Q y ε s ≤ 3 / 4 := by
  rcases le_or_gt s ε with hle | hgt
  · linarith [h.param_le_of_le hs.1 hle]
  · rw [param_of_ge h.eps_pos hgt.le]
    linarith [hs.2]

/-- The half arc starts at the starting point. -/
theorem arc_zero : arc k P Q y ε 0 = P := by
  rw [arc_of_le h.eps_pos (by linarith [h.eps_pos]), h.zero]

/-- The half arc is smooth after its start. -/
theorem contDiffAt_arc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ (arc k P Q y ε) s := by
  have hc : ContDiffAt ℝ ∞ (cutIn ε) s := (contDiff_cutIn ε).contDiffAt
  have ho : ContDiffAt ℝ ∞ (cutOut ε) s := (contDiff_cutOut ε).contDiffAt
  have hy := h.contDiffAt hs
  have hp : ContDiffAt ℝ ∞ (param k Q y ε) s := by
    unfold param
    exact (ho.mul ((h.contDiffAt_apply hs (k + 2)).div_const _)).add
      ((contDiffAt_const.sub ho).mul (by fun_prop))
  unfold arc
  exact (hc.smul (contDiffAt_const.add (hp.smul contDiffAt_const))).add
    ((contDiffAt_const.sub hc).smul hy)

/-- The half arc is regular after its start. -/
theorem deriv_arc_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : deriv (arc k P Q y ε) s ≠ 0 := by
  intro h0
  obtain ⟨d, hd, hder⟩ := h.exists_hasDerivAt_param hs
  have hdiff : DifferentiableAt ℝ (arc k P Q y ε) s := (h.contDiffAt_arc hs).differentiableAt
    (by simp)
  have h1 : HasDerivAt (fun x => arc k P Q y ε x (k + 2)) (deriv (arc k P Q y ε) s (k + 2)) s :=
    hasDerivAt_pi.1 hdiff.hasDerivAt (k + 2)
  have h2 : HasDerivAt (fun x => arc k P Q y ε x (k + 2)) (Q (k + 2) * d) s := by
    have := hder.const_mul (Q (k + 2))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    exact arc_apply_add_two h.eps_pos h.left_side h.right_pos.ne'
  have h3 := h1.unique h2
  rw [h0] at h3
  have h4 : 0 < Q (k + 2) * d := mul_pos h.right_pos hd
  rw [Pi.zero_apply] at h3
  linarith

/-- The coordinates of the points of the open chord are positive. -/
theorem chord_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (i : Fin 3) : 0 < (P + θ • (Q - P)) i := by
  have hPi := idealTriangle_nonneg h.left_mem i
  have hQi := idealTriangle_nonneg h.right_mem i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hi : i = k + 2
  · subst hi
    rw [h.left_side]
    have := mul_pos h0 h.right_pos
    linarith
  · have hPpos : 0 < P i := by
      have hik : i = k ∨ i = k + 1 := by
        fin_cases i <;> fin_cases k <;> simp at hi ⊢
      obtain ⟨ha, hb⟩ := idealTriangle_pos_of_side h.left_mem h.left_side
      rcases hik with rfl | rfl
      exacts [ha, hb]
    have h2 : 0 < (1 - θ) * P i := mul_pos (by linarith) hPpos
    have h3 : 0 ≤ θ * Q i := mul_nonneg h0.le hQi
    linarith

/-- The coordinates of the points of the chord add up to one. -/
theorem chord_sum (θ : ℝ) :
    (P + θ • (Q - P)) 0 + (P + θ • (Q - P)) 1 + (P + θ • (Q - P)) 2 = 1 := by
  have hP := (mem_idealTriangle_iff.1 h.left_mem).2.1
  have hQ := (mem_idealTriangle_iff.1 h.right_mem).2.1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (1 - θ) * hP + θ * hQ

/-- After its start the half arc runs in the open triangle. -/
theorem arc_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (i : Fin 3) : 0 < arc k P Q y ε s i := by
  have hθ0 := h.param_pos ⟨hs.1, hs.2.le⟩
  have hθ1 : param k Q y ε s < 1 := by linarith [h.param_le ⟨hs.1.le, hs.2.le⟩]
  have hc := h.chord_pos hθ0 hθ1 i
  have hy := h.pos s hs i
  have h0 := cutIn_nonneg ε s
  have h1 := cutIn_le_one ε s
  simp only [arc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
  rcases eq_or_lt_of_le h0 with h2 | h2
  · rw [← h2]
    simpa using hy
  · have := mul_pos h2 hc
    have h3 : 0 ≤ (1 - cutIn ε s) * y s i := mul_nonneg (by linarith) hy.le
    linarith

/-- The coordinates of the points of the half arc add up to one. -/
theorem arc_sum {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    arc k P Q y ε s 0 + arc k P Q y ε s 1 + arc k P Q y ε s 2 = 1 := by
  have hc := h.chord_sum (param k Q y ε s)
  have hy := (mem_idealTriangle_iff.1 (h.mem s hs)).2.1
  simp only [arc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
  linear_combination cutIn ε s * hc + (1 - cutIn ε s) * hy

/-- After its start the half arc runs in the ideal triangle. -/
theorem arc_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : arc k P Q y ε s ∈ idealTriangle := by
  have hpos := h.arc_pos hs
  have hsum := h.arc_sum ⟨hs.1.le, hs.2.le⟩
  refine mem_idealTriangle_iff.2 ⟨fun i => (hpos i).le, hsum, fun i hi => ?_⟩
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  fin_cases i <;> simp at hi <;> linarith

/-- Up to the parameter `ε / 2` the half arc stays in every ball around the starting point
which contains the path `y` and the points of the chord at the heights of `y`. -/
theorem dist_arc_lt {s r : ℝ} (hs : s ≤ ε / 2) (hy : dist (y s) P < r)
    (hc : dist (P + (y s (k + 2) / Q (k + 2)) • (Q - P)) P < r) :
    dist (arc k P Q y ε s) P < r := by
  have h1 : arc k P Q y ε s = cutIn ε s • (P + (y s (k + 2) / Q (k + 2)) • (Q - P)) +
      (1 - cutIn ε s) • y s := by
    rw [arc, param_of_le h.eps_pos hs]
  rw [h1]
  exact (convex_ball P r) (Metric.mem_ball.2 hc) (Metric.mem_ball.2 hy) (cutIn_nonneg ε s)
    (sub_nonneg.2 (cutIn_le_one ε s)) (by ring)

end IsData

end HalfArc

end Surface
