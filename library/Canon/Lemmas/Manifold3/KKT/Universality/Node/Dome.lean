/-
The dome form of the standard core of a node.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Clasper.NodeWinding
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The dome form of the standard core

The standard core bounds a dome: over the disc of radius `2` about `1` a surface which follows
the height of the core at the rim, rises within the ring `19/10 ≤ r ≤ 194/100` to the plateau
height `2/5` and from there, depending on the radius alone, to a top height `T`.  The dome form
is the differential of a smooth step across this surface, of width a multiple of the distance to
the rim near the rim.  It is a closed one-form off the core, supported within `1/80` of the dome,
and its value on the meridian discs of the solid torus depends on the disc coordinate alone.

## Main results

* `Manifold3.KKT.Node.domeForm_eq_zero`: the support.
-/

open Set Filter Topology Clasper
open scoped ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-- A smooth ramp from `0` at `a` to `1` at `b`. -/
def ramp (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

/-- A ramp is smooth. -/
theorem contDiff_ramp (a b : ℝ) {n : ℕ∞} : ContDiff ℝ n (ramp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- A ramp has values in `[0, 1]`. -/
theorem ramp_mem (a b x : ℝ) : 0 ≤ ramp a b x ∧ ramp a b x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A ramp vanishes up to its start. -/
theorem ramp_of_le {a b x : ℝ} (h : a < b) (hx : x ≤ a) : ramp a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- A ramp is one from its end on. -/
theorem ramp_of_ge {a b x : ℝ} (h : a < b) (hx : b ≤ x) : ramp a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The height of the core over the ray from `1` through a point. -/
def rimHeight (ζ : ℂ) : ℝ := -((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)

/-- The height of the core is at most `1/4` in absolute value. -/
theorem abs_rimHeight_le (ζ : ℂ) : |rimHeight ζ| ≤ 1 / 4 := by
  rcases eq_or_ne ζ 1 with rfl | h
  · simp [rimHeight]
  have hr : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have h3 : |((ζ - 1) ^ 3).im| ≤ ‖ζ - 1‖ ^ 3 :=
    (Complex.abs_im_le_norm _).trans (norm_pow _ _).le
  rw [rimHeight, abs_div, abs_neg, abs_of_pos (show 0 < 4 * ‖ζ - 1‖ ^ 3 by positivity),
    div_le_iff₀ (by positivity)]
  linarith

/-- The height of the core is smooth away from `1`. -/
theorem contDiffAt_rimHeight {ζ : ℂ} (h : ζ ≠ 1) : ContDiffAt ℝ ∞ rimHeight ζ := by
  have hu : ContDiffAt ℝ ∞ (fun z : ℂ => z - 1) ζ := contDiffAt_id.sub contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ((z - 1) ^ 3).im) ζ :=
    Complex.imCLM.contDiff.contDiffAt.comp ζ (hu.pow 3)
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => 4 * ‖z - 1‖ ^ 3) ζ :=
    contDiffAt_const.mul ((hu.norm ℝ (sub_ne_zero.2 h)).pow 3)
  have hr : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  exact h1.neg.div h2 (by positivity)

/-- The height of the dome with top `T`. -/
def domeHeight (T : ℝ) (ζ : ℂ) : ℝ :=
  ramp (192 / 100) (194 / 100) ‖ζ - 1‖ * rimHeight ζ +
    (1 - ramp (192 / 100) (194 / 100) ‖ζ - 1‖) *
      (2 / 5 + (1 - ramp (19 / 10) (192 / 100) ‖ζ - 1‖) * (T - 2 / 5))

/-- The width of the step across the dome. -/
def domeWidth (ζ : ℂ) : ℝ :=
  ramp (19 / 10) (194 / 100) ‖ζ - 1‖ * ((2 - ‖ζ - 1‖) / 8) +
    (1 - ramp (19 / 10) (194 / 100) ‖ζ - 1‖) * (1 / 100)

/-- The smooth step across the dome, over the open disc of the core. -/
def domeStep (T : ℝ) (p : ℝ × ℂ) : ℝ :=
  Real.smoothTransition (((p.1 - domeHeight T p.2) / domeWidth p.2 + 1) / 2)

/-- The point is farther from the dome than the width of the step. -/
def OffDome (T : ℝ) (p : ℝ × ℂ) : Prop :=
  ‖p.2 - 1‖ < 2 → domeWidth p.2 < |p.1 - domeHeight T p.2|

/-- **The dome form**: the differential of the step over the open disc, zero elsewhere. -/
def domeForm (T : ℝ) (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ :=
  if ‖p.2 - 1‖ < 2 then fderiv ℝ (domeStep T) p else 0

/-- Inside the ring the dome is at its top. -/
theorem domeHeight_of_le {T : ℝ} {ζ : ℂ} (h : ‖ζ - 1‖ ≤ 19 / 10) : domeHeight T ζ = T := by
  rw [domeHeight, ramp_of_le (by norm_num) (h.trans (by norm_num)), ramp_of_le (by norm_num) h]
  ring

/-- Up to the plateau the dome depends on the radius alone. -/
theorem domeHeight_of_le_plateau {T : ℝ} {ζ : ℂ} (h : ‖ζ - 1‖ ≤ 192 / 100) :
    domeHeight T ζ = 2 / 5 + (1 - ramp (19 / 10) (192 / 100) ‖ζ - 1‖) * (T - 2 / 5) := by
  rw [domeHeight, ramp_of_le (by norm_num) h]
  ring

/-- From the plateau on the dome is at most `2/5` high. -/
theorem domeHeight_le_plateau {T : ℝ} {ζ : ℂ} (h : 192 / 100 ≤ ‖ζ - 1‖) :
    domeHeight T ζ ≤ 2 / 5 := by
  obtain ⟨h0, h1⟩ := ramp_mem (192 / 100) (194 / 100) ‖ζ - 1‖
  have hr := abs_le.1 (abs_rimHeight_le ζ)
  rw [domeHeight, ramp_of_ge (a := 19 / 10) (by norm_num) h]
  nlinarith

/-- Near the rim the dome follows the core. -/
theorem domeHeight_of_ge {T : ℝ} {ζ : ℂ} (h : 194 / 100 ≤ ‖ζ - 1‖) :
    domeHeight T ζ = rimHeight ζ := by
  rw [domeHeight, ramp_of_ge (by norm_num) h]
  ring

/-- The dome is not below the rim. -/
theorem rimHeight_le_domeHeight {T : ℝ} (hT : 2 / 5 ≤ T) (ζ : ℂ) :
    rimHeight ζ ≤ domeHeight T ζ := by
  obtain ⟨-, h1⟩ := ramp_mem (192 / 100) (194 / 100) ‖ζ - 1‖
  obtain ⟨-, h1'⟩ := ramp_mem (19 / 10) (192 / 100) ‖ζ - 1‖
  have hr := abs_le.1 (abs_rimHeight_le ζ)
  rw [domeHeight]
  nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hT)]

/-- The dome lies between the lowest point of the core and its top. -/
theorem domeHeight_mem {T : ℝ} (hT : 2 / 5 ≤ T) (ζ : ℂ) :
    -(1 / 4) ≤ domeHeight T ζ ∧ domeHeight T ζ ≤ T := by
  have hr := abs_le.1 (abs_rimHeight_le ζ)
  refine ⟨hr.1.trans (rimHeight_le_domeHeight hT ζ), ?_⟩
  obtain ⟨h0, h1⟩ := ramp_mem (192 / 100) (194 / 100) ‖ζ - 1‖
  obtain ⟨h0', -⟩ := ramp_mem (19 / 10) (192 / 100) ‖ζ - 1‖
  rw [domeHeight]
  nlinarith [mul_nonneg h0' (sub_nonneg.2 hT)]

/-- The width is positive over the open disc and at most `1/80`. -/
theorem domeWidth_mem {ζ : ℂ} (h : ‖ζ - 1‖ < 2) : 0 < domeWidth ζ ∧ domeWidth ζ ≤ 1 / 80 := by
  obtain ⟨h0, h1⟩ := ramp_mem (19 / 10) (194 / 100) ‖ζ - 1‖
  rw [domeWidth]
  rcases le_total ‖ζ - 1‖ (19 / 10) with hr | hr
  · rw [ramp_of_le (by norm_num) hr]
    norm_num
  constructor
  · rcases h0.eq_or_lt with e | e
    · rw [← e]
      norm_num
    · nlinarith [mul_pos e (sub_pos.2 h)]
  · nlinarith

/-- Near the rim the width is an eighth of the distance to it. -/
theorem domeWidth_of_ge {ζ : ℂ} (h : 194 / 100 ≤ ‖ζ - 1‖) :
    domeWidth ζ = (2 - ‖ζ - 1‖) / 8 := by
  rw [domeWidth, ramp_of_ge (by norm_num) h]
  ring

/-- A function of the radius which is locally constant near `0` is smooth everywhere. -/
theorem contDiffAt_radial {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h0 : ∀ x ≤ (19 / 10 : ℝ), g x = g 0) (ζ : ℂ) : ContDiffAt ℝ ∞ (fun z : ℂ => g ‖z - 1‖) ζ := by
  rcases eq_or_ne ζ 1 with rfl | h
  · refine (contDiffAt_const (c := g 0)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖(1 : ℂ) - 1‖ < 19 / 10 by norm_num))] with z hz
    exact h0 _ hz.le
  · exact hg.contDiffAt.comp ζ ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h))

/-- The height of the dome is smooth. -/
theorem contDiffAt_domeHeight (T : ℝ) (ζ : ℂ) : ContDiffAt ℝ ∞ (domeHeight T) ζ := by
  have hb : ContDiffAt ℝ ∞ (fun z : ℂ => (1 - ramp (192 / 100) (194 / 100) ‖z - 1‖) *
      (2 / 5 + (1 - ramp (19 / 10) (192 / 100) ‖z - 1‖) * (T - 2 / 5))) ζ := by
    refine contDiffAt_radial (g := fun x => (1 - ramp (192 / 100) (194 / 100) x) *
      (2 / 5 + (1 - ramp (19 / 10) (192 / 100) x) * (T - 2 / 5))) ?_ (fun x hx => ?_) ζ
    · exact (contDiff_const.sub (contDiff_ramp _ _)).mul
        (contDiff_const.add ((contDiff_const.sub (contDiff_ramp _ _)).mul contDiff_const))
    · rw [ramp_of_le (by norm_num) (hx.trans (by norm_num)),
        ramp_of_le (a := 192 / 100) (x := 0) (by norm_num) (by norm_num),
        ramp_of_le (by norm_num) hx, ramp_of_le (a := 19 / 10) (x := 0) (by norm_num) (by norm_num)]
  refine ContDiffAt.add ?_ hb
  rcases eq_or_ne ζ 1 with rfl | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖(1 : ℂ) - 1‖ < 192 / 100 by norm_num))] with z hz
    rw [ramp_of_le (by norm_num) (show ‖z - 1‖ ≤ 192 / 100 from le_of_lt hz), zero_mul]
  · exact ((contDiff_ramp _ _).contDiffAt.comp ζ
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h))).mul (contDiffAt_rimHeight h)

/-- The width is smooth. -/
theorem contDiffAt_domeWidth (ζ : ℂ) : ContDiffAt ℝ ∞ domeWidth ζ := by
  refine contDiffAt_radial (g := fun x => ramp (19 / 10) (194 / 100) x * ((2 - x) / 8) +
    (1 - ramp (19 / 10) (194 / 100) x) * (1 / 100)) ?_ (fun x hx => ?_) ζ
  · exact ((contDiff_ramp _ _).mul ((contDiff_const.sub contDiff_id).div_const _)).add
      ((contDiff_const.sub (contDiff_ramp _ _)).mul contDiff_const)
  · rw [ramp_of_le (by norm_num) hx, ramp_of_le (a := 19 / 10) (x := 0) (by norm_num) (by norm_num)]
    ring

/-- The step is smooth over the open disc. -/
theorem contDiffAt_domeStep (T : ℝ) {p : ℝ × ℂ} (h : ‖p.2 - 1‖ < 2) :
    ContDiffAt ℝ ∞ (domeStep T) p :=
  Real.smoothTransition.contDiffAt.comp p ((((contDiffAt_fst.sub
    ((contDiffAt_domeHeight T _).comp p contDiffAt_snd)).div
      ((contDiffAt_domeWidth _).comp p contDiffAt_snd) (domeWidth_mem h).1.ne').add
        contDiffAt_const).div_const 2)

/-- The open disc, times the line, is open. -/
theorem isOpen_disc : IsOpen {p : ℝ × ℂ | ‖p.2 - 1‖ < 2} :=
  isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const

/-- Near a point off the step the step is constant. -/
theorem domeStep_eventually_const (T : ℝ) {p : ℝ × ℂ} (h : ‖p.2 - 1‖ < 2)
    (hd : domeWidth p.2 < |p.1 - domeHeight T p.2|) :
    ∃ c, domeStep T =ᶠ[𝓝 p] fun _ => c := by
  have hc : ContinuousAt (fun q : ℝ × ℂ => (q.1 - domeHeight T q.2) / domeWidth q.2) p :=
    (continuousAt_fst.sub ((contDiffAt_domeHeight T _).continuousAt.comp continuousAt_snd)).div
      ((contDiffAt_domeWidth _).continuousAt.comp continuousAt_snd) (domeWidth_mem h).1.ne'
  rcases lt_abs.1 hd with hd | hd
  · refine ⟨1, ?_⟩
    filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds
      ((one_lt_div (domeWidth_mem h).1).2 hd))] with q hq
    exact Real.smoothTransition.one_of_one_le (by simp only [mem_preimage, mem_Ioi] at hq; linarith)
  · refine ⟨0, ?_⟩
    filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds
      (show (p.1 - domeHeight T p.2) / domeWidth p.2 < -1 by
        rw [div_lt_iff₀ (domeWidth_mem h).1]; linarith))] with q hq
    exact Real.smoothTransition.zero_of_nonpos
      (by simp only [mem_preimage, mem_Iio] at hq; linarith)

/-- **The support of the dome form**: it vanishes farther from the dome than the width. -/
theorem domeForm_eq_zero {T : ℝ} {p : ℝ × ℂ} (h : OffDome T p) : domeForm T p = 0 := by
  unfold domeForm
  split_ifs with hd
  · obtain ⟨c, hc⟩ := domeStep_eventually_const T hd (h hd)
    rw [hc.fderiv_eq]
    simp
  · rfl

/-- A point at which the dome form is nonzero lies over the disc, within `1/80` of the dome. -/
theorem near_dome_of_domeForm_ne_zero {T : ℝ} {p : ℝ × ℂ} (h : domeForm T p ≠ 0) :
    ‖p.2 - 1‖ < 2 ∧ |p.1 - domeHeight T p.2| ≤ 1 / 80 := by
  have hd : ‖p.2 - 1‖ < 2 := by
    by_contra hd
    exact h (if_neg hd)
  refine ⟨hd, le_of_not_gt fun hgt => h ?_⟩
  exact domeForm_eq_zero fun _ => (domeWidth_mem hd).2.trans_lt hgt

end Manifold3.KKT.Node
