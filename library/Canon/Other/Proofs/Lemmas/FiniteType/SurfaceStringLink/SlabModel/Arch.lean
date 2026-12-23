import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Coordinates on an arch over a hole

Above the line of height `3 / 64` and outside the disc of radius `1 / 8` about the origin the
plane has coordinates `(s, ρ)`: the position along an arch from the left to the right and the
distance from the middle. Near both feet they are the height and the distance from the vertical
axis. The inverse is a half turn of the vertical lines through the rising and falling middle.

## Main results

* `Canon.SlabModel.exists_archCoordinates`
-/

noncomputable section

open scoped ContDiff Topology Manifold
open Set Filter Real

namespace Canon.SlabModel

/-- The progress of the half turn. -/
private def turn (s : ℝ) : ℝ := smoothTransition (3 * s - 1)

/-- The height of the middle of the arch, rising at the start and falling at the end. -/
private def middle (s : ℝ) : ℝ := (1 + (s * (1 - turn s) + (1 - s) * turn s)) / 16

/-- The point of the plane with the coordinates `(w.re, w.im)`. -/
private def archPoint (w : ℂ) : ℂ :=
  ⟨-(w.im * cos (π * turn w.re)), middle w.re + w.im * sin (π * turn w.re)⟩

private lemma turn_lt_half {s : ℝ} (h : s < 1 / 2) : turn s < 1 / 2 :=
  smoothTransition_lt_half (by linarith)

private lemma half_lt_turn {s : ℝ} (h : 1 / 2 < s) : 1 / 2 < turn s := by
  rcases le_or_gt 1 (3 * s - 1) with h1 | h1
  · norm_num [turn, smoothTransition.one_of_one_le h1]
  · have := smoothTransition_strictMonoOn (by norm_num) ⟨by linarith, h1.le⟩
      (show (1 / 2 : ℝ) < 3 * s - 1 by linarith)
    rwa [smoothTransition_half] at this

private lemma turn_half : turn (1 / 2) = 1 / 2 := by
  unfold turn
  norm_num
  exact smoothTransition_half.trans (by norm_num)

private lemma contDiff_turn : ContDiff ℝ ∞ turn :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma deriv_turn_nonneg (s : ℝ) : 0 ≤ deriv turn s :=
  (smoothTransition.monotone.comp fun a b (h : a ≤ b) =>
    show 3 * a - 1 ≤ 3 * b - 1 by linarith).deriv_nonneg

private lemma deriv_turn_half : 0 < deriv turn (1 / 2) := by
  have := (smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (3 * (1 / 2) - 1)
  have h : HasDerivAt turn (deriv smoothTransition (3 * (1 / 2) - 1) * (3 * 1)) (1 / 2) :=
    this.hasDerivAt.comp (h := fun s : ℝ => 3 * s - 1) (1 / 2)
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 3).sub_const 1)
  rw [h.deriv]
  exact mul_pos (deriv_smoothTransition_pos (by norm_num) (by norm_num)) (by norm_num)

private lemma hasDerivAt_middle (s : ℝ) :
    HasDerivAt middle (((1 - 2 * turn s) + (1 - 2 * s) * deriv turn s) / 16) s := by
  have ht := (contDiff_turn.differentiable (by simp) s).hasDerivAt
  exact ((((hasDerivAt_id' s).mul (ht.const_sub 1)).add
    (((hasDerivAt_id' s).const_sub 1).mul ht)).const_add 1 |>.div_const 16).congr_deriv (by ring)

private lemma middle_bounds {s : ℝ} (hs : s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) :
    middle s ∈ Ioo (3 / 64 : ℝ) (7 / 64) := by
  obtain ⟨h0, h1⟩ := hs
  unfold middle
  rcases le_or_gt s (1 / 3) with h | h
  · rw [turn, smoothTransition.zero_of_nonpos (by linarith)]
    constructor <;> linarith
  rcases le_or_gt (2 / 3) s with h' | h'
  · rw [turn, smoothTransition.one_of_one_le (by linarith)]
    constructor <;> linarith
  have a : 0 ≤ turn s := smoothTransition.nonneg _
  have b : turn s ≤ 1 := smoothTransition.le_one _
  constructor <;> nlinarith

private lemma middle_half : middle (1 / 2) = 3 / 32 := by
  norm_num [middle, turn_half]

private lemma cos_pos_of_lt {s : ℝ} (h : s < 1 / 2) : 0 < cos (π * turn s) := by
  refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · nlinarith [pi_pos, show (0 : ℝ) ≤ turn s from smoothTransition.nonneg _]
  · nlinarith [pi_pos, turn_lt_half h]

private lemma cos_neg_of_lt {s : ℝ} (h : 1 / 2 < s) : cos (π * turn s) < 0 := by
  refine cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
  · nlinarith [pi_pos, half_lt_turn h]
  · nlinarith [pi_pos, show turn s ≤ 1 from smoothTransition.le_one _]

private lemma sin_nonneg_turn (s : ℝ) : 0 ≤ sin (π * turn s) :=
  sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (smoothTransition.nonneg _))
    (mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _))

/-- The coordinate rectangle of the arches. -/
private def archStrip : Set ℂ := {w | w.re ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) ∧ 0 < w.im}

private lemma isOpen_archStrip : IsOpen archStrip :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

private lemma contDiff_archPoint : ContDiff ℝ ∞ archPoint := by
  have hT : ContDiff ℝ ∞ fun w : ℂ => π * turn w.re :=
    contDiff_const.mul (contDiff_turn.comp Complex.reCLM.contDiff)
  have hm : ContDiff ℝ ∞ middle := (contDiff_const.add ((contDiff_id.mul
    (contDiff_const.sub contDiff_turn)).add ((contDiff_const.sub contDiff_id).mul
      contDiff_turn))).div_const _
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((Complex.imCLM.contDiff.mul hT.cos).neg).prodMk
      ((hm.comp Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul hT.sin)))

private lemma injective_fderiv_archPoint {w : ℂ} (hw : w ∈ archStrip) :
    Function.Injective (fderiv ℝ archPoint w) := by
  set A := π * turn w.re with hA
  set τ := deriv turn w.re with hτ
  set μ := ((1 - 2 * turn w.re) + (1 - 2 * w.re) * τ) / 16 with hμ
  have hre : HasFDerivAt (fun v : ℂ => v.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun v : ℂ => v.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have ht : HasFDerivAt (fun v : ℂ => π * turn v.re) ((π * τ) • Complex.reCLM) w :=
    ((contDiff_turn.differentiable (by simp) w.re).hasDerivAt.const_mul π).comp_hasFDerivAt
      (f := fun v : ℂ => v.re) w hre
  have hmid : HasFDerivAt (fun v : ℂ => middle v.re) (μ • Complex.reCLM) w :=
    (hasDerivAt_middle w.re).comp_hasFDerivAt (f := fun v : ℂ => v.re) w hre
  have hD : HasFDerivAt archPoint _ w := Complex.equivRealProdCLM.symm.hasFDerivAt.comp w
    (((him.mul ht.cos).neg).prodMk (hmid.add (him.mul ht.sin)))
  rw [hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := congrArg Complex.equivRealProdCLM hv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, map_zero] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp at h1 h2
  have hdet : 0 < w.im * π * τ + μ * cos A := by
    rcases lt_trichotomy w.re (1 / 2) with h | h | h
    · have h3 : 0 < μ := by
        have := mul_nonneg (show 0 ≤ 1 - 2 * w.re by linarith) (deriv_turn_nonneg w.re)
        have := turn_lt_half h
        rw [hμ, hτ]; linarith
      have := mul_pos h3 (cos_pos_of_lt h)
      nlinarith [mul_nonneg (mul_nonneg hw.2.le pi_pos.le) (deriv_turn_nonneg w.re)]
    · have hc : cos A = 0 := by rw [hA, h, turn_half, mul_one_div, cos_pi_div_two]
      rw [hc, mul_zero, add_zero, hτ, h]
      exact mul_pos (mul_pos hw.2 pi_pos) deriv_turn_half
    · have h3 : μ < 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg (show 1 - 2 * w.re ≤ 0 by linarith)
          (deriv_turn_nonneg w.re)
        have := half_lt_turn h
        rw [hμ, hτ]; linarith
      have := mul_pos_of_neg_of_neg h3 (cos_neg_of_lt h)
      nlinarith [mul_nonneg (mul_nonneg hw.2.le pi_pos.le) (deriv_turn_nonneg w.re)]
  have hsc := sin_sq_add_cos_sq A
  simp only [← hA] at h1 h2
  clear_value A τ μ
  have e1 : (w.im * π * τ + μ * cos A) * v.re = 0 := by
    linear_combination sin A * h1 + cos A * h2 - w.im * π * τ * v.re * hsc
  have e2 : v.re = 0 := (mul_eq_zero.1 e1).resolve_left hdet.ne'
  simp [e2] at h1 h2
  refine Complex.ext e2 ?_
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · simp [h1, h2] at hsc
    · exact h2
  · exact h1

private lemma injOn_archPoint : InjOn archPoint archStrip := by
  intro a ha b hb hab
  have hX := congrArg Complex.re hab
  have hY := congrArg Complex.im hab
  simp only [archPoint] at hX hY
  obtain ⟨-, hρ⟩ := ha
  obtain ⟨-, hσ⟩ := hb
  suffices hs : a.re = b.re by
    apply Complex.ext hs
    rw [← hs] at hX hY
    linear_combination (sin (π * turn a.re)) * hY - cos (π * turn a.re) * hX -
      (a.im - b.im) * sin_sq_add_cos_sq (π * turn a.re)
  -- the signs of the cosines agree, and on each side the height rises or falls
  have hl : ∀ {a b : ℂ}, 0 < a.im → a.re < b.re → b.re < 1 / 2 →
      a.im * cos (π * turn a.re) = b.im * cos (π * turn b.re) →
      middle a.re + a.im * sin (π * turn a.re) < middle b.re + b.im * sin (π * turn b.re) := by
    intro a b h0 hlt hb hc
    have hm : StrictMonoOn middle (Iic (1 / 2)) := strictMonoOn_of_deriv_pos (convex_Iic _)
      (fun x _ => (hasDerivAt_middle x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Iic, mem_Iio] at hx
        rw [(hasDerivAt_middle x).deriv]
        have := mul_nonneg (show 0 ≤ 1 - 2 * x by linarith) (deriv_turn_nonneg x)
        have := turn_lt_half hx
        linarith
    have hca := cos_pos_of_lt (hlt.trans hb)
    have hcb := cos_pos_of_lt hb
    have hT : turn a.re ≤ turn b.re := smoothTransition.monotone (by linarith)
    have hπ := pi_pos
    have hcc : cos (π * turn b.re) ≤ cos (π * turn a.re) :=
      cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hπ.le (smoothTransition.nonneg _))
        (mul_le_of_le_one_right hπ.le (smoothTransition.le_one _)) (by nlinarith)
    have hss : sin (π * turn a.re) ≤ sin (π * turn b.re) :=
      sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [show (0 : ℝ) ≤ turn a.re from smoothTransition.nonneg _])
        (by nlinarith [turn_lt_half hb]) (by nlinarith)
    have hab' : a.im ≤ b.im := by nlinarith
    have := mul_le_mul hab' hss (sin_nonneg_turn _) (h0.le.trans hab')
    have := hm (hlt.trans hb).le hb.le hlt
    linarith
  have hr : ∀ {a b : ℂ}, 0 < b.im → 1 / 2 < a.re → a.re < b.re →
      a.im * cos (π * turn a.re) = b.im * cos (π * turn b.re) →
      middle b.re + b.im * sin (π * turn b.re) < middle a.re + a.im * sin (π * turn a.re) := by
    intro a b h0 ha hlt hc
    have hm : StrictAntiOn middle (Ici (1 / 2)) := strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (hasDerivAt_middle x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Ici, mem_Ioi] at hx
        rw [(hasDerivAt_middle x).deriv]
        have := mul_nonpos_of_nonpos_of_nonneg (show 1 - 2 * x ≤ 0 by linarith)
          (deriv_turn_nonneg x)
        have := half_lt_turn hx
        linarith
    have hca := cos_neg_of_lt ha
    have hcb := cos_neg_of_lt (ha.trans hlt)
    have hT : turn a.re ≤ turn b.re := smoothTransition.monotone (by linarith)
    have hπ := pi_pos
    have hcc : cos (π * turn b.re) ≤ cos (π * turn a.re) :=
      cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hπ.le (smoothTransition.nonneg _))
        (mul_le_of_le_one_right hπ.le (smoothTransition.le_one _)) (by nlinarith)
    have hss : sin (π * turn b.re) ≤ sin (π * turn a.re) := by
      rw [← sin_pi_sub (π * turn b.re), ← sin_pi_sub (π * turn a.re)]
      exact sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [show turn b.re ≤ 1 from smoothTransition.le_one _])
        (by nlinarith [half_lt_turn ha]) (by nlinarith)
    have hab' : b.im ≤ a.im := by nlinarith
    have := mul_le_mul hab' hss (sin_nonneg_turn _) (h0.le.trans hab')
    have := hm ha.le (ha.trans hlt).le hlt
    linarith
  have hX' : a.im * cos (π * turn a.re) = b.im * cos (π * turn b.re) := by linarith
  have hz : cos (π * turn (1 / 2)) = 0 := by rw [turn_half, mul_one_div, cos_pi_div_two]
  rcases lt_trichotomy a.re (1 / 2) with h | h | h
  · have hp : 0 < b.im * cos (π * turn b.re) := hX' ▸ mul_pos hρ (cos_pos_of_lt h)
    have hb : b.re < 1 / 2 := by
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with hc | hc
      · rw [← hc, hz, mul_zero] at hp; exact lt_irrefl _ hp
      · nlinarith [cos_neg_of_lt hc]
    rcases lt_trichotomy a.re b.re with hlt | he | hlt
    · exact absurd hY (hl hρ hlt hb hX').ne
    · exact he
    · exact absurd hY.symm (hl hσ hlt h hX'.symm).ne
  · rw [h, hz, mul_zero] at hX'
    rcases lt_trichotomy b.re (1 / 2) with h' | h' | h'
    · nlinarith [cos_pos_of_lt h']
    · rw [h, h']
    · nlinarith [cos_neg_of_lt h']
  · have hn : b.im * cos (π * turn b.re) < 0 := hX' ▸ mul_neg_of_pos_of_neg hρ (cos_neg_of_lt h)
    have hb : 1 / 2 < b.re := by
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with hc | hc
      · rw [hc, hz, mul_zero] at hn; exact lt_irrefl _ hn
      · nlinarith [cos_pos_of_lt hc]
    rcases lt_trichotomy a.re b.re with hlt | he | hlt
    · exact absurd hY.symm (hr hσ h hlt hX').ne
    · exact he
    · exact absurd hY (hr hρ hb hlt hX'.symm).ne

/-- The part of the plane covered by the arches. -/
def archRegion : Set ℂ := {z | 3 / 64 < z.im ∧ 1 / 8 < ‖z‖}

private lemma archRegion_subset : archRegion ⊆ archPoint '' archStrip := by
  rintro z ⟨hy, hn⟩
  rcases eq_or_ne z.re 0 with hx | hx
  · have : ‖z‖ = z.im := by
      rw [show z = (z.im : ℂ) * Complex.I from Complex.ext (by simp [hx]) (by simp), norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one]
      simp [abs_of_pos (show 0 < z.im by linarith)]
    refine ⟨⟨1 / 2, z.im - 3 / 32⟩, ⟨by norm_num, by simp only; linarith⟩, ?_⟩
    refine Complex.ext ?_ ?_ <;>
      simp only [archPoint, turn_half, middle_half, mul_one_div, cos_pi_div_two, sin_pi_div_two]
    · simp [hx]
    · ring
  let f : ℝ → ℝ := fun s =>
    (z.im - middle s) * cos (π * turn s) + z.re * sin (π * turn s)
  have hf : Continuous f := by
    have hm : Continuous middle := continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_middle s).continuousAt
    have ht := contDiff_turn.continuous
    fun_prop
  have hl : f (-(1 / 4)) = z.im - 3 / 64 := by
    norm_num [f, middle, turn, smoothTransition.zero_of_nonpos]
  have hr : f (5 / 4) = -(z.im - 3 / 64) := by
    norm_num [f, middle, turn, smoothTransition.one_of_one_le]
  have hh : f (1 / 2) = z.re := by
    simp only [f, turn_half, mul_one_div, cos_pi_div_two, sin_pi_div_two]
    ring
  obtain ⟨s, hs, hs2, hfs, hsign⟩ : ∃ s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4), s ≠ 1 / 2 ∧ f s = 0 ∧
      0 < -z.re / cos (π * turn s) := by
    rcases hx.lt_or_gt with h | h
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo' (by norm_num : (-(1 / 4) : ℝ) ≤ 1 / 2)
        hf.continuousOn (show (0 : ℝ) ∈ Ioo (f (1 / 2)) (f (-(1 / 4))) by
          rw [hl, hh]; constructor <;> linarith)
      exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hs.2.ne, hfs,
        div_pos (by linarith) (cos_pos_of_lt hs.2)⟩
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)
        hf.continuousOn (show (0 : ℝ) ∈ Ioo (f (5 / 4)) (f (1 / 2)) by
          rw [hr, hh]; constructor <;> linarith)
      exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, hs.1.ne', hfs,
        div_pos_of_neg_of_neg (by linarith) (cos_neg_of_lt hs.1)⟩
  have hc : cos (π * turn s) ≠ 0 := by
    rcases hs2.lt_or_gt with h | h
    exacts [(cos_pos_of_lt h).ne', (cos_neg_of_lt h).ne]
  refine ⟨⟨s, -z.re / cos (π * turn s)⟩, ⟨hs, hsign⟩, Complex.ext ?_ ?_⟩ <;>
    simp only [archPoint]
  · field_simp
  · simp only [f] at hfs
    field_simp
    linear_combination -hfs

/-- Coordinates on the arch region. -/
structure ArchCoordinates where
  /-- The coordinates. -/
  toFun : ℂ → ℂ
  smooth : ContDiffOn ℝ ∞ toFun archRegion
  injOn : InjOn toFun archRegion
  differential_injective : ∀ z ∈ archRegion, Function.Injective (fderiv ℝ toFun z)
  mem_strip : ∀ z ∈ archRegion, (toFun z).re ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) ∧ 0 < (toFun z).im
  re_mem : ∀ z ∈ archRegion, 1 / 16 < z.im → (toFun z).re ∈ Ioo (0 : ℝ) 1
  left_foot : ∀ z ∈ archRegion, z.im < 5 / 64 → z.re < 0 → toFun z = ⟨16 * z.im - 1, -z.re⟩
  right_foot : ∀ z ∈ archRegion, z.im < 5 / 64 → 0 < z.re → toFun z = ⟨2 - 16 * z.im, z.re⟩
  exists_point : ∀ w : ℂ, w.re ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) → 1 / 8 < w.im →
    ∃ z ∈ archRegion, toFun z = w ∧ |z.re| ≤ w.im ∧ w.im ≤ ‖z‖ ∧ z.im ≤ w.im + 7 / 64
  /-- The points at one position along the arch lie on a ray. -/
  exists_ray : ∀ z ∈ archRegion, ∃ c d o : ℝ, 0 ≤ d ∧ c ^ 2 + d ^ 2 = 1 ∧
    o ∈ Ioo (3 / 64 : ℝ) (7 / 64) ∧ z = ⟨-((toFun z).im * c), o + (toFun z).im * d⟩ ∧
    ∀ ρ : ℝ, 0 < ρ → (⟨-(ρ * c), o + ρ * d⟩ : ℂ) ∈ archRegion →
      toFun ⟨-(ρ * c), o + ρ * d⟩ = ⟨(toFun z).re, ρ⟩

/-- The arch region has coordinates. -/
theorem exists_archCoordinates : Nonempty ArchCoordinates := by
  let Λ : ℂ → ℂ := Function.invFunOn archPoint archStrip
  have hmem : ∀ z ∈ archRegion, Λ z ∈ archStrip ∧ archPoint (Λ z) = z := fun z hz =>
    ⟨Function.invFunOn_mem (archRegion_subset hz), Function.invFunOn_eq (archRegion_subset hz)⟩
  have hleft : ∀ w ∈ archStrip, Λ (archPoint w) = w := fun w hw =>
    injOn_archPoint.leftInvOn_invFunOn hw
  have hbij : ∀ w ∈ archStrip, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) archPoint w) :=
    fun w hw => by
      rw [mfderiv_eq_fderiv]
      exact ⟨injective_fderiv_archPoint hw, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ archPoint w).toLinearMap)).1 (injective_fderiv_archPoint hw)⟩
  have hsm : ∀ z ∈ archRegion, ContDiffAt ℝ ∞ Λ z := fun z hz => by
    have h := (map_nhds_and_contMDiffAt_invFunOn isOpen_archStrip
      contDiff_archPoint.contMDiff.contMDiffOn injOn_archPoint (hmem z hz).1
      (hbij _ (hmem z hz).1)).2
    rw [(hmem z hz).2] at h
    exact contMDiffAt_iff_contDiffAt.1 h
  have hopen : IsOpen archRegion := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_const continuous_norm)
  refine ⟨⟨Λ, fun z hz => (hsm z hz).contDiffWithinAt,
    fun a ha b hb h => by rw [← (hmem a ha).2, h, (hmem b hb).2], fun z hz => ?_,
    fun z hz => (hmem z hz).1, fun z hz h16 => ?_, fun z hz h5 hneg => ?_,
    fun z hz h5 hpos => ?_, fun w hw hw' => ?_, fun z hz => ?_⟩⟩
  · have he : archPoint ∘ Λ =ᶠ[𝓝 z] id :=
      eventually_of_mem (hopen.mem_nhds hz) fun y hy => (hmem y hy).2
    have := (contDiff_archPoint.differentiable (by simp) (Λ z)).hasFDerivAt.comp z
      ((hsm z hz).differentiableAt (by simp)).hasFDerivAt
    have h2 := this.unique ((hasFDerivAt_id z).congr_of_eventuallyEq he)
    intro a b hab
    have := congrArg (fderiv ℝ archPoint (Λ z)) hab
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h2,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at this
  · obtain ⟨⟨⟨h0, h1⟩, hρ⟩, e⟩ := hmem z hz
    have hy := congrArg Complex.im e
    simp only [archPoint] at hy
    constructor
    · by_contra hc
      simp only [middle, turn, smoothTransition.zero_of_nonpos
        (show 3 * (Λ z).re - 1 ≤ 0 by linarith [not_lt.1 hc]), mul_zero, sin_zero] at hy
      linarith [not_lt.1 hc]
    · by_contra hc
      simp only [middle, turn, smoothTransition.one_of_one_le
        (show 1 ≤ 3 * (Λ z).re - 1 by linarith [not_lt.1 hc]), mul_one, sin_pi] at hy
      linarith [not_lt.1 hc]
  · refine (congrArg Λ ?_).trans (hleft ⟨16 * z.im - 1, -z.re⟩
      ⟨⟨by simp only; linarith [hz.1], by simp only; linarith⟩, by simp only; linarith⟩)
    refine Complex.ext ?_ ?_ <;> simp only [archPoint, middle, turn,
      smoothTransition.zero_of_nonpos (show 3 * (16 * z.im - 1) - 1 ≤ 0 by linarith), mul_zero,
      cos_zero, sin_zero] <;> ring
  · refine (congrArg Λ ?_).trans (hleft ⟨2 - 16 * z.im, z.re⟩
      ⟨⟨by simp only; linarith, by simp only; linarith [hz.1]⟩, hpos⟩)
    refine Complex.ext ?_ ?_ <;> simp only [archPoint, middle, turn,
      smoothTransition.one_of_one_le (show 1 ≤ 3 * (2 - 16 * z.im) - 1 by linarith), mul_one,
      cos_pi, sin_pi] <;> ring
  · have hρ : 0 < w.im := by linarith
    obtain ⟨hm0, hm1⟩ := middle_bounds hw
    have hs := sin_nonneg_turn w.re
    have hn : w.im ≤ ‖archPoint w‖ := by
      refine (abs_of_pos hρ).symm.le.trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 ?_)
      rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
      simp only [archPoint]
      nlinarith [mul_nonneg (mul_nonneg hρ.le hs) (show 0 ≤ middle w.re by linarith),
        sin_sq_add_cos_sq (π * turn w.re)]
    refine ⟨archPoint w, ⟨?_, by linarith⟩, hleft w ⟨hw, hρ⟩, ?_, hn, ?_⟩ <;>
      simp only [archPoint]
    · nlinarith
    · rw [abs_neg, abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le (abs_cos_le_one _)
    · nlinarith [sin_le_one (π * turn w.re)]
  · exact ⟨cos (π * turn (Λ z).re), sin (π * turn (Λ z).re), middle (Λ z).re, sin_nonneg_turn _,
      cos_sq_add_sin_sq _, middle_bounds (hmem z hz).1.1, (hmem z hz).2.symm,
      fun ρ hρ hρ' => hleft ⟨(Λ z).re, ρ⟩ ⟨(hmem z hz).1.1, hρ⟩⟩

end Canon.SlabModel
