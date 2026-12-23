/-
Strips behind an edge in which the circles are squeezed.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnFrame
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Squeezed strips

Behind an edge of a page the circles parallel to the edge are squeezed, and then they are stretched
again in a neck. We bound the quarter turns about the lines that leave the page.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsSqueezedStrip`: the form of the circles and of the neck.
* `SeibergWitten.HeegaardPlug.IsStripHeight`: the height of the strips.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

theorem isOpen_strip (δ : ℝ) : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
  (isOpen_lt (by fun_prop) continuous_const).prod isOpen_univ

/-- Periodic functions on a strip are bounded on smaller strips. -/
theorem exists_norm_le_of_strip {F : Type*} [NormedAddCommGroup F] {w δ : ℝ} (hw : 0 < w)
    (hδ : 0 < δ) {G : ℂ × ℝ → F} (hG : ContinuousOn G ({z | |z.im| < δ} ×ˢ univ))
    (hGw : ∀ z t, |z.im| < δ → G (z + w, t) = G (z, t)) :
    ∃ C, ∀ z t, |z.im| ≤ δ / 2 → t ∈ Icc 0 1 → ‖G (z, t)‖ ≤ C := by
  have h0 : IsCompact ((Icc 0 w ×ℂ Icc (-(δ / 2)) (δ / 2)) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  obtain ⟨C, hC⟩ := h0.exists_bound_of_continuousOn (hG.mono (by
      rintro ⟨z, t⟩ ⟨⟨-, h⟩, -⟩
      exact ⟨(abs_le.2 h).trans_lt (by linarith), trivial⟩))
  refine ⟨C, fun z t hz ht => ?_⟩
  have h : Function.Periodic (fun z : ℂ => if |z.im| < δ then G (z, t) else 0) w := fun z => by
    by_cases h : |z.im| < δ <;> simp [h, hGw]
  have h1 := (h.int_mul (-⌊z.re / w⌋)) z
  have h2 : |z.im| < δ := hz.trans_lt (by linarith)
  have h3 := Int.floor_le (z.re / w)
  have h4 := (Int.lt_floor_add_one (z.re / w)).le
  rw [le_div_iff₀ hw] at h3
  rw [div_le_iff₀ hw] at h4
  simp only [h2, if_true] at h1
  rw [← h1, if_pos (by simpa using h2)]
  refine hC _ ⟨⟨⟨?_, ?_⟩, by simpa using abs_le.1 hz⟩, ht⟩ <;> simp <;> linarith

theorem fderiv_add_period {f : ℂ × ℝ → ℂ} {w : ℝ} (hf : ∀ z t, f (z + w, t) = f (z, t)) (z : ℂ)
    (t : ℝ) : fderiv ℝ f (z + w, t) = fderiv ℝ f (z, t) := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (z, t)) ((w : ℂ), (0 : ℝ))
  have h2 : (fun p : ℂ × ℝ => f (p + ((w : ℂ), (0 : ℝ)))) = f := funext fun p => by
    rw [Prod.add_def, add_zero, hf]
  rw [h2, Prod.mk_add_mk, add_zero] at h1
  exact h1.symm

/-- The circles behind an edge are squeezed by `ν`. The neck, of the length `d`, is stretched by
`r`. -/
structure IsSqueezedStrip (w δ k d : ℝ) (ν : ℂ × ℝ → ℂ) (r : ℝ → ℝ) : Prop where
  period_pos : 0 < w
  width_pos : 0 < δ
  height_pos : 0 < k
  one_le : 1 ≤ d
  contDiffOn_turn : ContDiffOn ℝ ∞ ν ({z | |z.im| < δ} ×ˢ univ)
  add_period (z : ℂ) (t : ℝ) : ν (z + w, t) = ν (z, t)
  turn_pos (z : ℂ) (t : ℝ) (hz : |z.im| < δ) : 0 < (ν (z, t)).im
  turn_eq (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ≤ 1 / 8) : ν (z, t) = ν (z, 0)
  turn_eq_exp (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : 1 ≤ t) : ν (z, t) = k * Real.exp (-2 * t) * I
  contDiff_stretch : ContDiff ℝ ∞ r
  stretch_pos (t : ℝ) : 0 < r t
  stretch_eq_one (t : ℝ) (ht : t ≤ d) : r t = 1
  deriv_stretch (t : ℝ) (ht : d + 1 ≤ t) : deriv r t = r t

/-- The height of the strips behind the edge. -/
structure IsStripHeight (k d μ D : ℝ) (r h : ℝ → ℝ) : Prop where
  pos : 0 < μ
  le_one : μ ≤ 1
  lt : μ * (d + 2) < D
  eq (t : ℝ) : h t = μ ^ 2 * r ((D - t) / μ) ^ 2
  eq_exp (t : ℝ) (ht : t ∈ Icc μ (D - μ * (d + 1))) : h t = k * Real.exp (-2 * t / μ)

variable {w δ k d μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ}

namespace IsSqueezedStrip

variable (H : IsSqueezedStrip w δ k d ν r)

include H

theorem stretch_eq (t : ℝ) (ht : d + 1 ≤ t) : r t = r (d + 1) * Real.exp (t - (d + 1)) := by
  have h1 (s : ℝ) : HasDerivAt r (deriv r s) s :=
    (H.contDiff_stretch.differentiable (by simp) s).hasDerivAt
  have h2 := constant_of_has_deriv_right_zero (f := fun s => r s * Real.exp (-s)) (a := d + 1)
    (b := t) (H.contDiff_stretch.continuous.mul (by fun_prop)).continuousOn (fun s hs => by
      have := (h1 s).mul ((hasDerivAt_neg s).exp)
      rw [H.deriv_stretch s hs.1] at this
      exact (this.congr_deriv (by ring)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  rw [sub_eq_add_neg, Real.exp_add, mul_left_comm, ← h2, mul_left_comm, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, mul_one]

theorem height_eq_exp (h1 : IsStripHeight k d μ D r h) {t : ℝ} (ht : t ≤ D - μ * (d + 1)) :
    h t = k * Real.exp (-2 * t / μ) := by
  have h2 := h1.pos
  have h3 (t : ℝ) (ht : t ≤ D - μ * (d + 1)) : d + 1 ≤ (D - t) / μ := by
    rw [le_div_iff₀ h2]
    linarith
  have h4 : μ ≤ D - μ * (d + 1) := by linarith [h1.lt]
  have h5 := h1.eq_exp μ ⟨le_rfl, h4⟩
  have h6 : (D - t) / μ - (d + 1) = (D - μ) / μ - (d + 1) + (1 - t / μ) := by field_simp; ring
  rw [h1.eq, H.stretch_eq _ (h3 _ h4)] at h5
  rw [h1.eq, H.stretch_eq _ (h3 _ ht), h6, Real.exp_add, ← mul_assoc, mul_pow, ← mul_assoc, h5,
    mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  field_simp
  push_cast
  ring

theorem exists_height_bounds : ∃ C, 1 ≤ C ∧ ∀ {μ D : ℝ} {h : ℝ → ℝ}, IsStripHeight k d μ D r h →
    ∀ t ∈ Ico 0 D, 0 < h t ∧ μ ≤ C * √(h t) ∧ √(h t) ≤ C ∧ |deriv h t| ≤ C / μ * h t := by
  have hr := H.contDiff_stretch.continuous
  have hr' := H.contDiff_stretch.continuous_deriv (by simp)
  have hr0 (t : ℝ) : r t ≠ 0 := (H.stretch_pos t).ne'
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d + 1)).exists_bound_of_continuousOn
    (f := fun t => (r t, (r t)⁻¹, deriv r t / r t)) (by fun_prop (disch := exact fun t _ => hr0 t))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl, by linarith [H.one_le]⟩)
  have h2 (t : ℝ) (ht : 0 ≤ t) : (r t)⁻¹ ≤ A ∧ |deriv r t / r t| ≤ A + 1 := by
    obtain h | h := le_total t (d + 1)
    · have := hA t ⟨ht, h⟩
      rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff] at this
      exact ⟨(le_abs_self _).trans this.2.1, this.2.2.trans (by simp)⟩
    · have := hA (d + 1) ⟨by linarith [H.one_le], le_rfl⟩
      rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff] at this
      refine ⟨(inv_anti₀ (H.stretch_pos _) ?_).trans ((le_abs_self _).trans this.2.1), ?_⟩
      · rw [H.stretch_eq t h]
        exact le_mul_of_one_le_right (H.stretch_pos _).le (Real.one_le_exp (by linarith))
      · rw [H.deriv_stretch t h, div_self (hr0 t), abs_one]
        linarith
  refine ⟨3 + 3 * A + √k, by linarith [Real.sqrt_nonneg k], fun {μ D h} h1 t ht => ?_⟩
  have h3 := h1.pos
  have h4 : 0 ≤ (D - t) / μ := div_nonneg (by linarith [ht.2]) h3.le
  obtain ⟨h5, h6⟩ := h2 _ h4
  have h7 := H.stretch_pos ((D - t) / μ)
  have h8 : √(h t) = μ * r ((D - t) / μ) := by
    rw [h1.eq, ← mul_pow, Real.sqrt_sq (by positivity)]
  have h9 := Real.sqrt_nonneg k
  refine ⟨by rw [h1.eq]; positivity, ?_, ?_, ?_⟩
  · have : 1 ≤ A * r ((D - t) / μ) := by rwa [inv_le_iff_one_le_mul₀ h7] at h5
    rw [h8]
    nlinarith [mul_pos h3 h7]
  · obtain h | h := le_total ((D - t) / μ) (d + 1)
    · have := hA _ ⟨h4, h⟩
      rw [Prod.norm_def, max_le_iff] at this
      rw [h8]
      refine (mul_le_of_le_one_left h7.le h1.le_one).trans ((le_abs_self _).trans (this.1.trans ?_))
      linarith
    · rw [H.height_eq_exp h1 (by rw [le_div_iff₀ h3] at h; linarith)]
      refine (Real.sqrt_le_sqrt (mul_le_of_le_one_right H.height_pos.le
        (Real.exp_le_one_iff.2 ?_))).trans (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) h3.le
  · have e1 := (H.contDiff_stretch.differentiable (by simp) ((D - t) / μ)).hasDerivAt.comp t
      (((hasDerivAt_id t).const_sub D).div_const μ)
    have e2 := ((e1.pow 2).const_mul (μ ^ 2)).congr_of_eventuallyEq (.of_forall h1.eq)
    have e3 : μ ^ 2 * (2 * r ((D - t) / μ) ^ 1 * (deriv r ((D - t) / μ) * (-1 / μ))) =
      -(deriv r ((D - t) / μ) / r ((D - t) / μ) * 2) / μ * h t := by
      rw [h1.eq]
      field_simp
    have e4 : 0 < h t := by rw [h1.eq]; positivity
    rw [(e2.congr_deriv e3).deriv, abs_mul, abs_of_pos e4, abs_div, abs_of_pos h3, abs_neg, abs_mul,
      abs_two]
    gcongr
    linarith

theorem stripTurn_eq (h1 : IsStripHeight k d μ D r h) {z : ℂ} {t : ℝ} (hz : |z.im| < δ)
    (ht : t ≤ D - μ * (d + 1)) : stripTurn μ ν h (z, t) = ν (z, t / μ) := by
  rw [stripTurn]
  split_ifs with h2
  · rfl
  · rw [H.turn_eq_exp z _ hz ((one_le_div h1.pos).2 (not_lt.1 h2)), H.height_eq_exp h1 ht]
    push_cast
    ring_nf

theorem height_eq_sq (h1 : IsStripHeight k d μ D r h) {t : ℝ} (ht : D - μ * d ≤ t) :
    h t = μ ^ 2 := by
  rw [h1.eq, H.stretch_eq_one _ (by rw [div_le_iff₀ h1.pos]; linarith), one_pow, mul_one]

theorem stripTurn_eq_sq (h1 : IsStripHeight k d μ D r h) {t : ℝ} (ht : D - μ * d ≤ t) (z : ℂ) :
    stripTurn μ ν h (z, t) = μ ^ 2 * I := by
  rw [stripTurn, if_neg (by linarith [h1.lt, h1.pos]), H.height_eq_sq h1 ht, ofReal_pow]

theorem height_apply_pos (h1 : IsStripHeight k d μ D r h) (t : ℝ) : 0 < h t := by
  have := h1.pos
  have := H.stretch_pos ((D - t) / μ)
  rw [h1.eq]
  positivity

theorem stripTurn_pos (h1 : IsStripHeight k d μ D r h) {z : ℂ} (hz : |z.im| < δ) (t : ℝ) :
    0 < (stripTurn μ ν h (z, t)).im := by
  rw [stripTurn]
  split_ifs with h2
  · exact H.turn_pos _ _ hz
  · rw [im_ofReal_mul, I_im, mul_one]
    exact H.height_apply_pos h1 t

theorem contDiff_height (h1 : IsStripHeight k d μ D r h) : ContDiff ℝ ∞ h := by
  rw [funext h1.eq]
  exact contDiff_const.mul ((H.contDiff_stretch.comp (by fun_prop)).pow 2)

theorem contDiffOn_stripTurn (h1 : IsStripHeight k d μ D r h) :
    ContDiffOn ℝ ∞ (stripTurn μ ν h) ({z | |z.im| < δ} ×ˢ univ) := by
  rintro ⟨z, t⟩ ⟨hz, -⟩
  have h2 := isOpen_strip δ
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ht | ht := lt_or_ge t (D - μ * (d + 1))
  · have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ν (p.1, p.2 / μ)) (z, t) :=
      ContDiffAt.comp (z, t) (H.contDiffOn_turn.contDiffAt (h2.mem_nhds ⟨hz, trivial⟩))
        (g := ν) (f := fun p : ℂ × ℝ => (p.1, p.2 / μ)) (by fun_prop)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h2.mem_nhds ⟨hz, trivial⟩, (isOpen_lt continuous_snd continuous_const).mem_nhds
      ht] with p hp hp' using H.stripTurn_eq h1 hp.1 (le_of_lt hp')
  · have h4 : μ < t := by linarith [h1.lt]
    have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (h p.2 : ℂ) * I) (z, t) :=
      (ofRealCLM.contDiff.comp ((H.contDiff_height h1).comp contDiff_snd)).contDiffAt.mul
        contDiffAt_const
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h4] with p hp
    exact if_neg (not_lt.2 (le_of_lt hp))

theorem contDiffAt_stripTurn (h1 : IsStripHeight k d μ D r h) {z : ℂ} (hz : |z.im| < δ) (t : ℝ) :
    ContDiffAt ℝ ∞ (stripTurn μ ν h) (z, t) :=
  (H.contDiffOn_stripTurn h1).contDiffAt ((isOpen_strip δ).mem_nhds ⟨hz, trivial⟩)

theorem fderiv_stripTurn_left (h1 : IsStripHeight k d μ D r h) {z : ℂ} {t : ℝ} (hz : |z.im| < δ)
    (ht : t < D - μ * (d + 1)) (a : ℂ × ℝ) :
    fderiv ℝ (stripTurn μ ν h) (z, t) a = fderiv ℝ ν (z, t / μ) (a.1, a.2 / μ) := by
  have h2 := isOpen_strip δ
  have h3 : HasFDerivAt (fun p : ℂ × ℝ => (p.1, p.2 / μ)) _ (z, t) :=
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (μ⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ)).hasFDerivAt
      |>.congr_of_eventuallyEq (.of_forall fun p => by simp [div_eq_inv_mul])
  have h4 := ((H.contDiffOn_turn.contDiffAt (h2.mem_nhds (show (z, t / μ) ∈ _ from
    ⟨hz, trivial⟩))).differentiableAt (by simp)).hasFDerivAt.comp (z, t) h3
  rw [(h4.congr_of_eventuallyEq (by
    filter_upwards [h2.mem_nhds ⟨hz, trivial⟩, (isOpen_lt continuous_snd continuous_const).mem_nhds
      ht] with p hp hp' using H.stripTurn_eq h1 hp.1 (le_of_lt hp'))).fderiv]
  simp [div_eq_inv_mul]

theorem fderiv_stripTurn_right (h1 : IsStripHeight k d μ D r h) (z : ℂ) {t : ℝ} (ht : μ < t)
    (a : ℂ × ℝ) : fderiv ℝ (stripTurn μ ν h) (z, t) a = (a.2 * deriv h t : ℝ) * I := by
  have h2 := ((H.contDiff_height h1).differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt (z, t)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, t)))
  have h3 := (ofRealCLM.hasFDerivAt.comp (z, t) h2).mul_const I
  rw [(h3.congr_of_eventuallyEq (f₁ := stripTurn μ ν h) (by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with p hp
      using if_neg (not_lt.2 (le_of_lt hp)))).fderiv]
  simp
  ring

omit H in
theorem turnCoord_mul_I (h : ℝ) (e : ℂ) : turnCoord (h * I) e = ⟨√h * e.re, e.im / √h⟩ := by
  apply Complex.ext <;> simp [turnCoord_apply] <;> ring

/-- Bounds for the circles in the part where they are squeezed. -/
theorem exists_front_bounds : ∃ C, 1 ≤ C ∧ ∀ z t, |z.im| ≤ δ / 2 → t ∈ Icc 0 1 →
    (∀ b, ‖turnFrame (ν (z, t)) b‖ ≤ C * ‖b‖) ∧ (∀ e, ‖turnCoord (ν (z, t)) e‖ ≤ C * ‖e‖) ∧
      ∀ a, ‖turnRate (ν (z, t)) (fderiv ℝ ν (z, t) a)‖ ≤ C * (‖a.1‖ + |a.2|) := by
  have h2 := isOpen_strip δ
  have h3 : MapsTo ν ({z | |z.im| < δ} ×ˢ univ) {ν | 0 < ν.im} := fun p hp =>
    H.turn_pos p.1 p.2 hp.1
  have h4 := H.contDiffOn_turn.continuousOn
  obtain ⟨A, hA⟩ := exists_norm_le_of_strip H.period_pos H.width_pos
    (G := fun p => (turnFrame (ν p), turnCoord (ν p), (((√(ν p).im)⁻¹ : ℝ) : ℂ), fderiv ℝ ν p))
    ((contDiffOn_turnFrame.continuousOn.comp h4 h3).prodMk
      ((contDiffOn_turnCoord.continuousOn.comp h4 h3).prodMk
        ((contDiffOn_inv_sqrt.continuousOn.comp h4 h3).prodMk
          (H.contDiffOn_turn.continuousOn_fderiv_of_isOpen h2 (by simp)))))
    (fun z t _ => by simp only [H.add_period, fderiv_add_period H.add_period])
  have hA0 : 0 ≤ A :=
    (norm_nonneg _).trans (hA 0 0 (by simpa using (half_pos H.width_pos).le) (by simp))
  have hA3 := pow_nonneg hA0 3
  refine ⟨1 + A + A ^ 3, by linarith, fun z t hz ht => ?_⟩
  have h6 := hA z t hz ht
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff] at h6
  obtain ⟨h7, h8, h9, h10⟩ := h6
  refine ⟨fun b => ?_, fun e => ?_, fun a => ?_⟩
  · exact ((turnFrame (ν (z, t))).le_of_opNorm_le h7 b).trans (by gcongr; linarith)
  · exact ((turnCoord (ν (z, t))).le_of_opNorm_le h8 e).trans (by gcongr; linarith)
  · rw [turnRate_eq (H.turn_pos z t (by linarith [H.width_pos]))]
    have h11 := (fderiv ℝ ν (z, t)).le_of_opNorm_le h10 a
    have h12 := (turnCoord (ν (z, t))).le_of_opNorm_le h8 (fderiv ℝ ν (z, t) a)
    have h13 : ‖a‖ ≤ ‖a.1‖ + |a.2| := max_le (by simp) (by simp)
    refine (norm_mul_le_of_le h9 h12).trans ?_
    calc _ ≤ A * (A * (A * (‖a.1‖ + |a.2|))) := by gcongr; exact h11.trans (by gcongr)
      _ = A ^ 3 * (‖a.1‖ + |a.2|) := by ring
      _ ≤ _ := by gcongr; linarith

/-- Bounds for the quarter turns behind the edge, and for their derivatives. -/
theorem exists_turn_bounds : ∃ C, 1 ≤ C ∧ ∀ {μ D : ℝ} {h : ℝ → ℝ}, IsStripHeight k d μ D r h →
    ∀ z t, |z.im| ≤ δ / 2 → t ∈ Ico 0 D →
      let n := stripTurn μ ν h (z, t)
      μ ≤ C * √(h t) ∧ √(h t) ≤ C ∧ (∀ e, ‖turnCoord n e‖ ≤ C * stripNorm (h t) (e, 0)) ∧
      (∀ e, stripNorm (h t) (e, 0) ≤ C * ‖turnCoord n e‖) ∧
      (t ≤ μ → ∀ e, ‖e‖ ≤ C * ‖turnCoord n e‖) ∧
      ∀ a, ‖turnRate n (fderiv ℝ (stripTurn μ ν h) (z, t) a)‖ ≤
        C * ((if t ≤ μ then ‖a.1‖ else 0) + |a.2| / μ) := by
  obtain ⟨C, hC, h2⟩ := H.exists_height_bounds
  obtain ⟨A, hA, h3⟩ := H.exists_front_bounds
  set s := √(k * Real.exp (-2)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos H.height_pos (Real.exp_pos _))
  have h9 : 0 ≤ A * (s⁻¹ + C) := by positivity
  refine ⟨2 + C + A + A * (s⁻¹ + C), by linarith, fun {μ D h} h1 z t hz ht => ?_⟩
  have hz' : |z.im| < δ := hz.trans_lt (by linarith [H.width_pos])
  obtain ⟨h4, h5, h6, h7⟩ := h2 h1 t ht
  have h8 : 0 < √(h t) := Real.sqrt_pos.2 h4
  have hμ := h1.pos
  have e1 (e : ℂ) : stripNorm (h t) (e, 0) = √(h t) * |e.re| + |e.im| / √(h t) := by
    simp [stripNorm]
  intro n
  refine ⟨h5.trans (by gcongr; linarith), h6.trans (by linarith), ?_⟩
  obtain h10 | h10 := le_or_gt t μ
  · have h11 : t < D - μ * (d + 1) := by linarith [h1.lt]
    have h12 : n = ν (z, t / μ) := H.stripTurn_eq h1 hz' h11.le
    obtain ⟨f1, f2, f3⟩ := h3 z (t / μ) hz ⟨div_nonneg ht.1 hμ.le, (div_le_one hμ).2 h10⟩
    rw [← h12] at f1 f2 f3
    have h13 (e : ℂ) : ‖e‖ ≤ A * ‖turnCoord n e‖ := by
      have := f1 (turnCoord n e)
      rwa [turnFrame_turnCoord (h12 ▸ H.turn_pos _ _ hz')] at this
    have h14 : s ≤ √(h t) := by
      refine Real.sqrt_le_sqrt ?_
      rw [H.height_eq_exp h1 h11.le]
      have := H.height_pos
      gcongr
      rw [le_div_iff₀ hμ]
      linarith
    have h16 : 0 < s⁻¹ := inv_pos.2 hs0
    refine ⟨fun e => ?_, fun e => ?_, fun _ e => ?_, fun a => ?_⟩
    · have e2 : |e.re| ≤ s⁻¹ * (√(h t) * |e.re|) := by
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (abs_nonneg _) ?_
        rwa [← div_eq_inv_mul, one_le_div hs0]
      have e3 : |e.im| ≤ C * (|e.im| / √(h t)) := by
        rw [mul_div_assoc', le_div_iff₀ h8, mul_comm C]
        gcongr
      have e4 : 0 ≤ √(h t) * |e.re| := by positivity
      have e5 : 0 ≤ |e.im| / √(h t) := by positivity
      calc _ ≤ A * (s⁻¹ * (√(h t) * |e.re|) + C * (|e.im| / √(h t))) := (f2 e).trans (by
            gcongr
            exact (norm_le_abs_re_add_abs_im e).trans (add_le_add e2 e3))
        _ ≤ A * (s⁻¹ + C) * (√(h t) * |e.re| + |e.im| / √(h t)) := by
            rw [mul_assoc]
            gcongr
            nlinarith [mul_nonneg h16.le e5, mul_nonneg (by linarith : 0 ≤ C) e4]
        _ ≤ _ := by
            rw [e1]
            gcongr
            linarith
    · rw [e1, div_eq_mul_inv]
      calc _ ≤ C * ‖e‖ + ‖e‖ * s⁻¹ := by gcongr; exacts [abs_re_le_norm e, abs_im_le_norm e]
        _ = (s⁻¹ + C) * ‖e‖ := by ring
        _ ≤ (s⁻¹ + C) * (A * ‖turnCoord n e‖) := by gcongr; exact h13 e
        _ = A * (s⁻¹ + C) * ‖turnCoord n e‖ := by ring
        _ ≤ _ := by gcongr; linarith
    · exact (h13 e).trans (by gcongr; linarith)
    · rw [H.fderiv_stripTurn_left h1 hz' h11, if_pos h10]
      refine (f3 _).trans ?_
      rw [abs_div, abs_of_pos hμ]
      gcongr
      linarith
  · have h11 : n = h t * I := if_neg (not_lt.2 h10.le)
    have e2 : |√(h t)| = √(h t) := abs_of_pos h8
    refine ⟨fun e => ?_, fun e => ?_, fun h => absurd h (not_le.2 h10), fun a => ?_⟩
    · rw [h11, turnCoord_mul_I, e1]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_mul, abs_div, e2]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · rw [h11, turnCoord_mul_I, e1]
      have e3 := abs_re_le_norm (⟨√(h t) * e.re, e.im / √(h t)⟩ : ℂ)
      have e4 := abs_im_le_norm (⟨√(h t) * e.re, e.im / √(h t)⟩ : ℂ)
      rw [abs_mul, e2] at e3
      rw [abs_div, e2] at e4
      refine (add_le_add e3 e4).trans ?_
      rw [← two_mul]
      gcongr
      linarith
    · rw [H.fderiv_stripTurn_right h1 z h10, h11, if_neg (not_le.2 h10)]
      have e3 : turnRate (h t * I) ((a.2 * deriv h t : ℝ) * I) =
          (a.2 * (deriv h t / h t) : ℝ) * I := by
        apply Complex.ext <;> simp [turnRate]
        ring
      rw [e3, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos h4, zero_add]
      calc _ ≤ |a.2| * (C / μ) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ h4).2 h7) (abs_nonneg _)
        _ = C * (|a.2| / μ) := by ring
        _ ≤ _ := by gcongr; linarith

end IsSqueezedStrip

end SeibergWitten.HeegaardPlug
