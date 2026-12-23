/-
A strip about the segment between the middle line of a square and a graph that crosses it once.
-/
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# A strip about a graph that crosses the middle line

In the unit square take the middle line and the graph of a function that crosses it once, from
below.  The rectangle `[0, 1] × [-1, 1]` embeds in the square such that its middle line goes to the
middle line, its diagonal to the graph, and the image is as near as we like to the region between
the two.

## Main results

* `StatementNotions.AbstractOpenBook.exists_square_strip`: the embedding.
-/

open Set Function

namespace StatementNotions.AbstractOpenBook

/-- A function on the segment with a single crossing of a height, from below, differs from the
height by a positive multiple of the distance from the crossing. -/
theorem exists_ratio {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a c : ℝ} (h0 : f 0 < a) (h1 : a < f 1)
    (hc : 0 < deriv f c) (hfc : ∀ t ∈ Icc (0 : ℝ) 1, f t = a ↔ t = c) (hc' : c ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℝ → ℝ, Continuous k ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < k t) ∧ ∀ t, f t = a + k t * (t - c) := by
  have hac : f c = a := (hfc c hc').2 rfl
  refine ⟨dslope f c, ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨hf.continuous.continuousOn, hf c⟩
  · rcases lt_trichotomy t c with h | rfl | h
    · rw [dslope_of_ne _ h.ne, slope_def_field, hac]
      refine div_pos_of_neg_of_neg (sub_neg.2 (lt_of_not_ge fun ha => ?_)) (sub_neg.2 h)
      obtain ⟨z, hz, hza⟩ := intermediate_value_Icc ht.1 hf.continuous.continuousOn ⟨h0.le, ha⟩
      have := (hfc z ⟨hz.1, hz.2.trans ht.2⟩).1 hza
      linarith [hz.2]
    · rwa [dslope_same]
    · rw [dslope_of_ne _ h.ne', slope_def_field, hac]
      refine div_pos (sub_pos.2 (lt_of_not_ge fun ha => ?_)) (sub_pos.2 h)
      obtain ⟨z, hz, hza⟩ := intermediate_value_Icc ht.2 hf.continuous.continuousOn ⟨ha, h1.le⟩
      have := (hfc z ⟨ht.1.trans hz.1, hz.2⟩).1 hza
      linarith [hz.1]
  · have := sub_smul_dslope f c t
    rw [smul_eq_mul, hac] at this
    linarith

/-- The Möbius map of the segment that fixes the ends and carries the middle to `c`. -/
noncomputable def middleShift (c s : ℝ) : ℝ := c * s / (c * s + (1 - c) * (1 - s))

section middleShift

variable {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)

include hc

theorem middleShift_denom_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < c * s + (1 - c) * (1 - s) := by
  rcases hs.1.eq_or_lt with rfl | h
  · linarith [hc.2]
  · have := mul_pos hc.1 h
    have := mul_nonneg (sub_pos.2 hc.2).le (sub_nonneg.2 hs.2)
    linarith

theorem continuousOn_middleShift : ContinuousOn (middleShift c) (Icc 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hs => (middleShift_denom_pos hc hs).ne'

theorem strictMonoOn_middleShift : StrictMonoOn (middleShift c) (Icc 0 1) := fun s hs t ht h => by
  rw [middleShift, middleShift, div_lt_div_iff₀ (middleShift_denom_pos hc hs)
    (middleShift_denom_pos hc ht)]
  have := mul_pos (mul_pos hc.1 (sub_pos.2 hc.2)) (sub_pos.2 h)
  nlinarith

theorem middleShift_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    middleShift c s - c = c * (1 - c) / (c * s + (1 - c) * (1 - s)) * (2 * s - 1) := by
  have := (middleShift_denom_pos hc hs).ne'
  rw [middleShift]
  field_simp
  ring

end middleShift

/-- A positive function on the segment has a positive lower bound. -/
theorem exists_pos_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s) : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ g s := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hg
  exact ⟨g t, h0 t ht, fun s hs => hm hs⟩

/-- **A strip about the region between the middle line and a graph.**  The first coordinate of the
strip is a change of the parameter, and the second one increases from below both lines to above
them. -/
theorem exists_square_strip {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf1 : MapsTo f (Icc 0 1) (Ioo 0 1)) {c : ℝ} (h0 : f 0 < 1 / 2) (h1 : 1 / 2 < f 1)
    (hc : 0 < deriv f c) (hfc : ∀ t ∈ Icc (0 : ℝ) 1, f t = 1 / 2 ↔ t = c)
    (hc' : c ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p.2 ∉ uIcc (1 / 2) (f p.1)) :
    ∃ (σ : ℝ → ℝ) (m : ℝ × ℝ → ℝ), ContinuousOn σ (Icc 0 1) ∧ StrictMonoOn σ (Icc 0 1) ∧
      σ 0 = 0 ∧ σ 1 = 1 ∧ σ (1 / 2) = c ∧ ContinuousOn m (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      MapsTo m (Icc 0 1 ×ˢ Icc (-1) 1) (Ioo 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (fun u => m (s, u)) ∧ m (s, 0) = 1 / 2 ∧
        m (s, 2 * s - 1) = f (σ s) ∧ ∀ u ∈ Icc (-1 : ℝ) 1, (σ s, m (s, u)) ≠ p := by
  obtain ⟨k, hk, hk0, hfk⟩ := exists_ratio hf h0 h1 hc hfc hc'
  have hc0 : c ∈ Ioo (0 : ℝ) 1 := by
    have h2 : f c = 1 / 2 := (hfc c hc').2 rfl
    refine ⟨hc'.1.lt_of_ne ?_, hc'.2.lt_of_ne ?_⟩ <;> rintro rfl <;> linarith
  have hσ := continuousOn_middleShift hc0
  have hσm := strictMonoOn_middleShift hc0
  have hσ0 : middleShift c 0 = 0 := by simp [middleShift]
  have hσ1 : middleShift c 1 = 1 := by simp [middleShift, hc0.1.ne']
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hσI : MapsTo (middleShift c) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨hσ0 ▸ hσm.monotoneOn h01.1 hs hs.1, hσ1 ▸ hσm.monotoneOn hs h01.2 hs.2⟩
  -- the slope of the strip
  let r : ℝ → ℝ := fun s => k (middleShift c s) * (c * (1 - c) / (c * s + (1 - c) * (1 - s)))
  have hr : ContinuousOn r (Icc 0 1) := (hk.comp_continuousOn hσ).mul
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hs => (middleShift_denom_pos hc0 hs).ne')
  have hr0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s := fun s hs => mul_pos (hk0 _ (hσI hs))
    (div_pos (mul_pos hc0.1 (sub_pos.2 hc0.2)) (middleShift_denom_pos hc0 hs))
  have hfr : ∀ s ∈ Icc (0 : ℝ) 1, f (middleShift c s) = 1 / 2 + r s * (2 * s - 1) := fun s hs => by
    rw [hfk, middleShift_sub hc0 hs, mul_assoc (k _)]
  -- the width of the strip
  obtain ⟨ε, hε, hεr, hεf, hεp⟩ : ∃ ε > 0, (∀ s ∈ Icc (0 : ℝ) 1, ε ≤ r s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 2 * ε < f s ∧ f s + 2 * ε < 1) ∧
      (p.2 + 2 * ε < min (1 / 2) (f p.1) ∨ max (1 / 2) (f p.1) + 2 * ε < p.2) := by
    obtain ⟨δ, hδ, h2⟩ := exists_pos_le hr hr0
    obtain ⟨η, hη, h3⟩ := exists_pos_le (g := fun s => min (f s) (1 - f s))
      (hf.continuous.min (continuous_const.sub hf.continuous)).continuousOn
      fun s hs => lt_min (hf1 hs).1 (sub_pos.2 (hf1 hs).2)
    obtain ⟨θ, hθ, h4⟩ : ∃ θ > 0,
        p.2 + θ ≤ min (1 / 2) (f p.1) ∨ max (1 / 2) (f p.1) + θ ≤ p.2 := by
      rcases lt_or_ge p.2 (min (1 / 2) (f p.1)) with h | h
      · exact ⟨_, sub_pos.2 h, Or.inl (by linarith)⟩
      · have h5 := lt_of_not_ge fun h5 => hp ⟨h, h5⟩
        exact ⟨_, sub_pos.2 h5, Or.inr (add_sub_cancel _ _).le⟩
    refine ⟨min δ (min η θ) / 3, by positivity, fun s hs => ?_, fun s hs => ?_, h4.imp ?_ ?_⟩
    · have := min_le_left δ (min η θ)
      have := h2 s hs
      linarith
    · have h5 := (min_le_right δ (min η θ)).trans (min_le_left η θ)
      have h6 := le_min_iff.1 (h3 s hs)
      constructor <;> linarith [h6.1, h6.2]
    all_goals
      intro h
      have h5 := (min_le_right δ (min η θ)).trans (min_le_right η θ)
      linarith
  let w : ℝ → ℝ := fun s => (r s - ε) * (2 * s - 1)
  let m : ℝ × ℝ → ℝ := fun q =>
    1 / 2 + ε * q.2 + max (min 0 (w q.1)) (min (max 0 (w q.1)) ((r q.1 - ε) * q.2))
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      min (1 / 2) (f (middleShift c s)) - 2 * ε ≤ m (s, u) ∧
      m (s, u) ≤ max (1 / 2) (f (middleShift c s)) + 2 * ε := fun s hs u hu => by
    have h2 : f (middleShift c s) = 1 / 2 + w s + ε * (2 * s - 1) := by
      rw [hfr s hs]
      ring
    have h3 := mul_le_mul_of_nonneg_left hu.1 hε.le
    have h4 := mul_le_mul_of_nonneg_left hu.2 hε.le
    have h5 := mul_le_mul_of_nonneg_left hs.1 hε.le
    have h6 := mul_le_mul_of_nonneg_left hs.2 hε.le
    have h7 := min_le_left (1 / 2) (f (middleShift c s))
    have h8 := min_le_right (1 / 2) (f (middleShift c s))
    have h9 := le_max_left (1 / 2) (f (middleShift c s))
    have h10 := le_max_right (1 / 2) (f (middleShift c s))
    constructor
    · rcases min_choice 0 (w s) with h | h
      all_goals
        have := le_max_left (min 0 (w s)) (min (max 0 (w s)) ((r s - ε) * u))
        simp only [m]
        linarith
    · have : max (min 0 (w s)) (min (max 0 (w s)) ((r s - ε) * u)) ≤ max 0 (w s) :=
        max_le (min_le_max) (min_le_left _ _)
      rcases max_choice 0 (w s) with h | h
      all_goals
        simp only [m]
        linarith
  have hrε : ContinuousOn (fun q : ℝ × ℝ => r q.1 - ε) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    (hr.comp continuousOn_fst fun q hq => hq.1).sub continuousOn_const
  refine ⟨middleShift c, m, hσ, hσm, hσ0, hσ1, ?_, ?_, fun q hq => ?_, fun s hs =>
    ⟨fun u u' h => ?_, ?_, ?_, fun u hu h => ?_⟩⟩
  · rw [middleShift]
    ring_nf
  · have hw : ContinuousOn (fun q : ℝ × ℝ => w q.1) (Icc 0 1 ×ˢ Icc (-1) 1) :=
      hrε.mul (by fun_prop)
    exact (by fun_prop : ContinuousOn (fun q : ℝ × ℝ => 1 / 2 + ε * q.2) _).add
      ((continuousOn_const.inf hw).sup ((continuousOn_const.sup hw).inf
        (hrε.mul continuousOn_snd)))
  · obtain ⟨h2, h3⟩ := hm q.1 hq.1 q.2 hq.2
    obtain ⟨h4, h5⟩ := hεf _ (hσI hq.1)
    constructor
    · refine lt_of_lt_of_le (sub_pos.2 (lt_min ?_ h4)) h2
      linarith
    · refine h3.trans_lt ?_
      rw [← lt_sub_iff_add_lt]
      exact max_lt (by linarith) (by linarith)
  · have h2 := mul_lt_mul_of_pos_left h hε
    have h3 := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 (hεr s hs))
    exact add_lt_add_of_lt_of_le (by linarith) (max_le_max le_rfl (min_le_min le_rfl h3))
  · simp [m]
  · simp only [m]
    rw [hfr s hs, show (r s - ε) * (2 * s - 1) = w s from rfl, min_eq_right (le_max_right _ _),
      max_eq_right (min_le_right _ _)]
    ring
  · obtain ⟨h2, h3⟩ := hm s hs u hu
    rw [← h] at hεp
    rcases hεp with h4 | h4
    · exact absurd h2 (by linarith)
    · exact absurd h3 (by linarith)

end StatementNotions.AbstractOpenBook
