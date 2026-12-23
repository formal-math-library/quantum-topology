import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Field.Periodic

/-!
# Splicing two periodic curves with two caps

Two curves of period one are cut at the parameters `1/16` and `3/16` and their long parts are
joined by two caps of length `1/16`, all at one speed.

## Main definitions

* `Canon.bandSplice`: the spliced curve, of period one.

## Main results

* `Canon.bandSplice_cases`: near each parameter it is one of the four pieces.
* `Canon.contDiff_bandSplice`: it is smooth when the pieces agree near the joins.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

variable {X : Type*} (a b c d : ℝ → X)

/-- The four pieces in succession on `[0, 15/8]`. -/
def spliceRaw (τ : ℝ) : X :=
  if τ ≤ 7 / 8 then a (τ + 3 / 16)
  else if τ ≤ 15 / 16 then c (τ - 7 / 8)
  else if τ ≤ 29 / 16 then b (τ - 3 / 4)
  else d (τ - 29 / 16)

/-- The curve of period one that follows `a`, the cap `c`, then `b` and the cap `d`. -/
def bandSplice : ℝ → X :=
  periodicContinuation one_pos fun t => spliceRaw a b c d (15 / 8 * t)

/-- Near the parameter `t` the function `s` is the piece `f` at the parameter `u ∈ [lo, hi)`, which
is at the distance `off` from the position of `t` in the period. -/
def IsSpliceGerm (s f : ℝ → X) (lo hi off t u : ℝ) : Prop :=
  u ∈ Ico lo hi ∧ 15 / 8 * Int.fract t = u + off ∧
    s =ᶠ[𝓝 t] fun x => f (u + 15 / 8 * (x - t))

variable {a b c d}

lemma IsSpliceGerm.apply_eq {s f : ℝ → X} {lo hi off t u : ℝ}
    (h : IsSpliceGerm s f lo hi off t u) : s t = f u := by
  simpa using h.2.2.eq_of_nhds

/-- The agreement of the pieces near the four joins. -/
structure AreSpliceable (a b c d : ℝ → X) : Prop where
  periodic_left : Periodic a 1
  periodic_right : Periodic b 1
  left_cap : ∀ u, |u| ≤ 1 / 64 → a (1 / 16 + u) = c u
  cap_right : ∀ u, |u| ≤ 1 / 64 → c (1 / 16 + u) = b (3 / 16 + u)
  right_cap : ∀ u, |u| ≤ 1 / 64 → b (1 / 16 + u) = d u
  cap_left : ∀ u, |u| ≤ 1 / 64 → d (1 / 16 + u) = a (3 / 16 + u)

lemma bandSplice_periodic : Periodic (bandSplice a b c d) 1 :=
  periodicContinuation_periodic one_pos _

/-- The values at the two ends of the period agree. -/
lemma AreSpliceable.eventually_wrap (h : AreSpliceable a b c d) :
    ∀ᶠ t : ℝ in 𝓝 0, spliceRaw a b c d (15 / 8 * (t + 1)) = spliceRaw a b c d (15 / 8 * t) := by
  filter_upwards [Ioo_mem_nhds (show -(1 / 256 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 256 by norm_num)] with t ⟨h0, h1⟩
  rw [spliceRaw, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), spliceRaw,
    if_pos (by linarith), show 15 / 8 * (t + 1) - 29 / 16 = 1 / 16 + 15 / 8 * t by ring,
    h.cap_left _ (abs_le.2 ⟨by linarith, by linarith⟩), add_comm]

/-- Near each parameter the spliced curve is one of the pieces. -/
theorem bandSplice_cases (h : AreSpliceable a b c d) (t : ℝ) :
    (∃ u, IsSpliceGerm (bandSplice a b c d) a (3 / 16) (17 / 16) (-(3 / 16)) t u) ∨
    (∃ u, IsSpliceGerm (bandSplice a b c d) c 0 (1 / 16) (7 / 8) t u) ∨
    (∃ u, IsSpliceGerm (bandSplice a b c d) b (3 / 16) (17 / 16) (3 / 4) t u) ∨
    (∃ u, IsSpliceGerm (bandSplice a b c d) d 0 (1 / 16) (29 / 16) t u) := by
  set y := Int.fract t
  have y0 : 0 ≤ y := Int.fract_nonneg t
  have y1 : y < 1 := Int.fract_lt_one t
  have hraw : bandSplice a b c d =ᶠ[𝓝 t]
      fun x => spliceRaw a b c d (15 / 8 * y + 15 / 8 * (x - t)) := by
    have hc : Tendsto (fun x : ℝ => x - (⌊t⌋ : ℝ)) (𝓝 t) (𝓝 y) :=
      (continuous_id.sub continuous_const).tendsto t
    filter_upwards
      [hc.eventually
        (periodicContinuation_eventuallyEq (f := fun t => spliceRaw a b c d (15 / 8 * t))
      one_pos h.eventually_wrap
      ⟨y0, y1⟩)] with x hx
    have e : bandSplice a b c d (x - (⌊t⌋ : ℤ) * 1) = bandSplice a b c d x :=
      bandSplice_periodic.sub_int_mul_eq _
    rw [mul_one] at e
    rw [← e]
    refine hx.trans (congrArg (spliceRaw a b c d) ?_)
    have : y = t - ⌊t⌋ := rfl
    rw [this]
    ring
  have hlim : Tendsto (fun x : ℝ => 15 / 8 * y + 15 / 8 * (x - t)) (𝓝 t) (𝓝 (15 / 8 * y)) := by
    have : Continuous fun x : ℝ => 15 / 8 * y + 15 / 8 * (x - t) := by fun_prop
    exact this.tendsto' t _ (by ring)
  rcases lt_or_ge (15 / 8 * y) (7 / 8) with h1 | h1
  · refine .inl ⟨15 / 8 * y + 3 / 16, ⟨by linarith, by linarith⟩, by ring, hraw.trans ?_⟩
    filter_upwards [hlim.eventually (eventually_lt_nhds h1)] with x hx
    rw [spliceRaw, if_pos hx.le]
    ring_nf
  rcases lt_or_ge (15 / 8 * y) (15 / 16) with h2 | h2
  · refine .inr (.inl ⟨15 / 8 * y - 7 / 8, ⟨by linarith, by linarith⟩, by ring, hraw.trans ?_⟩)
    filter_upwards [hlim.eventually (eventually_lt_nhds h2),
      hlim.eventually (eventually_gt_nhds (show 7 / 8 - 1 / 64 < 15 / 8 * y by linarith))]
      with x hx hx'
    rw [spliceRaw]
    rcases le_or_gt (15 / 8 * y + 15 / 8 * (x - t)) (7 / 8) with hl | hl
    · rw [if_pos hl, show 15 / 8 * y + 15 / 8 * (x - t) + 3 / 16 =
        1 / 16 + (15 / 8 * y - 7 / 8 + 15 / 8 * (x - t)) + 1 by ring, h.periodic_left,
        h.left_cap _ (abs_le.2 ⟨by linarith, by linarith⟩)]
    · rw [if_neg hl.not_ge, if_pos hx.le]
      ring_nf
  rcases lt_or_ge (15 / 8 * y) (29 / 16) with h3 | h3
  · refine .inr (.inr (.inl ⟨15 / 8 * y - 3 / 4, ⟨by linarith, by linarith⟩, by ring,
      hraw.trans ?_⟩))
    filter_upwards [hlim.eventually (eventually_lt_nhds h3),
      hlim.eventually (eventually_gt_nhds (show 15 / 16 - 1 / 64 < 15 / 8 * y by linarith))]
      with x hx hx'
    rw [spliceRaw, if_neg (by linarith)]
    rcases le_or_gt (15 / 8 * y + 15 / 8 * (x - t)) (15 / 16) with hl | hl
    · rw [if_pos hl, show 15 / 8 * y + 15 / 8 * (x - t) - 7 / 8 =
        1 / 16 + (15 / 8 * y - 15 / 16 + 15 / 8 * (x - t)) by ring,
        h.cap_right _ (abs_le.2 ⟨by linarith, by linarith⟩)]
      ring_nf
    · rw [if_neg hl.not_ge, if_pos hx.le]
      ring_nf
  · refine .inr (.inr (.inr ⟨15 / 8 * y - 29 / 16, ⟨by linarith, by linarith⟩, by ring,
      hraw.trans ?_⟩))
    filter_upwards [hlim.eventually
      (eventually_gt_nhds (show 29 / 16 - 1 / 64 < 15 / 8 * y by linarith))] with x hx'
    rw [spliceRaw, if_neg (by linarith), if_neg (by linarith)]
    rcases le_or_gt (15 / 8 * y + 15 / 8 * (x - t)) (29 / 16) with hl | hl
    · rw [if_pos hl, show 15 / 8 * y + 15 / 8 * (x - t) - 3 / 4 =
        1 / 16 + (15 / 8 * y - 29 / 16 + 15 / 8 * (x - t)) + 1 by ring, h.periodic_right,
        h.right_cap _ (by
          rw [abs_le]
          constructor <;> linarith)]
    · rw [if_neg hl.not_ge]
      ring_nf

/-- Every point of the long part of the first curve is a point of the spliced one. -/
lemma bandSplice_left {u : ℝ} (hu : u ∈ Ico (3 / 16 : ℝ) (17 / 16)) :
    bandSplice a b c d (8 / 15 * (u - 3 / 16)) = a u := by
  obtain ⟨u0, u1⟩ := hu
  rw [bandSplice, periodicContinuation_eq one_pos _ ⟨by linarith, by linarith⟩, spliceRaw,
    if_pos (by linarith)]
  ring_nf

/-- Every point of the long part of the second curve is a point of the spliced one. -/
lemma AreSpliceable.bandSplice_right (h : AreSpliceable a b c d) {u : ℝ}
    (hu : u ∈ Ico (3 / 16 : ℝ) (17 / 16)) :
    bandSplice a b c d (8 / 15 * (u + 3 / 4)) = b u := by
  obtain ⟨u0, u1⟩ := hu
  rw [bandSplice, periodicContinuation_eq one_pos _ ⟨by linarith, by linarith⟩, spliceRaw,
    if_neg (by linarith)]
  rcases u0.eq_or_lt with rfl | hlt
  · rw [if_pos (by norm_num)]
    convert h.cap_right 0 (by norm_num) using 2 <;> norm_num
  · rw [if_neg (by linarith), if_pos (by linarith)]
    ring_nf

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b c d : ℝ → F}

/-- The spliced curve is smooth. -/
theorem contDiff_bandSplice (h : AreSpliceable a b c d) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (bandSplice a b c d) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have aux : ∀ {f : ℝ → F} {lo hi off u : ℝ}, ContDiff ℝ ∞ f →
      IsSpliceGerm (bandSplice a b c d) f lo hi off t u →
        ContDiffAt ℝ ∞ (bandSplice a b c d) t := fun hf hg =>
    ((hf.comp (contDiff_const.add (contDiff_const.mul
      (contDiff_id.sub contDiff_const)))).contDiffAt).congr_of_eventuallyEq hg.2.2
  rcases bandSplice_cases h t with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  exacts [aux ha hu, aux hc hu, aux hb hu, aux hd hu]

end Canon

end
