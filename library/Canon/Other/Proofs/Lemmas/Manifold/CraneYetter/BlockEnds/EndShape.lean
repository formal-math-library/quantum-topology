import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Layout.Reversal
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockWaypoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The shape of the cores of the last stages

Seen from either of its ends, the core of a tube of the last stages leaves its node in the ray to
its strand, comes down at the strand, passes to its layer, and turns into its course at its depth.
These are linear conditions on a curve and its velocity, so they hold between two curves that have
them, and they make shadows regular and let cores meet only at nodes.

## Main definitions

* `Canon.CraneYetter.EndShaped`: the conditions.

## Main results

* `Canon.CraneYetter.EndShaped.mix`: they are convex;
* `Canon.CraneYetter.EndShaped.shadow_regular`, `meet`: what they give.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The time from an end. -/
def timeFrom (e : Bool) (x : ℝ) : ℝ := if e then 16 - x else x

/-- The share of the way from a node to the strand, measured along the row. -/
def legShare (p : Fin 5 × Fin 4) (P : E) : ℝ := (P 0 - 16 * (p.1 : ℕ)) / (strandPlace p.2).1

/-- The parts of the shape of a core seen from one end, at a time `x` from it, with `P` the point
and `c` the velocity away from the end. -/
structure IsEndPart (j : Fin 10) (e : Bool) (x : ℝ) (P c : E) : Prop where
  /-- On the ray to the strand. -/
  leg : x ≤ 5 / 2 → P 2 = -39 / 2000 + legShare (arcEnd true j e) P *
      ((strandPlace (arcEnd true j e).2).2 + 39 / 2000) ∧
    legShare (arcEnd true j e) P ∈ Icc (0 : ℝ) 1 ∧
    (0 < x → 0 < legShare (arcEnd true j e) P) ∧
    (3 / 2 ≤ x → legShare (arcEnd true j e) P = 1) ∧
    227 / 10 ≤ P 1 ∧ (x ≤ 3 / 2 → 232 / 10 < P 1) ∧
    0 < 3 / 75 * (c 0 / (strandPlace (arcEnd true j e).2).1) - c 1
  /-- At the strand, passing to the layer. -/
  upper : x ∈ Icc (5 / 2) (9 / 2) →
    P 0 = (courseFrom j e).start ∧ P 1 ∈ Icc (21 : ℝ) (232 / 10)
  /-- At the strand, in the layer. -/
  upright : x ∈ Icc (9 / 2) (13 / 2) → P 0 = (courseFrom j e).start ∧
    P 1 ∈ Icc (45 / 2 - (courseFrom j e).depth - 1 / 2) 22 ∧ P 2 = (courseFrom j e).layer
  /-- On the first half of the course. -/
  course : x ∈ Icc (13 / 2) 8 → P 0 ∈ uIcc (courseFrom j e).start (courseFrom j e).finish ∧
    P 1 ∈ Icc (45 / 2 - (courseFrom j e).depth - 1 / 2) (45 / 2 - (courseFrom j e).depth + 1 / 2) ∧
    P 2 = (courseFrom j e).layer
  /-- It advances. -/
  descent : x ∈ Icc (3 / 2) 8 → 0 < sideSign (courseFrom j e).right * c 0 - c 1
  /-- On the course it does not go back. -/
  advance : x ∈ Icc (13 / 2) 8 → 0 ≤ sideSign (courseFrom j e).right * c 0
  /-- Round the middle it goes on to the other end. -/
  middle : x ∈ Icc (15 / 2) 8 → 0 < sideSign (courseFrom j e).right * c 0

/-- Ten curves with their velocities have the shape of the cores of the last stages. -/
structure EndShaped (γ c : Fin 10 → ℝ → E) : Prop where
  hasDerivAt : ∀ j x, HasDerivAt (γ j) (c j x) x
  part : ∀ j e, ∀ x ∈ Icc (0 : ℝ) 8,
    IsEndPart j e x (γ j (timeFrom e x)) ((if e then -1 else 1 : ℝ) • c j (timeFrom e x))

theorem strandPlace_fst_ne_zero (m : Fin 4) : (strandPlace m).1 ≠ 0 := by
  fin_cases m <;> norm_num [strandPlace]

/-- The rays to different strands of a finger only meet at the node. -/
theorem eq_zero_of_legShare {m m' : Fin 4} (h : m ≠ m') {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h1 : r * (strandPlace m).1 = r' * (strandPlace m').1)
    (h2 : r * ((strandPlace m).2 + 39 / 2000) = r' * ((strandPlace m').2 + 39 / 2000)) :
    r = 0 ∧ r' = 0 := by
  fin_cases m <;> fin_cases m' <;> simp [strandPlace] at h h1 h2 ⊢ <;> constructor <;> linarith

namespace IsEndPart

variable {j : Fin 10} {e : Bool} {x : ℝ} {P P' c c' : E}

/-- The conditions are convex. -/
theorem mix (h : IsEndPart j e x P c) (h' : IsEndPart j e x P' c') {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : IsEndPart j e x ((1 - v) • P + v • P') ((1 - v) • c + v • c') := by
  obtain ⟨v0, v1⟩ := hv
  have w0 : 0 ≤ 1 - v := by linarith
  have hu : ∀ {s : Set ℝ}, Convex ℝ s → ∀ {a b : ℝ}, a ∈ s → b ∈ s → (1 - v) * a + v * b ∈ s :=
    fun {s} hs {a b} ha hb => convex_iff_add_mem.1 hs ha hb w0 v0 (by ring)
  have hS : legShare (arcEnd true j e) ((1 - v) • P + v • P') =
      (1 - v) * legShare (arcEnd true j e) P + v * legShare (arcEnd true j e) P' := by
    simp [legShare]; ring
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - v) * a + v * b := fun ha hb =>
    hu (convex_Ioi 0) ha hb
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_,
    fun hx => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.leg hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h'.leg hx
    rw [hS]
    refine ⟨?_, hu (convex_Icc 0 1) a2 b2, fun h0 => hpos (a3 h0) (b3 h0), fun h0 => ?_, ?_,
      fun h0 => ?_, ?_⟩
    · simp [a1, b1]; ring
    · rw [a4 h0, b4 h0]; ring
    · simpa using hu (convex_Ici (227 / 10 : ℝ)) a5 b5
    · simpa using hu (convex_Ioi (232 / 10 : ℝ)) (a6 h0) (b6 h0)
    · refine lt_of_lt_of_eq (hpos a7 b7) ?_
      simp
      ring
  · obtain ⟨a1, a2⟩ := h.upper hx
    obtain ⟨b1, b2⟩ := h'.upper hx
    exact ⟨by simp [a1, b1]; ring, by simpa using hu (convex_Icc _ _) a2 b2⟩
  · obtain ⟨a1, a2, a3⟩ := h.upright hx
    obtain ⟨b1, b2, b3⟩ := h'.upright hx
    exact ⟨by simp [a1, b1]; ring, by simpa using hu (convex_Icc _ _) a2 b2,
      by simp [a3, b3]; ring⟩
  · obtain ⟨a1, a2, a3⟩ := h.course hx
    obtain ⟨b1, b2, b3⟩ := h'.course hx
    exact ⟨by simpa using hu (convex_uIcc _ _) a1 b1, by simpa using hu (convex_Icc _ _) a2 b2,
      by simp [a3, b3]; ring⟩
  · refine lt_of_lt_of_eq (hpos (h.descent hx) (h'.descent hx)) ?_
    simp
    ring
  · refine le_of_le_of_eq (hu (convex_Ici 0) (h.advance hx) (h'.advance hx)) ?_
    simp
    ring
  · refine lt_of_lt_of_eq (hpos (h.middle hx) (h'.middle hx)) ?_
    simp
    ring

end IsEndPart

namespace EndShaped

variable {γ c : Fin 10 → ℝ → E}

theorem mix (h : EndShaped γ c) {γ' c' : Fin 10 → ℝ → E} (h' : EndShaped γ' c') {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : EndShaped (fun j x => (1 - v) • γ j x + v • γ' j x)
      (fun j x => (1 - v) • c j x + v • c' j x) := by
  refine ⟨fun j x =>
    ((h.hasDerivAt j x).fun_const_smul _).fun_add ((h'.hasDerivAt j x).fun_const_smul _),
    fun j e x hx => ?_⟩
  have := (h.part j e x hx).mix (h'.part j e x hx) hv
  simpa [smul_comm (1 - v), smul_comm v, smul_add] using this

/-- Every time is one from an end within the first half. -/
theorem exists_timeFrom {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    ∃ e, ∃ y ∈ Icc (0 : ℝ) 8, x = timeFrom e y := by
  rcases le_total x 8 with h | h
  · exact ⟨false, x, ⟨hx.1, h⟩, rfl⟩
  · exact ⟨true, 16 - x, ⟨by linarith [hx.2], by linarith⟩, by simp [timeFrom]⟩

theorem shadow_regular (h : EndShaped γ c) (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    c j x 0 ≠ 0 ∨ c j x 1 ≠ 0 := by
  obtain ⟨e, y, hy, rfl⟩ := exists_timeFrom hx
  by_contra! hc
  rcases le_total y (3 / 2) with h' | h'
  · have := ((h.part j e y hy).leg (by linarith)).2.2.2.2.2.2
    cases e <;> simp [hc] at this
  · have := (h.part j e y hy).descent ⟨h', hy.2⟩
    cases e <;> simp [hc] at this

/-- The derivative of a linear function of the curve seen from an end. -/
private theorem hasDerivAt_from (h : EndShaped γ c) (j : Fin 10) (e : Bool) (a b : ℝ) (y : ℝ) :
    HasDerivAt (fun x => a * γ j (timeFrom e x) 0 + b * γ j (timeFrom e x) 1)
      (a * ((if e then -1 else 1 : ℝ) • c j (timeFrom e y)) 0 +
        b * ((if e then -1 else 1 : ℝ) • c j (timeFrom e y)) 1) y := by
  have hd : HasDerivAt (fun x => γ j (timeFrom e x))
      ((if e then -1 else 1 : ℝ) • c j (timeFrom e y)) y := by
    cases e
    · simpa [timeFrom] using h.hasDerivAt j y
    · simpa [timeFrom, Function.comp_def] using
        (h.hasDerivAt j (16 - y)).scomp y ((hasDerivAt_id y).const_sub 16)
  have hp : ∀ i, HasDerivAt (fun x => γ j (timeFrom e x) i)
      (((if e then -1 else 1 : ℝ) • c j (timeFrom e y)) i) y := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt y hd
  exact ((hp 0).const_mul a).add ((hp 1).const_mul b)

private theorem strictMonoOn_from (h : EndShaped γ c) (j : Fin 10) (e : Bool) (a b : ℝ) {l r : ℝ}
    (hpos : ∀ y ∈ Ioo l r, 0 < a * ((if e then -1 else 1 : ℝ) • c j (timeFrom e y)) 0 +
      b * ((if e then -1 else 1 : ℝ) • c j (timeFrom e y)) 1) :
    StrictMonoOn (fun x => a * γ j (timeFrom e x) 0 + b * γ j (timeFrom e x) 1) (Icc l r) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun y _ => (hasDerivAt_from h j e a b y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_from h j e a b y).hasDerivWithinAt)
    fun y hy => hpos y (by rwa [interior_Icc] at hy)

private theorem monotoneOn_course (h : EndShaped γ c) (j : Fin 10) (e : Bool) :
    MonotoneOn (fun x => sideSign (courseFrom j e).right * γ j (timeFrom e x) 0)
      (Icc (13 / 2) 8) := by
  have hd := fun y => hasDerivAt_from h j e (sideSign (courseFrom j e).right) 0 y
  have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (13 / 2 : ℝ) 8)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt)
    fun y hy => by
      rw [interior_Icc] at hy
      simpa using (h.part j e y ⟨by linarith [hy.1], hy.2.le⟩).advance ⟨hy.1.le, hy.2.le⟩
  simpa using this

/-- Before the middle the course has not reached it. -/
private theorem course_lt_middle (h : EndShaped γ c) (j : Fin 10) (e : Bool) {x : ℝ}
    (hx : x ∈ Ico (13 / 2) 8) :
    sideSign (courseFrom j e).right * γ j (timeFrom e x) 0 <
      sideSign (courseFrom j e).right * γ j (timeFrom e 8) 0 := by
  have hs := strictMonoOn_from h j e (sideSign (courseFrom j e).right) 0 (l := 15 / 2) (r := 8)
    fun y hy => by
      simpa using (h.part j e y ⟨by linarith [hy.1], hy.2.le⟩).middle ⟨hy.1.le, hy.2.le⟩
  have hm : x ≤ max x (15 / 2) := le_max_left _ _
  refine (monotoneOn_course h j e ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hm,
    max_le hx.2.le (by norm_num)⟩ hm).trans_lt ?_
  simpa using hs ⟨le_max_right _ _, max_le hx.2.le (by norm_num)⟩
    (right_mem_Icc.2 (by norm_num)) (max_lt hx.2 (by norm_num))

/-- A core seen from one end is injective up to the middle. -/
theorem injOn (h : EndShaped γ c) (j : Fin 10) (e : Bool) :
    InjOn (fun x => γ j (timeFrom e x)) (Icc 0 8) := by
  have leg := strictMonoOn_from h j e (3 / 75 / (strandPlace (arcEnd true j e).2).1) (-1) (l := 0)
    (r := 5 / 2) fun y hy => by
      refine lt_of_lt_of_eq
        ((h.part j e y ⟨hy.1.le, by linarith [hy.2]⟩).leg hy.2.le).2.2.2.2.2.2 ?_
      ring
  have desc := strictMonoOn_from h j e (sideSign (courseFrom j e).right) (-1) (l := 3 / 2) (r := 8)
    fun y hy => by
      refine lt_of_lt_of_eq
        ((h.part j e y ⟨by linarith [hy.1], hy.2.le⟩).descent ⟨hy.1.le, hy.2.le⟩) ?_
      ring
  intro x hx y hy he
  simp only at he
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx he.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne (Ne.symm hne))
  rcases le_or_gt y (5 / 2) with hy' | hy'
  · exact (leg ⟨hx.1, by linarith⟩ ⟨hy.1, hy'⟩ hlt).ne (by simp [he])
  rcases le_or_gt (3 / 2) x with hx' | hx'
  · exact (desc ⟨hx', hx.2⟩ ⟨by linarith, hy.2⟩ hlt).ne (by simp [he])
  have hP := ((h.part j e x hx).leg (by linarith)).2.2.2.2.2.1 hx'.le
  rw [he] at hP
  rcases le_or_gt y (9 / 2) with h1 | h1
  · linarith [((h.part j e y hy).upper ⟨hy'.le, h1⟩).2.2]
  rcases le_or_gt y (13 / 2) with h2 | h2
  · linarith [((h.part j e y hy).upright ⟨h1.le, h2⟩).2.1.2]
  · linarith [((h.part j e y hy).course ⟨h2.le, hy.2⟩).2.1.2, (courseFrom j e).three_le_depth]

/-- Up to `13/2` from an end a core is on the ray to its strand or at the strand below. -/
private theorem fst_of_le (h : EndShaped γ c) (j : Fin 10) (e : Bool) {x : ℝ}
    (hx : x ∈ Icc (3 / 2) (13 / 2)) : γ j (timeFrom e x) 0 = slotPlace (arcEnd true j e) := by
  have hp := h.part j e x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← courseFrom_start]
  rcases le_total x (5 / 2) with h1 | h1
  · have := (hp.leg h1).2.2.2.1 hx.1
    rw [legShare, div_eq_one_iff_eq (strandPlace_fst_ne_zero _)] at this
    rw [courseFrom_start, slotPlace]
    linarith
  rcases le_total x (9 / 2) with h2 | h2
  · exact (hp.upper ⟨h1, h2⟩).1
  · exact (hp.upright ⟨h2, hx.2⟩).1

private theorem slotRank_injective : Function.Injective slotRank := by decide

private theorem arcEnd_ne {i j : Fin 10} {e e' : Bool} (h : (i, e) ≠ (j, e')) :
    arcEnd true i e ≠ arcEnd true j e' := fun he => h ((bijective_arcEnd true).injective he)

private theorem slotPlace_ne {p q : Fin 5 × Fin 4} (h : p ≠ q) : slotPlace p ≠ slotPlace q :=
    fun e => by
  have := abs_slotPlace_sub (slotRank_injective.ne h)
  rw [e, sub_self, abs_zero] at this
  linarith

/-- Two cores seen from different ends meet only at a common node or, if they are one, at the
middle. -/
theorem meet_half (h : EndShaped γ c) {i j : Fin 10} {e e' : Bool} (hne : (i, e) ≠ (j, e'))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 8) (hy : y ∈ Icc (0 : ℝ) 8)
    (he : γ i (timeFrom e x) = γ j (timeFrom e' y)) :
    (arcEnd true i e).1 = (arcEnd true j e').1 ∧ x = 0 ∧ y = 0 ∨ i = j ∧ x = 8 ∧ y = 8 := by
  wlog hle : x ≤ y generalizing i j e e' x y
  · rcases this hne.symm hy hx he.symm (le_of_not_ge hle) with ⟨a, b, c⟩ | ⟨a, b, c⟩
    exacts [.inl ⟨a.symm, c, b⟩, .inr ⟨a.symm, c, b⟩]
  have hsl := slotPlace_ne (arcEnd_ne hne)
  have hp := h.part i e x hx
  have hq := h.part j e' y hy
  rcases le_or_gt y (13 / 2) with hy1 | hy1
  · -- the two are on legs or at strands
    rcases le_or_gt (3 / 2) x with hx1 | hx1
    · exact absurd ((fst_of_le h i e ⟨hx1, by linarith⟩).symm.trans
        (he ▸ fst_of_le h j e' ⟨by linarith, hy1⟩)) hsl
    rcases le_or_gt y (5 / 2) with hy2 | hy2
    · obtain ⟨a1, a2, a3, -⟩ := hp.leg (by linarith)
      obtain ⟨b1, b2, b3, -⟩ := hq.leg hy2
      rw [he] at a1 a2 a3
      set P := γ j (timeFrom e' y)
      have ha : legShare (arcEnd true i e) P * (strandPlace (arcEnd true i e).2).1 =
          P 0 - 16 * ((arcEnd true i e).1 : ℕ) :=
        div_mul_cancel₀ _ (strandPlace_fst_ne_zero _)
      have hb : legShare (arcEnd true j e') P * (strandPlace (arcEnd true j e').2).1 =
          P 0 - 16 * ((arcEnd true j e').1 : ℕ) :=
        div_mul_cancel₀ _ (strandPlace_fst_ne_zero _)
      rcases eq_or_ne (arcEnd true i e).1 (arcEnd true j e').1 with hk | hk
      · left
        have hm : (arcEnd true i e).2 ≠ (arcEnd true j e').2 := fun hm =>
          arcEnd_ne hne (Prod.ext hk hm)
        rw [hk] at ha
        obtain ⟨r0, r0'⟩ := eq_zero_of_legShare hm a2.1 b2.1 (ha.trans hb.symm) (by linarith)
        refine ⟨hk, le_antisymm (not_lt.1 fun hpos => ?_) hx.1,
          le_antisymm (not_lt.1 fun hpos => ?_) hy.1⟩
        · linarith [a3 hpos]
        · linarith [b3 hpos]
      · exfalso
        have key : ∀ (p : Fin 5 × Fin 4) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
            |r * (strandPlace p.2).1| ≤ 5 := fun p r hr => by
          rw [abs_mul, abs_of_nonneg hr.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans
            ((abs_strandPlace_le p.2).1.trans (by norm_num))
        obtain ⟨u1, u2⟩ := abs_le.1 (key (arcEnd true i e) _ a2)
        obtain ⟨v1, v2⟩ := abs_le.1 (key (arcEnd true j e') _ b2)
        rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hk) with hl | hl
        · have : (((arcEnd true i e).1 : ℕ) : ℝ) + 1 ≤ ((arcEnd true j e').1 : ℕ) := by
            exact_mod_cast hl
          linarith
        · have : (((arcEnd true j e').1 : ℕ) : ℝ) + 1 ≤ ((arcEnd true i e).1 : ℕ) := by
            exact_mod_cast hl
          linarith
    · exfalso
      have hP := (hp.leg (by linarith)).2.2.2.2.2.1 hx1.le
      rw [he] at hP
      rcases le_or_gt y (9 / 2) with h1 | h1
      · linarith [(hq.upper ⟨hy2.le, h1⟩).2.2]
      · linarith [(hq.upright ⟨h1.le, hy1⟩).2.1.2]
  · -- the second is on its course
    obtain ⟨q0, q1, q2⟩ := hq.course ⟨hy1.le, hy.2⟩
    rw [courseFrom_depth] at q1
    rcases le_or_gt x (13 / 2) with hx1 | hx1
    · rcases le_or_gt x (5 / 2) with hx2 | hx2
      · exfalso
        have hP := (hp.leg hx2).2.2.2.2.1
        rw [he] at hP
        have : (0 : ℝ) ≤ layoutRank j := Nat.cast_nonneg _
        linarith [q1.2]
      rcases le_or_gt x (9 / 2) with hx3 | hx3
      · exfalso
        have hP := (hp.upper ⟨hx2.le, hx3⟩).2.1
        rw [he] at hP
        have : (0 : ℝ) ≤ layoutRank j := Nat.cast_nonneg _
        linarith [q1.2]
      obtain ⟨p0, p1, p2⟩ := hp.upright ⟨hx3.le, hx1⟩
      rw [courseFrom_depth] at p1
      rw [he, courseFrom_start] at p0
      rw [he] at p1 p2
      exfalso
      rcases eq_or_ne i j with rfl | hij
      · obtain rfl : e = !e' := by cases e <;> cases e' <;> simp_all
        have m1 := monotoneOn_course h i e' ⟨hy1.le, hy.2⟩ ⟨by norm_num, le_rfl⟩ hy.2
        have m2 := course_lt_middle h i (!e') (x := 13 / 2) ⟨le_rfl, by norm_num⟩
        have p3 := fst_of_le h i (!e') (x := 13 / 2) ⟨by norm_num, le_rfl⟩
        have hs : sideSign (courseFrom i (!e')).right = -sideSign (courseFrom i e').right := by
          cases e' <;> simp [sideSign_courseFrom]
        simp only [hs, p3, show timeFrom (!e') 8 = timeFrom e' 8 by
          cases e' <;> norm_num [timeFrom]] at m1 m2
        rw [← p0] at m2
        linarith
      rcases (layoutRank_injective.ne hij).lt_or_gt with hr | hr
      · have : (layoutRank i : ℝ) + 1 ≤ layoutRank j := by exact_mod_cast hr
        linarith [p1.1, q1.2]
      · rw [courseFrom_start, courseFrom_finish, mem_uIcc] at q0
        have hb : min (slotRank (arcEnd true j false)) (slotRank (arcEnd true j true)) <
              slotRank (arcEnd true i e) ∧
            slotRank (arcEnd true i e) <
              max (slotRank (arcEnd true j false)) (slotRank (arcEnd true j true)) := by
          have d1 := slotRank_end_ne i j e false hij
          have d2 := slotRank_end_ne i j e true hij
          replace q0 : slotPlace (arcEnd true j false) ≤ γ j (timeFrom e' y) 0 ∧
                γ j (timeFrom e' y) 0 ≤ slotPlace (arcEnd true j true) ∨
              slotPlace (arcEnd true j true) ≤ γ j (timeFrom e' y) 0 ∧
                γ j (timeFrom e' y) 0 ≤ slotPlace (arcEnd true j false) := by
            cases e'
            · exact q0
            · exact q0.symm
          have a : ∀ q, slotRank (arcEnd true i e) < slotRank q →
              γ j (timeFrom e' y) 0 < slotPlace q := fun q hq => by
            rw [p0]; linarith [slotPlace_add_le hq]
          have b : ∀ q, slotRank q < slotRank (arcEnd true i e) →
              slotPlace q < γ j (timeFrom e' y) 0 := fun q hq => by
            rw [p0]; linarith [slotPlace_add_le hq]
          have key : ∀ u w, slotRank (arcEnd true i e) ≠ slotRank u →
              slotRank (arcEnd true i e) ≠ slotRank w →
              slotPlace u ≤ γ j (timeFrom e' y) 0 → γ j (timeFrom e' y) 0 ≤ slotPlace w →
              slotRank u < slotRank (arcEnd true i e) ∧ slotRank (arcEnd true i e) < slotRank w :=
            fun u w hu hw l r => ⟨hu.lt_or_gt.resolve_left fun h => (a u h).not_ge l,
              hw.lt_or_gt.resolve_right fun h => (b w h).not_ge r⟩
          rcases q0 with ⟨l, r⟩ | ⟨l, r⟩
          · obtain ⟨k1, k2⟩ := key _ _ d1 d2 l r
            omega
          · obtain ⟨k1, k2⟩ := key _ _ d2 d1 l r
            omega
        obtain ⟨cr, rfl, rfl, -⟩ := exists_crossing_of_between j i e hr hb
        rw [courseFrom_layer] at p2 q2
        have hz : layoutLayer (crossingDeep cr) = layoutLayer (crossingShallow cr) := by
          exact Int.cast_injective (p2.symm.trans q2)
        have := layoutLayer_crossing cr
        rcases crossing_pair cr with h' | h' <;> simp only [h', hz] at this <;>
          exact lt_irrefl _ this
    · rcases eq_or_ne i j with rfl | hij
      · obtain rfl : e = !e' := by cases e <;> cases e' <;> simp_all
        right
        have hs : sideSign (courseFrom i (!e')).right = -sideSign (courseFrom i e').right := by
          cases e' <;> simp [sideSign_courseFrom]
        have m1 := monotoneOn_course h i e'
        have m2 := monotoneOn_course h i (!e')
        have h8 : timeFrom (!e') 8 = timeFrom e' 8 := by cases e' <;> norm_num [timeFrom]
        have a := m1 ⟨hy1.le, hy.2⟩ ⟨by norm_num, le_rfl⟩ hy.2
        have b := m2 ⟨hx1.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
        simp only [hs, h8, he] at a b
        refine ⟨rfl, le_antisymm hx.2 (not_lt.1 fun hlt => ?_),
          le_antisymm hy.2 (not_lt.1 fun hlt => ?_)⟩
        · have := course_lt_middle h i (!e') ⟨hx1.le, hlt⟩
          simp only [hs, h8, he] at this
          linarith
        · have := course_lt_middle h i e' ⟨hy1.le, hlt⟩
          linarith
      · exfalso
        have p1 := (hp.course ⟨hx1.le, hx.2⟩).2.1
        rw [courseFrom_depth, he] at p1
        rcases (layoutRank_injective.ne hij).lt_or_gt with hr | hr
        · have : (layoutRank i : ℝ) + 1 ≤ layoutRank j := by exact_mod_cast hr
          linarith [p1.1, q1.2]
        · have : (layoutRank j : ℝ) + 1 ≤ layoutRank i := by exact_mod_cast hr
          linarith [q1.1, p1.2]

/-- The cores meet only at common nodes. -/
theorem meet (h : EndShaped γ c) (i j : Fin 10) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 16)
    (hy : y ∈ Icc (0 : ℝ) 16) (he : γ i x = γ j y) :
    i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
      x = endIndex e ∧ y = endIndex e' := by
  obtain ⟨e, a, ha, rfl⟩ := exists_timeFrom hx
  obtain ⟨e', b, hb, rfl⟩ := exists_timeFrom hy
  rcases eq_or_ne (i, e) (j, e') with hie | hie
  · cases hie
    exact .inl ⟨rfl, by rw [h.injOn i e ha hb he]⟩
  rcases h.meet_half hie ha hb he with ⟨hk, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨e, e', hk, by cases e <;> simp [timeFrom, endIndex],
      by cases e' <;> simp [timeFrom, endIndex]⟩
  · exact .inl ⟨rfl, by cases e <;> cases e' <;> norm_num [timeFrom]⟩

end EndShaped

end Canon.CraneYetter

end
