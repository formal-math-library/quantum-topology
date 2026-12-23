import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.RoundedCorners

/-!
# A knot that crosses itself once in straight coordinates

A knot in straight coordinates runs up through a small box and later crosses it level, with a bump
over the earlier strand. Rounding the corners gives the two smoothings: the earlier strand may
turn on into the later one, which cuts off the loop between them as a second knot, or it may turn
back and run through that loop in the other direction.

## Main definitions

* `Canon.PretzelTwoThree.IsSelfCrossing`
* `Canon.PretzelTwoThree.shortcut`, `Canon.PretzelTwoThree.cutLoop`,
  `Canon.PretzelTwoThree.turnBack`

## Main results

* `Canon.PretzelTwoThree.IsSelfCrossing.isStraightKnot_shortKnot`
* `Canon.PretzelTwoThree.IsSelfCrossing.isStraightKnot_loopKnot`
* `Canon.PretzelTwoThree.IsSelfCrossing.isStraightKnot_backKnot`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

variable {s : ℝ}

/-! ### The crossing -/

/-- A knot in straight coordinates that runs up through the box at `x` at the time `t₀`, crosses
it level at the later time `t₁` with a bump of the height `δ`, and otherwise stays away. -/
structure IsSelfCrossing (M : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) (δ s ρ t₀ t₁ : ℝ) (K J : ℤ) :
    Prop where
  knot : IsStraightKnot M
  avoids : AvoidsSides M
  add_one : ∀ t, M (t + 1) = M t + ((K : ℝ), (J : ℝ), 0)
  window : IsWindow x (-1) s δ
  scale : 2 * s ≤ ρ
  radius : 6 * ρ < 1
  le₁ : t₀ + 2 * ρ ≤ t₁
  lt₂ : t₁ + 2 * ρ < t₀ + 1
  vertical : ∀ t, |t - t₀| ≤ ρ → M t = x + (0, t - t₀, 0)
  level : ∀ t, |t - t₁| ≤ ρ → M t = x + (t - t₁, 0, δ * Skein.bend (((t - t₁) / s) ^ 2))
  exclusive : ∀ t, ∀ k l : ℤ, |(M t).1 + k - x.1| ≤ ρ → |(M t).2.1 + l - x.2.1| ≤ ρ →
    ∃ m : ℤ, |t - (t₀ + m)| ≤ ρ ∨ |t - (t₁ + m)| ≤ ρ

variable {M : ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ} {δ ρ t₀ t₁ : ℝ} {K J : ℤ}

/-- The earlier strand turns on into the later one. -/
def shortcut (M : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) (s t₀ t₁ : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  switchPath (t₀ - s) (t₀ + s) M (fun z => x + cornerPoint s 1 1 1 (z - t₀))
    fun z => M (z + (t₁ - t₀))

/-- The loop between the two crossings of the box. -/
def cutLoop (M : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) (s t₀ t₁ : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  switchPath (t₁ - s) (t₁ + s) M (fun z => x + cornerPoint s 1 1 (-1) (z - t₁))
    fun z => M (z - (t₁ - t₀))

/-- The earlier strand turns back and runs through the loop in the other direction. -/
def turnBack (M : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) (s t₀ t₁ : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  switchPath (t₀ - s) (t₀ + s) M (fun z => x + cornerPoint s (-1) 1 1 (z - t₀))
    (switchPath (t₁ - s) (t₁ + s) (fun z => M (t₀ + t₁ - z))
      (fun z => x + cornerPoint s 1 (-1) 1 (z - t₁)) M)

/-- The times outside the box in the period from `t₀ - ρ`. -/
def farTimes (s ρ t₀ t₁ : ℝ) : Set ℝ :=
  {z | z ∈ Ico (t₀ - ρ) (t₀ - ρ + 1) ∧ s ≤ |z - t₀| ∧ s ≤ |z - t₁|}

variable (h : IsSelfCrossing M x δ s ρ t₀ t₁ K J)
include h

lemma IsSelfCrossing.pos : 0 < s := h.window.width_pos

lemma IsSelfCrossing.add_int (t : ℝ) (m : ℤ) :
    M (t + m) = M t + (((m * K : ℤ) : ℝ), ((m * J : ℤ) : ℝ), 0) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ N ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h.add_one, ih]
    simp [add_mul, add_assoc]
  | pred N ih =>
    push_cast at ih ⊢
    have e := h.add_one (t + (-(N : ℝ) - 1))
    rw [show t + (-(N : ℝ) - 1) + 1 = t + -(N : ℝ) by ring, ih] at e
    rw [eq_sub_of_add_eq e.symm]
    ext <;> simp <;> ring

lemma IsSelfCrossing.eq_of_mem {p q : ℝ} (hp : p ∈ Ico (t₀ - ρ) (t₀ - ρ + 1))
    (hq : q ∈ Ico (t₀ - ρ) (t₀ - ρ + 1)) {k l : ℤ} (e : M p = M q + ((k : ℝ), (l : ℝ), 0)) :
    p = q := by
  obtain ⟨m, hm⟩ := h.knot.injective p q ⟨k, l, e⟩
  have h1 : (-1 : ℝ) < m := by linarith [hp.2, hq.1]
  have h2 : (m : ℝ) < 1 := by linarith [hp.1, hq.2]
  have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain rfl : m = 0 := by omega
  simpa using hm.symm

/-- Of the period only the two passages come into the box. -/
lemma IsSelfCrossing.exists_of_mem_box {z : ℝ} (hz : z ∈ Ico (t₀ - ρ) (t₀ - ρ + 1)) {k l : ℤ}
    (hu : |(M z).1 + k - x.1| < s) (hw : |(M z).2.1 + l - x.2.1| < s) :
    k = 0 ∧ l = 0 ∧ (|z - t₀| < s ∨ |z - t₁| < s) := by
  have hs := h.pos
  have hρ := h.radius
  have hsc := h.scale
  have zero : ∀ {a : ℝ} {j : ℤ}, |a| ≤ ρ → |a + j| < s → j = 0 := fun {a j} h1 h2 => by
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_lt.1 h2
    have h3 : (-1 : ℝ) < j := by linarith
    have h4 : (j : ℝ) < 1 := by linarith
    have : -1 < j ∧ j < 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    omega
  obtain ⟨m, hm⟩ := h.exclusive z k l (hu.le.trans (by linarith)) (hw.le.trans (by linarith))
  have hm0 : m = 0 := by
    have key : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
      rcases hm with e | e <;> obtain ⟨e1, e2⟩ := abs_le.1 e <;>
        constructor <;> linarith [hz.1, hz.2, h.le₁, h.lt₂]
    have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast key.1, by exact_mod_cast key.2⟩
    omega
  subst hm0
  simp only [Int.cast_zero, add_zero] at hm
  rcases hm with e | e
  · simp only [h.vertical z e, Prod.fst_add, Prod.snd_add, add_zero] at hu hw
    obtain rfl := zero (a := 0) (by simp; linarith) (by simpa using hu)
    have hw' : |z - t₀ + (l : ℝ)| < s := by convert hw using 2; ring
    obtain rfl := zero e hw'
    exact ⟨rfl, rfl, .inl (by simpa using hw')⟩
  · simp only [h.level z e, Prod.fst_add, Prod.snd_add, add_zero] at hu hw
    have hu' : |z - t₁ + (k : ℝ)| < s := by convert hu using 2; ring
    obtain rfl := zero e hu'
    obtain rfl := zero (a := 0) (by simp; linarith) (by simpa using hw)
    exact ⟨rfl, rfl, .inr (by simpa using hu')⟩

/-- The far times miss the box. -/
lemma IsSelfCrossing.not_mem_box {z : ℝ} (hz : z ∈ farTimes s ρ t₀ t₁) (k l : ℤ) :
    ¬(|(M z).1 + k - x.1| < s ∧ |(M z).2.1 + l - x.2.1| < s) := fun ⟨hu, hw⟩ => by
  obtain ⟨-, -, e | e⟩ := h.exists_of_mem_box hz.1 hu hw
  · exact hz.2.1.not_gt e
  · exact hz.2.2.not_gt e

/-- A corner is never a far point of the knot. -/
lemma IsSelfCrossing.corner_ne {z q a b e : ℝ} (ha : a * a = 1) (hb : b * b = 1) (he : e * e = 1)
    (hq : |q| < s) (hz : z ∈ farTimes s ρ t₀ t₁) (k l : ℤ) :
    x + cornerPoint s a b e q ≠ M z + ((k : ℝ), (l : ℝ), 0) := fun heq => by
  obtain ⟨hu, hw, -⟩ := cornerPoint_mem h.pos ha hb he hq
  have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) heq
  have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) heq
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  exact h.not_mem_box hz k l
    ⟨by rwa [show (M z).1 + k - x.1 = (cornerPoint s a b e q).1 by linarith],
      by rwa [show (M z).2.1 + l - x.2.1 = (cornerPoint s a b e q).2.1 by linarith]⟩

/-- Two corners in the box differ by no period. -/
lemma IsSelfCrossing.corner_inj {p q a b e a' b' e' : ℝ} (ha : a * a = 1) (hb : b * b = 1)
    (he : e * e = 1) (hp : |p| < s) (ha' : a' * a' = 1) (hb' : b' * b' = 1) (he' : e' * e' = 1)
    (hq : |q| < s) {k l : ℤ}
    (heq : x + cornerPoint s a b e p = x + cornerPoint s a' b' e' q + ((k : ℝ), (l : ℝ), 0)) :
    cornerPoint s a b e p = cornerPoint s a' b' e' q := by
  obtain ⟨hu, hw, -⟩ := cornerPoint_mem h.pos ha hb he hp
  obtain ⟨hu', hw', -⟩ := cornerPoint_mem h.pos ha' hb' he' hq
  rw [add_assoc, add_left_cancel_iff] at heq
  have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) heq
  have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) heq
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  have zero : ∀ {c d : ℝ} {j : ℤ}, |c| < s → |d| < s → c = d + j → j = 0 :=
    fun {c d j} hc hd e => by
    obtain ⟨c1, c2⟩ := abs_lt.1 hc
    obtain ⟨d1, d2⟩ := abs_lt.1 hd
    have h3 : (-1 : ℝ) < j := by linarith [h.scale, h.radius]
    have h4 : (j : ℝ) < 1 := by linarith [h.scale, h.radius]
    have : -1 < j ∧ j < 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    omega
  rw [heq, zero hu hu' e1, zero hw hw' e2]
  simp

/-- The smooth path under a shortcut. -/
lemma IsSelfCrossing.contDiff_shortcut : ContDiff ℝ ∞ (shortcut M x s t₀ t₁) := by
  have hs := h.pos
  refine contDiff_switchPath (r := s / 4) (by linarith) (by linarith) h.knot.smooth
    (contDiff_const.add ((contDiff_cornerPoint hs 1 1 1).comp (contDiff_id.sub contDiff_const)))
    (h.knot.smooth.comp (contDiff_id.add contDiff_const)) (fun z hz => ?_) fun z hz => ?_
  all_goals obtain ⟨z1, z2⟩ := abs_lt.1 hz
  · rw [h.vertical z (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩),
      (cornerPoint_of_le hs 1 1 (by linarith)).1, one_mul]
  · rw [(cornerPoint_of_ge hs 1 1 (by linarith)).1, one_mul,
      h.level _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩), Skein.bend_eq_zero]
    · simp only [mul_zero]
      ring_nf
    · rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith

/-- The smooth path under the loop that is cut off. -/
lemma IsSelfCrossing.contDiff_cutLoop : ContDiff ℝ ∞ (cutLoop M x s t₀ t₁) := by
  have hs := h.pos
  refine contDiff_switchPath (r := s / 4) (by linarith) (by linarith) h.knot.smooth
    (contDiff_const.add ((contDiff_cornerPoint hs 1 1 (-1)).comp
      (contDiff_id.sub contDiff_const)))
    (h.knot.smooth.comp (contDiff_id.sub contDiff_const)) (fun z hz => ?_) fun z hz => ?_
  all_goals obtain ⟨z1, z2⟩ := abs_lt.1 hz
  · rw [h.level z (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩),
      (cornerPoint_of_le hs 1 1 (by linarith)).2, one_mul, Skein.bend_eq_zero, mul_zero]
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [(cornerPoint_of_ge hs 1 1 (by linarith)).2, one_mul,
      h.vertical _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩)]
    ring_nf

/-- The smooth path under the turn back. -/
lemma IsSelfCrossing.contDiff_turnBack : ContDiff ℝ ∞ (turnBack M x s t₀ t₁) := by
  have hs := h.pos
  have hin : ContDiff ℝ ∞ (switchPath (t₁ - s) (t₁ + s) (fun z => M (t₀ + t₁ - z))
      (fun z => x + cornerPoint s 1 (-1) 1 (z - t₁)) M) := by
    refine contDiff_switchPath (r := s / 4) (by linarith) (by linarith)
      (h.knot.smooth.comp (contDiff_const.sub contDiff_id))
      (contDiff_const.add ((contDiff_cornerPoint hs 1 (-1) 1).comp
        (contDiff_id.sub contDiff_const))) h.knot.smooth (fun z hz => ?_) fun z hz => ?_
    all_goals obtain ⟨z1, z2⟩ := abs_lt.1 hz
    · rw [(cornerPoint_of_le hs 1 (-1) (by linarith)).1,
        h.vertical _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩)]
      ring_nf
    · rw [(cornerPoint_of_ge hs 1 (-1) (by linarith)).1, one_mul,
        h.level z (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩), Skein.bend_eq_zero,
        mul_zero]
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
  refine contDiff_switchPath (r := s / 4) (by linarith) (by linarith) h.knot.smooth
    (contDiff_const.add ((contDiff_cornerPoint hs (-1) 1 1).comp
      (contDiff_id.sub contDiff_const))) hin (fun z hz => ?_) fun z hz => ?_
  all_goals obtain ⟨z1, z2⟩ := abs_lt.1 hz
  · rw [h.vertical z (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩),
      (cornerPoint_of_le hs (-1) 1 (by linarith)).1, one_mul]
  · rw [(cornerPoint_of_ge hs (-1) 1 (by linarith)).1,
      switchPath_of_le (by linarith [h.le₁, h.scale] : z ≤ t₁ - s),
      h.level _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩), Skein.bend_eq_zero]
    · simp only [mul_zero]
      ring_nf
    · rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith

/-- Before the box the shortcut is the knot. -/
lemma IsSelfCrossing.shortcut_eventuallyEq_before {z : ℝ} (hz : z < t₀ - s / 2) :
    shortcut M x s t₀ t₁ =ᶠ[𝓝 z] M := by
  have hs := h.pos
  filter_upwards [Iio_mem_nhds hz] with y hy
  have hy' : y < t₀ - s / 2 := hy
  rcases le_or_gt y (t₀ - s) with d | d
  · exact switchPath_of_le d
  · rw [shortcut, switchPath_of_mem ⟨d, by linarith⟩, h.vertical y
      (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩),
      (cornerPoint_of_le hs 1 1 (by linarith)).1, one_mul]

omit h in
/-- In the box the shortcut is a corner. -/
lemma shortcut_eventuallyEq_corner {z : ℝ} (hz : z ∈ Ioo (t₀ - s) (t₀ + s)) :
    shortcut M x s t₀ t₁ =ᶠ[𝓝 z] fun y => x + cornerPoint s 1 1 1 (y - t₀) := by
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact switchPath_of_mem hy

/-- After the box the shortcut is the knot moved by the loop. -/
lemma IsSelfCrossing.shortcut_eventuallyEq_after {z : ℝ} (hz : t₀ + s / 2 < z) :
    shortcut M x s t₀ t₁ =ᶠ[𝓝 z] fun y => M (y + (t₁ - t₀)) := by
  have hs := h.pos
  filter_upwards [Ioi_mem_nhds hz] with y hy
  have hy' : t₀ + s / 2 < y := hy
  rcases le_or_gt (t₀ + s) y with d | d
  · exact switchPath_of_ge (by linarith) d
  · rw [shortcut, switchPath_of_mem ⟨by linarith, d⟩,
      (cornerPoint_of_ge hs 1 1 (by linarith)).1, one_mul,
      h.level _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩), Skein.bend_eq_zero]
    · simp only [mul_zero]
      ring_nf
    · rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith

/-- Before the box the loop is the knot. -/
lemma IsSelfCrossing.cutLoop_eventuallyEq_before {z : ℝ} (hz : z < t₁ - s / 2) :
    cutLoop M x s t₀ t₁ =ᶠ[𝓝 z] M := by
  have hs := h.pos
  filter_upwards [Iio_mem_nhds hz] with y hy
  have hy' : y < t₁ - s / 2 := hy
  rcases le_or_gt y (t₁ - s) with d | d
  · exact switchPath_of_le d
  · rw [cutLoop, switchPath_of_mem ⟨d, by linarith⟩, h.level y
      (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩),
      (cornerPoint_of_le hs 1 1 (by linarith)).2, one_mul, Skein.bend_eq_zero, mul_zero]
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith

omit h in
/-- In the box the loop is a corner. -/
lemma cutLoop_eventuallyEq_corner {z : ℝ} (hz : z ∈ Ioo (t₁ - s) (t₁ + s)) :
    cutLoop M x s t₀ t₁ =ᶠ[𝓝 z] fun y => x + cornerPoint s 1 1 (-1) (y - t₁) := by
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact switchPath_of_mem hy

/-- After the box the loop is the knot moved back by the loop. -/
lemma IsSelfCrossing.cutLoop_eventuallyEq_after {z : ℝ} (hz : t₁ + s / 2 < z) :
    cutLoop M x s t₀ t₁ =ᶠ[𝓝 z] fun y => M (y - (t₁ - t₀)) := by
  have hs := h.pos
  filter_upwards [Ioi_mem_nhds hz] with y hy
  have hy' : t₁ + s / 2 < y := hy
  rcases le_or_gt (t₁ + s) y with d | d
  · rw [cutLoop, switchPath_of_ge (by linarith) d]
  · rw [cutLoop, switchPath_of_mem ⟨by linarith, d⟩,
      (cornerPoint_of_ge hs 1 1 (by linarith)).2, one_mul,
      h.vertical _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩)]
    ring_nf

/-- Before the box the turn back is the knot. -/
lemma IsSelfCrossing.turnBack_eventuallyEq_before {z : ℝ} (hz : z < t₀ - s / 2) :
    turnBack M x s t₀ t₁ =ᶠ[𝓝 z] M := by
  have hs := h.pos
  filter_upwards [Iio_mem_nhds hz] with y hy
  have hy' : y < t₀ - s / 2 := hy
  rcases le_or_gt y (t₀ - s) with d | d
  · exact switchPath_of_le d
  · rw [turnBack, switchPath_of_mem ⟨d, by linarith⟩, h.vertical y
      (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩),
      (cornerPoint_of_le hs (-1) 1 (by linarith)).1, one_mul]

omit h in
/-- In the box the turn back is first one corner. -/
lemma turnBack_eventuallyEq_corner {z : ℝ} (hz : z ∈ Ioo (t₀ - s) (t₀ + s)) :
    turnBack M x s t₀ t₁ =ᶠ[𝓝 z] fun y => x + cornerPoint s (-1) 1 1 (y - t₀) := by
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact switchPath_of_mem hy

lemma IsSelfCrossing.turnBack_eventuallyEq_rest {z : ℝ} (hz : t₀ + s / 2 < z) :
    turnBack M x s t₀ t₁ =ᶠ[𝓝 z] switchPath (t₁ - s) (t₁ + s) (fun z => M (t₀ + t₁ - z))
      (fun z => x + cornerPoint s 1 (-1) 1 (z - t₁)) M := by
  have hs := h.pos
  have h12 : t₀ + s < t₁ - s := by linarith [h.le₁, h.scale]
  filter_upwards [Ioi_mem_nhds hz] with y hy
  have hy' : t₀ + s / 2 < y := hy
  rcases le_or_gt (t₀ + s) y with d | d
  · exact switchPath_of_ge (by linarith) d
  · rw [turnBack, switchPath_of_mem ⟨by linarith, d⟩, switchPath_of_le (by linarith),
      (cornerPoint_of_ge hs (-1) 1 (by linarith)).1,
      h.level _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩), Skein.bend_eq_zero]
    · simp only [mul_zero]
      ring_nf
    · rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith

/-- Between the visits of the box the turn back runs through the loop backwards. -/
lemma IsSelfCrossing.turnBack_eventuallyEq_middle {z : ℝ}
    (hz : z ∈ Ioo (t₀ + s / 2) (t₁ - s / 2)) :
    turnBack M x s t₀ t₁ =ᶠ[𝓝 z] fun y => M (t₀ + t₁ - y) := by
  have hs := h.pos
  refine (h.turnBack_eventuallyEq_rest hz.1).trans ?_
  filter_upwards [Ioo_mem_nhds (show t₀ < z by linarith [hz.1]) hz.2] with y hy
  rcases le_or_gt y (t₁ - s) with d | d
  · exact switchPath_of_le d
  · rw [switchPath_of_mem ⟨d, by linarith [hy.2]⟩,
      (cornerPoint_of_le hs 1 (-1) (by linarith [hy.2])).1,
      h.vertical _ (abs_le.2 ⟨by linarith [hy.2, h.scale], by linarith [h.scale]⟩)]
    ring_nf

/-- In the box the turn back is later the other corner. -/
lemma IsSelfCrossing.turnBack_eventuallyEq_corner' {z : ℝ} (hz : z ∈ Ioo (t₁ - s) (t₁ + s)) :
    turnBack M x s t₀ t₁ =ᶠ[𝓝 z] fun y => x + cornerPoint s 1 (-1) 1 (y - t₁) := by
  refine (h.turnBack_eventuallyEq_rest (by linarith [hz.1, h.pos, h.le₁, h.scale])).trans ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact switchPath_of_mem hy

/-- After the box the turn back is the knot. -/
lemma IsSelfCrossing.turnBack_eventuallyEq_after {z : ℝ} (hz : t₁ + s / 2 < z) :
    turnBack M x s t₀ t₁ =ᶠ[𝓝 z] M := by
  have hs := h.pos
  refine (h.turnBack_eventuallyEq_rest (by linarith [h.le₁, h.scale])).trans ?_
  filter_upwards [Ioi_mem_nhds hz] with y hy
  have hy' : t₁ + s / 2 < y := hy
  rcases le_or_gt (t₁ + s) y with d | d
  · exact switchPath_of_ge (by linarith) d
  · rw [switchPath_of_mem ⟨by linarith, d⟩, (cornerPoint_of_ge hs 1 (-1) (by linarith)).1,
      one_mul, h.level _ (abs_le.2 ⟨by linarith [h.scale], by linarith [h.scale]⟩),
      Skein.bend_eq_zero, mul_zero]
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith

lemma IsSelfCrossing.moving_corner {a b e z c : ℝ} (ha : a * a = 1) (hb : b * b = 1)
    {f : ℝ → ℝ × ℝ × ℝ} (hf : f =ᶠ[𝓝 z] fun y => x + cornerPoint s a b e (y - c)) :
    (deriv f z).1 ≠ 0 ∨ (deriv f z).2.1 ≠ 0 := by
  rw [hf.deriv_eq, deriv_const_add, deriv_comp_sub_const]
  exact deriv_cornerPoint_ne_zero h.pos ha hb _

lemma IsSelfCrossing.moving_far {z c : ℝ} {f : ℝ → ℝ × ℝ × ℝ}
    (hf : f =ᶠ[𝓝 z] fun y => M (y + c)) : (deriv f z).1 ≠ 0 ∨ (deriv f z).2.1 ≠ 0 := by
  rw [hf.deriv_eq, deriv_comp_add_const]
  exact h.knot.moving _

omit h in
/-- A path run at a speed. -/
lemma deriv_affine {f : ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f) {c p t : ℝ} (hp : p ≠ 0)
    (hm : (deriv f (c + p * t)).1 ≠ 0 ∨ (deriv f (c + p * t)).2.1 ≠ 0) :
    (deriv (fun u => f (c + p * u)) t).1 ≠ 0 ∨ (deriv (fun u => f (c + p * u)) t).2.1 ≠ 0 := by
  have e : deriv (fun u => f (c + p * u)) t = p • deriv f (c + p * t) :=
    ((hf _).hasDerivAt.scomp t
      (((hasDerivAt_id t).const_mul p).const_add c)).deriv.trans (by simp)
  rw [e]
  simpa [hp] using hm

/-- The shortcut as a knot. -/
def IsSelfCrossing.shortKnot (_h : IsSelfCrossing M x δ s ρ t₀ t₁ K J) : ℝ → ℝ × ℝ × ℝ :=
  unitRepeat ((K : ℝ), (J : ℝ), 0) fun t =>
    shortcut M x s t₀ t₁ (t₀ - ρ + (1 - (t₁ - t₀)) * t)

/-- The loop that is cut off as a knot. -/
def IsSelfCrossing.loopKnot (_h : IsSelfCrossing M x δ s ρ t₀ t₁ K J) : ℝ → ℝ × ℝ × ℝ :=
  unitRepeat (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0) fun t =>
    cutLoop M x s t₀ t₁ (t₀ + ρ + (t₁ - t₀) * t)

/-- The turn back as a knot. -/
def IsSelfCrossing.backKnot (_h : IsSelfCrossing M x δ s ρ t₀ t₁ K J) : ℝ → ℝ × ℝ × ℝ :=
  unitRepeat ((K : ℝ), (J : ℝ), 0) fun t => turnBack M x s t₀ t₁ (t₀ - ρ + 1 * t)

lemma IsSelfCrossing.shortcut_cases {z : ℝ} (hz : z ∈ Ico (t₀ - ρ) (t₁ - t₀ + (t₀ - ρ) + 1))
    (hz' : z < t₀ - ρ + (1 - (t₁ - t₀))) :
    (∃ τ ∈ farTimes s ρ t₀ t₁, shortcut M x s t₀ t₁ z = M τ ∧
        (z ≤ t₀ - s ∧ τ = z ∨ t₀ + s ≤ z ∧ τ = z + (t₁ - t₀))) ∨
      |z - t₀| < s ∧ shortcut M x s t₀ t₁ z = x + cornerPoint s 1 1 1 (z - t₀) := by
  have hs := h.pos
  rcases le_or_gt z (t₀ - s) with c | c
  · refine .inl ⟨z, ⟨⟨hz.1, by linarith [h.le₁, h.lt₂, h.scale]⟩, ?_, ?_⟩, switchPath_of_le c,
      .inl ⟨c, rfl⟩⟩
    · exact le_abs.2 (.inr (by linarith))
    · exact le_abs.2 (.inr (by linarith [h.le₁, h.scale]))
  rcases lt_or_ge z (t₀ + s) with c' | c'
  · exact .inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, switchPath_of_mem ⟨c, c'⟩⟩
  · refine .inl ⟨z + (t₁ - t₀), ⟨⟨by linarith [h.le₁, h.scale], by linarith⟩, ?_, ?_⟩,
      switchPath_of_ge (by linarith) c', .inr ⟨c', rfl⟩⟩
    · exact le_abs.2 (.inl (by linarith [h.le₁, h.scale]))
    · exact le_abs.2 (.inl (by linarith))

lemma IsSelfCrossing.cutLoop_cases {z : ℝ} (hz : z ∈ Ico (t₀ + ρ) (t₁ + ρ)) :
    (∃ τ ∈ farTimes s ρ t₀ t₁, cutLoop M x s t₀ t₁ z = M τ ∧
        (z ≤ t₁ - s ∧ τ = z ∨ t₁ + s ≤ z ∧ τ = z - (t₁ - t₀))) ∨
      |z - t₁| < s ∧ cutLoop M x s t₀ t₁ z = x + cornerPoint s 1 1 (-1) (z - t₁) := by
  have hs := h.pos
  rcases le_or_gt z (t₁ - s) with c | c
  · refine .inl ⟨z, ⟨⟨by linarith [hz.1, h.scale], by linarith [h.lt₂, h.scale]⟩, ?_, ?_⟩,
      switchPath_of_le c, .inl ⟨c, rfl⟩⟩
    · exact le_abs.2 (.inl (by linarith [hz.1, h.scale]))
    · exact le_abs.2 (.inr (by linarith))
  rcases lt_or_ge z (t₁ + s) with c' | c'
  · exact .inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, switchPath_of_mem ⟨c, c'⟩⟩
  · refine .inl ⟨z - (t₁ - t₀), ⟨⟨by linarith [h.scale], by linarith [hz.2, h.scale, h.radius]⟩,
      ?_, ?_⟩, switchPath_of_ge (by linarith) c', .inr ⟨c', rfl⟩⟩
    · exact le_abs.2 (.inl (by linarith))
    · exact le_abs.2 (.inr (by linarith [hz.2, h.le₁, h.scale]))

lemma IsSelfCrossing.turnBack_cases {z : ℝ} (hz : z ∈ Ico (t₀ - ρ) (t₀ - ρ + 1)) :
    (∃ τ ∈ farTimes s ρ t₀ t₁, turnBack M x s t₀ t₁ z = M τ ∧
        ((z ≤ t₀ - s ∨ t₁ + s ≤ z) ∧ τ = z ∨ z ∈ Icc (t₀ + s) (t₁ - s) ∧ τ = t₀ + t₁ - z)) ∨
      |z - t₀| < s ∧ turnBack M x s t₀ t₁ z = x + cornerPoint s (-1) 1 1 (z - t₀) ∨
      |z - t₁| < s ∧ turnBack M x s t₀ t₁ z = x + cornerPoint s 1 (-1) 1 (z - t₁) := by
  have hs := h.pos
  have h12 : t₀ + s < t₁ - s := by linarith [h.le₁, h.scale]
  rcases le_or_gt z (t₀ - s) with c | c
  · exact .inl ⟨z, ⟨hz, le_abs.2 (.inr (by linarith)), le_abs.2 (.inr (by linarith))⟩,
      switchPath_of_le c, .inl ⟨.inl c, rfl⟩⟩
  rcases lt_or_ge z (t₀ + s) with c' | c'
  · exact .inr (.inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, switchPath_of_mem ⟨c, c'⟩⟩)
  have e : turnBack M x s t₀ t₁ z = switchPath (t₁ - s) (t₁ + s) (fun z => M (t₀ + t₁ - z))
      (fun z => x + cornerPoint s 1 (-1) 1 (z - t₁)) M z :=
    switchPath_of_ge (by linarith) c'
  rw [e]
  rcases le_or_gt z (t₁ - s) with d | d
  · refine .inl ⟨t₀ + t₁ - z, ⟨⟨by linarith [h.scale], by linarith [h.lt₂, h.scale]⟩, ?_, ?_⟩,
      switchPath_of_le d, .inr ⟨⟨c', d⟩, rfl⟩⟩
    · exact le_abs.2 (.inl (by linarith))
    · exact le_abs.2 (.inr (by linarith))
  rcases lt_or_ge z (t₁ + s) with d' | d'
  · exact .inr (.inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, switchPath_of_mem ⟨d, d'⟩⟩)
  · exact .inl ⟨z, ⟨hz, le_abs.2 (.inl (by linarith)), le_abs.2 (.inl (by linarith))⟩,
      switchPath_of_ge (by linarith) d', .inl ⟨.inr d', rfl⟩⟩

lemma IsSelfCrossing.shortTime_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    t₀ - ρ + (1 - (t₁ - t₀)) * t ∈ Ico (t₀ - ρ) (t₁ - t₀ + (t₀ - ρ) + 1) ∧
      t₀ - ρ + (1 - (t₁ - t₀)) * t < t₀ - ρ + (1 - (t₁ - t₀)) := by
  have hP : 0 < 1 - (t₁ - t₀) := by linarith [h.lt₂, h.pos, h.scale]
  have h1 := mul_nonneg hP.le ht.1
  have h2 := mul_lt_of_lt_one_right hP ht.2
  exact ⟨⟨by linarith, by linarith [h.le₁, h.pos, h.scale]⟩, by linarith⟩

lemma IsSelfCrossing.loopTime_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    t₀ + ρ + (t₁ - t₀) * t ∈ Ico (t₀ + ρ) (t₁ + ρ) := by
  have hP : 0 < t₁ - t₀ := by linarith [h.le₁, h.pos, h.scale]
  exact ⟨by linarith [mul_nonneg hP.le ht.1], by linarith [mul_lt_of_lt_one_right hP ht.2]⟩

omit h in
lemma backTime_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    t₀ - ρ + 1 * t ∈ Ico (t₀ - ρ) (t₀ - ρ + 1) :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The shortcut fits after a period. -/
lemma IsSelfCrossing.shortcut_fit : ∀ᶠ y in 𝓝 (0 : ℝ),
    shortcut M x s t₀ t₁ (t₀ - ρ + (1 - (t₁ - t₀)) * (y + 1)) =
      shortcut M x s t₀ t₁ (t₀ - ρ + (1 - (t₁ - t₀)) * y) + ((K : ℝ), (J : ℝ), 0) := by
  have hs := h.pos
  have hr : 0 < (ρ - s) / 2 := by linarith [h.scale]
  have hz : ∀ᶠ y in 𝓝 (0 : ℝ), |(1 - (t₁ - t₀)) * y| < (ρ - s) / 2 :=
    (isOpen_lt ((continuous_const.mul continuous_id).abs) continuous_const).mem_nhds
      (by simpa using hr)
  filter_upwards [hz] with y hy
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  simp only [shortcut]
  rw [switchPath_of_ge (by linarith) (by linarith [h.scale, h.lt₂] :
      t₀ + s ≤ t₀ - ρ + (1 - (t₁ - t₀)) * (y + 1)),
    switchPath_of_le (by linarith [h.scale] : t₀ - ρ + (1 - (t₁ - t₀)) * y ≤ t₀ - s), ← h.add_one]
  ring_nf

/-- The loop that is cut off fits after a period. -/
lemma IsSelfCrossing.cutLoop_fit : ∀ᶠ y in 𝓝 (0 : ℝ),
    cutLoop M x s t₀ t₁ (t₀ + ρ + (t₁ - t₀) * (y + 1)) =
      cutLoop M x s t₀ t₁ (t₀ + ρ + (t₁ - t₀) * y) + (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0) := by
  have hs := h.pos
  have hr : 0 < (ρ - s) / 2 := by linarith [h.scale]
  have hz : ∀ᶠ y in 𝓝 (0 : ℝ), |(t₁ - t₀) * y| < (ρ - s) / 2 :=
    (isOpen_lt ((continuous_const.mul continuous_id).abs) continuous_const).mem_nhds
      (by simpa using hr)
  filter_upwards [hz] with y hy
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  simp only [cutLoop]
  rw [switchPath_of_ge (by linarith) (by linarith [h.scale] :
      t₁ + s ≤ t₀ + ρ + (t₁ - t₀) * (y + 1)),
    switchPath_of_le (by linarith [h.scale, h.le₁] : t₀ + ρ + (t₁ - t₀) * y ≤ t₁ - s)]
  simp only [Int.cast_zero, Prod.mk_zero_zero, add_zero]
  ring_nf

/-- The turn back fits after a period. -/
lemma IsSelfCrossing.turnBack_fit : ∀ᶠ y in 𝓝 (0 : ℝ),
    turnBack M x s t₀ t₁ (t₀ - ρ + 1 * (y + 1)) =
      turnBack M x s t₀ t₁ (t₀ - ρ + 1 * y) + ((K : ℝ), (J : ℝ), 0) := by
  have hs := h.pos
  have hr : 0 < (ρ - s) / 2 := by linarith [h.scale]
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr) hr] with y hy
  simp only [turnBack]
  rw [switchPath_of_le (by linarith [hy.2, h.scale] : t₀ - ρ + 1 * y ≤ t₀ - s),
    switchPath_of_ge (by linarith) (by linarith [hy.1, h.radius, h.scale, h.le₁] :
      t₀ + s ≤ t₀ - ρ + 1 * (y + 1)),
    switchPath_of_ge (by linarith) (by linarith [hy.1, h.scale, h.lt₂] :
      t₁ + s ≤ t₀ - ρ + 1 * (y + 1)), ← h.add_one]
  ring_nf

lemma IsSelfCrossing.time_of_cases {z : ℝ} {f : ℝ → ℝ × ℝ × ℝ}
    (hc : (∃ τ, f z = M τ) ∨ ∃ a b e q, f z = x + cornerPoint s a b e q) :
    (f z).2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20) := by
  rcases hc with ⟨τ, e⟩ | ⟨a, b, e', q, e⟩ <;> rw [e]
  · exact h.knot.time_mem τ
  · have := h.window.low
    have := h.window.high
    have := abs_nonneg δ
    simp only [cornerPoint, Prod.snd_add, add_zero]
    constructor <;> linarith

lemma IsSelfCrossing.avoids_of_cases {z : ℝ} {f : ℝ → ℝ × ℝ × ℝ}
    (hc : (∃ τ, f z = M τ) ∨
      ∃ a b e q, a * a = 1 ∧ b * b = 1 ∧ e * e = 1 ∧ |q| < s ∧ f z = x + cornerPoint s a b e q)
    (k l : ℤ) :
    ((f z).1, (f z).2.1) ≠ (3 / 4 + (k : ℝ), 1 / 4 + (l : ℝ)) ∧
      ((f z).1, (f z).2.1) ≠ (1 / 4 + (k : ℝ), 3 / 4 + (l : ℝ)) := by
  rcases hc with ⟨τ, e⟩ | ⟨a, b, e', q, ha, hb, he, hq, e⟩ <;> rw [e]
  · exact h.avoids τ k l
  · obtain ⟨hu, hw, -⟩ := cornerPoint_mem h.pos ha hb he hq
    simp only [Prod.fst_add, Prod.snd_add]
    exact h.window.free _ _ (hu.le.trans (by linarith [h.pos])) (hw.le.trans (by linarith [h.pos]))
      k l

omit h in
lemma avoidsSides_unitRepeat {f : ℝ → ℝ × ℝ × ℝ} (K J : ℤ)
    (hf : ∀ x ∈ Ico (0 : ℝ) 1, ∀ k l : ℤ,
      ((f x).1, (f x).2.1) ≠ (3 / 4 + (k : ℝ), 1 / 4 + (l : ℝ)) ∧
        ((f x).1, (f x).2.1) ≠ (1 / 4 + (k : ℝ), 3 / 4 + (l : ℝ))) :
    AvoidsSides (unitRepeat ((K : ℝ), (J : ℝ), 0) f) := fun t k l => by
  have := hf _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (k - ⌊t⌋ * K) (l - ⌊t⌋ * J)
  simp only [unitRepeat, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ne_eq, Prod.mk.injEq, Int.cast_sub, Int.cast_mul] at this ⊢
  exact ⟨fun e => this.1 ⟨by linarith [e.1], by linarith [e.2]⟩,
    fun e => this.2 ⟨by linarith [e.1], by linarith [e.2]⟩⟩

theorem IsSelfCrossing.isStraightKnot_shortKnot :
    IsStraightKnot h.shortKnot ∧ AvoidsSides h.shortKnot := by
  have hs := h.pos
  have hP : 0 < 1 - (t₁ - t₀) := by linarith [h.lt₂, h.scale]
  have hsm := h.contDiff_shortcut
  refine ⟨isStraightKnot_unitRepeat (hsm.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    ?_ (fun t ht => h.time_of_cases (f := fun t => shortcut M x s t₀ t₁ _) ?_)
    (fun p hp q hq k l e => ?_) fun t ht => deriv_affine (hsm.differentiable (by simp)) hP.ne' ?_,
    avoidsSides_unitRepeat K J fun t ht => h.avoids_of_cases (f := fun t => shortcut M x s t₀ t₁ _)
      ?_⟩
  · exact h.shortcut_fit
  · rcases h.shortcut_cases (h.shortTime_mem ht).1 (h.shortTime_mem ht).2 with
      ⟨τ, -, e, -⟩ | ⟨-, e⟩
    exacts [.inl ⟨τ, e⟩, .inr ⟨_, _, _, _, e⟩]
  · suffices t₀ - ρ + (1 - (t₁ - t₀)) * p = t₀ - ρ + (1 - (t₁ - t₀)) * q from
      mul_left_cancel₀ hP.ne' (add_left_cancel this)
    rcases h.shortcut_cases (h.shortTime_mem hp).1 (h.shortTime_mem hp).2 with
        ⟨τ, hτ, ep, cp⟩ | ⟨bp, ep⟩ <;>
      rcases h.shortcut_cases (h.shortTime_mem hq).1 (h.shortTime_mem hq).2 with
        ⟨σ, hσ, eq, cq⟩ | ⟨bq, eq⟩ <;> rw [ep, eq] at e
    · have he := h.eq_of_mem hτ.1 hσ.1 e
      rcases cp with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases cq with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
        linarith [h.le₁, h.scale]
    · refine absurd ?_ (h.corner_ne (one_mul 1) (one_mul 1) (one_mul 1) bq hτ (-k) (-l))
      rw [e]
      ext <;> simp
    · exact absurd e (h.corner_ne (one_mul 1) (one_mul 1) (one_mul 1) bp hσ k l)
    · have := congrArg (fun v : ℝ × ℝ × ℝ => v.1 + v.2.1)
        (h.corner_inj (one_mul 1) (one_mul 1) (one_mul 1) bp (one_mul 1) (one_mul 1) (one_mul 1)
          bq e)
      simp only [cornerPoint] at this
      linarith
  · set z := t₀ - ρ + (1 - (t₁ - t₀)) * t
    rcases lt_or_ge z (t₀ - s / 2) with c | c
    · exact h.moving_far (c := 0) (by simpa using h.shortcut_eventuallyEq_before c)
    rcases lt_or_ge z (t₀ + s) with c' | c'
    · exact h.moving_corner (one_mul 1) (one_mul 1)
        (shortcut_eventuallyEq_corner ⟨by linarith, c'⟩)
    · exact h.moving_far (h.shortcut_eventuallyEq_after (by linarith))
  · rcases h.shortcut_cases (h.shortTime_mem ht).1 (h.shortTime_mem ht).2 with
      ⟨τ, -, e, -⟩ | ⟨b, e⟩
    exacts [.inl ⟨τ, e⟩, .inr ⟨_, _, _, _, one_mul 1, one_mul 1, one_mul 1, b, e⟩]

theorem IsSelfCrossing.isStraightKnot_loopKnot :
    IsStraightKnot h.loopKnot ∧ AvoidsSides h.loopKnot := by
  have hs := h.pos
  have hP : 0 < t₁ - t₀ := by linarith [h.le₁, h.scale]
  have hsm := h.contDiff_cutLoop
  refine ⟨isStraightKnot_unitRepeat (hsm.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    ?_ (fun t ht => h.time_of_cases (f := fun t => cutLoop M x s t₀ t₁ _) ?_)
    (fun p hp q hq k l e => ?_) fun t ht => deriv_affine (hsm.differentiable (by simp)) hP.ne' ?_,
    avoidsSides_unitRepeat 0 0 fun t ht => h.avoids_of_cases (f := fun t => cutLoop M x s t₀ t₁ _)
      ?_⟩
  · exact h.cutLoop_fit
  · rcases h.cutLoop_cases (h.loopTime_mem ht) with ⟨τ, -, e, -⟩ | ⟨-, e⟩
    exacts [.inl ⟨τ, e⟩, .inr ⟨_, _, _, _, e⟩]
  · suffices t₀ + ρ + (t₁ - t₀) * p = t₀ + ρ + (t₁ - t₀) * q from
      mul_left_cancel₀ hP.ne' (add_left_cancel this)
    rcases h.cutLoop_cases (h.loopTime_mem hp) with ⟨τ, hτ, ep, cp⟩ | ⟨bp, ep⟩ <;>
      rcases h.cutLoop_cases (h.loopTime_mem hq) with ⟨σ, hσ, eq, cq⟩ | ⟨bq, eq⟩ <;>
        rw [ep, eq] at e
    · have he := h.eq_of_mem hτ.1 hσ.1 e
      have := (h.loopTime_mem hp).1
      have := (h.loopTime_mem hq).1
      have := (h.loopTime_mem hp).2
      have := (h.loopTime_mem hq).2
      rcases cp with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases cq with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
        linarith [h.scale]
    · refine absurd ?_ (h.corner_ne (one_mul 1) (one_mul 1) (neg_one_mul_self) bq hτ (-k) (-l))
      rw [e]
      ext <;> simp
    · exact absurd e (h.corner_ne (one_mul 1) (one_mul 1) neg_one_mul_self bp hσ k l)
    · have := congrArg (fun v : ℝ × ℝ × ℝ => v.1 + v.2.1)
        (h.corner_inj (one_mul 1) (one_mul 1) neg_one_mul_self bp (one_mul 1) (one_mul 1)
          neg_one_mul_self bq e)
      simp only [cornerPoint] at this
      linarith
  · set z := t₀ + ρ + (t₁ - t₀) * t
    rcases lt_or_ge z (t₁ - s / 2) with c | c
    · exact h.moving_far (c := 0) (by simpa using h.cutLoop_eventuallyEq_before c)
    rcases lt_or_ge z (t₁ + s) with c' | c'
    · exact h.moving_corner (one_mul 1) (one_mul 1)
        (cutLoop_eventuallyEq_corner ⟨by linarith, c'⟩)
    · exact h.moving_far (c := -(t₁ - t₀))
        (by simpa [sub_eq_add_neg] using h.cutLoop_eventuallyEq_after (by linarith))
  · rcases h.cutLoop_cases (h.loopTime_mem ht) with ⟨τ, -, e, -⟩ | ⟨b, e⟩
    exacts [.inl ⟨τ, e⟩, .inr ⟨_, _, _, _, one_mul 1, one_mul 1, neg_one_mul_self, b, e⟩]

theorem IsSelfCrossing.isStraightKnot_backKnot :
    IsStraightKnot h.backKnot ∧ AvoidsSides h.backKnot := by
  have hs := h.pos
  have hsm := h.contDiff_turnBack
  refine ⟨isStraightKnot_unitRepeat (hsm.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    ?_ (fun t ht => h.time_of_cases (f := fun t => turnBack M x s t₀ t₁ _) ?_)
    (fun p hp q hq k l e => ?_)
    fun t ht => deriv_affine (hsm.differentiable (by simp)) one_ne_zero ?_,
    avoidsSides_unitRepeat K J fun t ht => h.avoids_of_cases (f := fun t => turnBack M x s t₀ t₁ _)
      ?_⟩
  · exact h.turnBack_fit
  · rcases h.turnBack_cases (backTime_mem ht) with ⟨τ, -, e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    exacts [.inl ⟨τ, e⟩, .inr ⟨_, _, _, _, e⟩, .inr ⟨_, _, _, _, e⟩]
  · suffices t₀ - ρ + 1 * p = t₀ - ρ + 1 * q by linarith
    rcases h.turnBack_cases (backTime_mem hp) with ⟨τ, hτ, ep, cp⟩ | ⟨bp, ep⟩ | ⟨bp, ep⟩ <;>
      rcases h.turnBack_cases (backTime_mem hq) with
        ⟨σ, hσ, eq, cq⟩ | ⟨bq, eq⟩ | ⟨bq, eq⟩ <;> rw [ep, eq] at e
    · have he := h.eq_of_mem hτ.1 hσ.1 e
      rcases cp with ⟨c1, c2⟩ | ⟨⟨c1, c1'⟩, c2⟩ <;> rcases cq with ⟨d1, d2⟩ | ⟨⟨d1, d1'⟩, d2⟩
      · linarith
      · rcases c1 with c1 | c1 <;> linarith [h.le₁, h.scale]
      · rcases d1 with d1 | d1 <;> linarith [h.le₁, h.scale]
      · linarith
    · refine absurd ?_ (h.corner_ne neg_one_mul_self (one_mul 1) (one_mul 1) bq hτ (-k) (-l))
      rw [e]
      ext <;> simp
    · refine absurd ?_ (h.corner_ne (one_mul 1) neg_one_mul_self (one_mul 1) bq hτ (-k) (-l))
      rw [e]
      ext <;> simp
    · exact absurd e (h.corner_ne neg_one_mul_self (one_mul 1) (one_mul 1) bp hσ k l)
    · have := congrArg (fun v : ℝ × ℝ × ℝ => -v.1 + v.2.1)
        (h.corner_inj neg_one_mul_self (one_mul 1) (one_mul 1) bp neg_one_mul_self
          (one_mul 1) (one_mul 1) bq e)
      simp only [cornerPoint] at this
      linarith
    · have := h.corner_inj neg_one_mul_self (one_mul 1) (one_mul 1) bp (one_mul 1)
        neg_one_mul_self (one_mul 1) bq e
      have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) this
      have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) this
      simp only [cornerPoint] at e1 e2
      linarith [roundedDist_pos hs (t₀ - ρ + 1 * p - t₀), roundedDist_pos hs (t₀ - ρ + 1 * q - t₁)]
    · exact absurd e (h.corner_ne (one_mul 1) neg_one_mul_self (one_mul 1) bp hσ k l)
    · have := h.corner_inj (one_mul 1) neg_one_mul_self (one_mul 1) bp neg_one_mul_self
        (one_mul 1) (one_mul 1) bq e
      have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) this
      have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) this
      simp only [cornerPoint] at e1 e2
      linarith [roundedDist_pos hs (t₀ - ρ + 1 * p - t₁), roundedDist_pos hs (t₀ - ρ + 1 * q - t₀)]
    · have := congrArg (fun v : ℝ × ℝ × ℝ => v.1 - v.2.1)
        (h.corner_inj (one_mul 1) neg_one_mul_self (one_mul 1) bp (one_mul 1)
          neg_one_mul_self (one_mul 1) bq e)
      simp only [cornerPoint] at this
      linarith
  · set z := t₀ - ρ + 1 * t
    rcases lt_or_ge z (t₀ - s / 2) with c | c
    · exact h.moving_far (c := 0) (by simpa using h.turnBack_eventuallyEq_before c)
    rcases lt_or_ge z (t₀ + s) with c' | c'
    · exact h.moving_corner neg_one_mul_self (one_mul 1)
        (turnBack_eventuallyEq_corner ⟨by linarith, c'⟩)
    rcases lt_or_ge z (t₁ - s / 2) with e | e
    · rw [(h.turnBack_eventuallyEq_middle ⟨by linarith, e⟩).deriv_eq, deriv_comp_const_sub]
      simpa using h.knot.moving (t₀ + t₁ - z)
    rcases lt_or_ge z (t₁ + s) with e' | e'
    · exact h.moving_corner (one_mul 1) neg_one_mul_self
        (h.turnBack_eventuallyEq_corner' ⟨by linarith, e'⟩)
    · exact h.moving_far (c := 0)
        (by simpa using h.turnBack_eventuallyEq_after (by linarith))
  · rcases h.turnBack_cases (backTime_mem ht) with ⟨τ, -, e, -⟩ | ⟨b, e⟩ | ⟨b, e⟩
    exacts [.inl ⟨τ, e⟩, .inr ⟨_, _, _, _, neg_one_mul_self, one_mul 1, one_mul 1, b, e⟩,
      .inr ⟨_, _, _, _, one_mul 1, neg_one_mul_self, one_mul 1, b, e⟩]

/-- The shortcut and the loop that is cut off have no point in common. -/
theorem IsSelfCrossing.loopKnot_ne_shortKnot (p q : ℝ) (k l : ℤ) :
    h.loopKnot p ≠ h.shortKnot q + ((k : ℝ), (l : ℝ), 0) := by
  have hs := h.pos
  intro e
  simp only [IsSelfCrossing.loopKnot, IsSelfCrossing.shortKnot, unitRepeat] at e
  set a := cutLoop M x s t₀ t₁ (t₀ + ρ + (t₁ - t₀) * Int.fract p)
  set b := shortcut M x s t₀ t₁ (t₀ - ρ + (1 - (t₁ - t₀)) * Int.fract q)
  have e' : a = b + (((k + ⌊q⌋ * K : ℤ) : ℝ), ((l + ⌊q⌋ * J : ℤ) : ℝ), 0) := by
    simp only [Int.cast_zero, Prod.mk_zero_zero, smul_zero, add_zero] at e
    rw [e]
    ext <;> simp <;> ring
  have hp := h.loopTime_mem (t := Int.fract p) ⟨Int.fract_nonneg p, Int.fract_lt_one p⟩
  have hq := h.shortTime_mem (t := Int.fract q) ⟨Int.fract_nonneg q, Int.fract_lt_one q⟩
  rcases h.cutLoop_cases hp with ⟨τ, hτ, ep, cp⟩ | ⟨bp, ep⟩ <;>
    rcases h.shortcut_cases hq.1 hq.2 with ⟨σ, hσ, eq, cq⟩ | ⟨bq, eq⟩ <;>
      simp only [a, b, ep, eq] at e'
  · have he := h.eq_of_mem hτ.1 hσ.1 e'
    rcases cp with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases cq with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
      linarith [hp.1, hp.2, h.le₁, h.scale]
  · refine absurd ?_ (h.corner_ne (one_mul 1) (one_mul 1) (one_mul 1) bq hτ
      (-(k + ⌊q⌋ * K)) (-(l + ⌊q⌋ * J)))
    rw [e']
    ext <;> simp <;> ring
  · exact h.corner_ne (one_mul 1) (one_mul 1) neg_one_mul_self bp hσ _ _ e'
  · exact cornerPoint_ne hs (one_mul 1) (one_mul 1) _ _
      (h.corner_inj (one_mul 1) (one_mul 1) neg_one_mul_self bp (one_mul 1) (one_mul 1) (one_mul 1)
        bq e').symm

end Canon.PretzelTwoThree

end
