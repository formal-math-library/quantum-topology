/-
Motions of two neighbouring strands in logarithmic polar coordinates about the axis.
-/
import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Moving the two points of a letter about the axis

The slots `i` and `i + 1`, `1 ≤ i`, lie symmetrically about the height `midLog i` in the
logarithmic distance from the origin, at the heights `midLog i ± halfGap i`.  A pair path moves
them symmetrically in the direction seen from the origin and in that height; behind a word it
gives a loop of configurations, and two such loops are homotopic if at every time the two
directions or the two heights have the same strict sign.

## Main definitions

* `SkeinStructure.TorusLoops.Switch.pairPath`: the moving configuration.
* `SkeinStructure.TorusLoops.Switch.IsPairShape`: the conditions on the two coordinates.
* `SkeinStructure.TorusLoops.Switch.wordPath`: the strands of a word followed by a pair path.

## Main results

* `SkeinStructure.TorusLoops.Switch.sameOrderPattern_pairPath`: the comparison of two motions.
* `SkeinStructure.TorusLoops.Switch.sameOrderPattern_halfTurn`: the comparison with a letter.
-/

open Braid Set
open scoped ContDiff

noncomputable section

namespace SkeinStructure.TorusLoops.Switch

variable {n : ℕ} {i : Fin (n - 1)}

/-- The height half way between the slots `i` and `i + 1`, for `1 ≤ i`.  The slot `0` is the origin
and has no height; for `i = 0` this is `0`. -/
def midLog (i : Fin (n - 1)) : ℝ :=
  (Real.log i.val + Real.log (i.val + 1)) / 2

/-- Half the difference of the heights of the slots `i` and `i + 1`, for `1 ≤ i`.  For `i = 0` this
is `0`. -/
def halfGap (i : Fin (n - 1)) : ℝ :=
  (Real.log (i.val + 1) - Real.log i.val) / 2

/-- The two slots are at different heights. -/
theorem halfGap_pos (hi : 0 < i.val) : 0 < halfGap i := by
  have h : (0 : ℝ) < i.val := by exact_mod_cast hi
  have := Real.log_lt_log h (by linarith : (i.val : ℝ) < i.val + 1)
  unfold halfGap
  linarith

/-- The height of the lower slot. -/
theorem midLog_sub_halfGap (i : Fin (n - 1)) : midLog i - halfGap i = Real.log i.val := by
  unfold midLog halfGap
  ring

/-- The height of the upper slot. -/
theorem midLog_add_halfGap (i : Fin (n - 1)) : midLog i + halfGap i = Real.log (i.val + 1) := by
  unfold midLog halfGap
  ring

/-- The point of the picture plane at the height `h` seen in the direction `x` from the
origin. -/
def pairPoint (h x : ℝ) : ℂ :=
  (Real.exp h : ℂ) * (Circle.exp (-x) : ℂ)

/-- The first coordinate of a point. -/
theorem pairPoint_re (h x : ℝ) : (pairPoint h x).re = Real.exp h * Real.cos x := by
  rw [pairPoint, Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The second coordinate of a point. -/
theorem pairPoint_im (h x : ℝ) : (pairPoint h x).im = -(Real.exp h * Real.sin x) := by
  rw [pairPoint, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    mul_neg]

/-- The configuration in which the slot `i + 1` is moved to the height `midLog i + V` in the
direction `X` and the slot `i` symmetrically, for `1 ≤ i`.  For `i = 0` it is no motion of the
slots: with `X = 0` and `V = halfGap 0` the lower one is not at the origin but at `1`, on the upper
one. -/
def pairPath (i : Fin (n - 1)) (X V : ℝ → ℝ) (k : Fin n) (s : ℝ) : ℂ :=
  if k.val = i.val + 1 then pairPoint (midLog i + V s) (X s)
  else if k.val = i.val then pairPoint (midLog i - V s) (-X s)
  else (k.val : ℂ)

/-- The upper slot. -/
theorem pairPath_upper {k : Fin n} (hk : k.val = i.val + 1) (X V : ℝ → ℝ) (s : ℝ) :
    pairPath i X V k s = pairPoint (midLog i + V s) (X s) :=
  if_pos hk

/-- The lower slot. -/
theorem pairPath_lower {k : Fin n} (hk : k.val = i.val) (X V : ℝ → ℝ) (s : ℝ) :
    pairPath i X V k s = pairPoint (midLog i - V s) (-X s) := by
  rw [pairPath, if_neg (by omega), if_pos hk]

/-- The other slots rest. -/
theorem pairPath_other {k : Fin n} (hk : k.val ≠ i.val) (hk' : k.val ≠ i.val + 1) (X V : ℝ → ℝ)
    (s : ℝ) : pairPath i X V k s = (k.val : ℂ) := by
  rw [pairPath, if_neg hk', if_neg hk]

/-- With the coordinates of the slots nothing is moved. -/
theorem pairPath_of_eq (hi : 0 < i.val) {X V : ℝ → ℝ} {s : ℝ} (hX : X s = 0)
    (hV : V s = halfGap i) (k : Fin n) : pairPath i X V k s = (k.val : ℂ) := by
  have h : (0 : ℝ) < i.val := by exact_mod_cast hi
  by_cases hk : k.val = i.val
  · rw [pairPath_lower hk, hX, hV, midLog_sub_halfGap, pairPoint, Real.exp_log h, hk]
    simp
  by_cases hk' : k.val = i.val + 1
  · rw [pairPath_upper hk', hX, hV, midLog_add_halfGap, pairPoint,
      Real.exp_log (by linarith), hk']
    simp
  exact pairPath_other hk hk' X V s

/-- With the coordinates of the slots exchanged the two slots are exchanged. -/
theorem pairPath_of_eq_neg (hi : 0 < i.val) {X V : ℝ → ℝ} {s : ℝ} (hX : X s = 0)
    (hV : V s = -halfGap i) (k : Fin n) :
    pairPath i X V k s = ((BraidGroup.adjSwap n i k).val : ℂ) := by
  have h : (0 : ℝ) < i.val := by exact_mod_cast hi
  by_cases hk : k.val = i.val
  · rw [pairPath_lower hk, hX, hV, sub_neg_eq_add, midLog_add_halfGap, pairPoint,
      Real.exp_log (by linarith), adjSwap_val_left i hk]
    simp
  by_cases hk' : k.val = i.val + 1
  · rw [pairPath_upper hk', hX, hV, ← sub_eq_add_neg, midLog_sub_halfGap, pairPoint,
      Real.exp_log h, adjSwap_val_right i hk']
    simp
  rw [pairPath_other hk hk', adjSwap_val_other i hk hk']

/-- The coordinates of a pair stay small: the direction within `1/n` of `0` and the height
between those of the two slots. -/
def InBox (i : Fin (n - 1)) (X V : ℝ → ℝ) (s : ℝ) : Prop :=
  |X s| ≤ 1 / n ∧ |V s| ≤ halfGap i

/-- The moved points keep away from the other slots. -/
theorem pairPoint_re_mem (hi : 0 < i.val) {h x : ℝ} (hh : |h - midLog i| ≤ halfGap i)
    (hx : |x| ≤ 1 / n) :
    (pairPoint h x).re ∈ Ioc ((i.val : ℝ) - 1 / 2) (i.val + 1) := by
  have hI : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  have hn : (i.val : ℝ) + 2 ≤ n := by
    have : i.val + 2 ≤ n := by omega
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  have e1 : (i.val : ℝ) ≤ Real.exp h := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < i.val), ← midLog_sub_halfGap i]
    exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp h ≤ i.val + 1 := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < i.val + 1), ← midLog_add_halfGap i]
    exact Real.exp_le_exp.2 (by linarith)
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have hx2 : x ^ 2 ≤ (1 / n : ℝ) ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  rw [pairPoint_re]
  refine ⟨?_, (mul_le_of_le_one_right (Real.exp_pos h).le (Real.cos_le_one x)).trans e2⟩
  have hn0 : (0 : ℝ) < n := by linarith
  have h3 : (i.val : ℝ) * (1 - (1 / n : ℝ) ^ 2 / 2) > i.val - 1 / 2 := by
    have h4 : (i.val : ℝ) * (1 / n : ℝ) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith
    linarith
  have h5 : (0 : ℝ) ≤ 1 - (1 / n : ℝ) ^ 2 / 2 := by
    have : (1 / n : ℝ) ≤ 1 := by rw [div_le_one hn0]; linarith
    nlinarith [show (0 : ℝ) ≤ 1 / n by positivity]
  have h6 := mul_le_mul e1 (show 1 - (1 / n : ℝ) ^ 2 / 2 ≤ Real.cos x by linarith) h5
    (Real.exp_pos h).le
  linarith

/-- The first coordinates in a pair path. -/
theorem pairPath_re_mem (hi : 0 < i.val) {X V : ℝ → ℝ} {s : ℝ} (hb : InBox i X V s) {k : Fin n}
    (hk : k.val = i.val ∨ k.val = i.val + 1) :
    (pairPath i X V k s).re ∈ Ioc ((i.val : ℝ) - 1 / 2) (i.val + 1) := by
  rcases hk with hk | hk
  · rw [pairPath_lower hk]
    exact pairPoint_re_mem hi (by rw [sub_sub_cancel_left, abs_neg]; exact hb.2)
      (by rw [abs_neg]; exact hb.1)
  · rw [pairPath_upper hk]
    exact pairPoint_re_mem hi (by rw [add_sub_cancel_left]; exact hb.2) hb.1

/-- A slot outside a pair is on one side of it in both of two configurations. -/
theorem mul_pos_of_mem {k : Fin n} (hk : k.val ≠ i.val) (hk' : k.val ≠ i.val + 1) {u v : ℝ}
    (hu : u ∈ Ioo ((i.val : ℝ) - 1) (i.val + 2)) (hv : v ∈ Ioo ((i.val : ℝ) - 1) (i.val + 2)) :
    0 < (u - k.val) * (v - k.val) := by
  rcases (show k.val + 1 ≤ i.val ∨ i.val + 2 ≤ k.val by omega) with h | h
  · have : (k.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    exact mul_pos (by linarith [hu.1]) (by linarith [hv.1])
  · have : (i.val : ℝ) + 2 ≤ k.val := by exact_mod_cast h
    exact mul_pos_of_neg_of_neg (by linarith [hu.2]) (by linarith [hv.2])

/-- Two configurations in which the points of the pair are between the neighbours of the two
slots and the other points rest have the same order pattern if the pair has. -/
theorem sameOrderPattern_of_pair {p q : Fin n → ℂ}
    (hp : ∀ k : Fin n, k.val = i.val ∨ k.val = i.val + 1 →
      (p k).re ∈ Ioo ((i.val : ℝ) - 1) (i.val + 2))
    (hq : ∀ k : Fin n, k.val = i.val ∨ k.val = i.val + 1 →
      (q k).re ∈ Ioo ((i.val : ℝ) - 1) (i.val + 2))
    (hp' : ∀ k : Fin n, k.val ≠ i.val → k.val ≠ i.val + 1 → p k = (k.val : ℂ))
    (hq' : ∀ k : Fin n, k.val ≠ i.val → k.val ≠ i.val + 1 → q k = (k.val : ℂ))
    (hpair : ∀ k l : Fin n, k.val = i.val + 1 → l.val = i.val →
      0 < ((p k).re - (p l).re) * ((q k).re - (q l).re) ∨
        0 < ((p k).im - (p l).im) * ((q k).im - (q l).im)) :
    SameOrderPattern p q := by
  intro k l hkl
  have hv : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  by_cases hk : k.val = i.val ∨ k.val = i.val + 1 <;>
    by_cases hl : l.val = i.val ∨ l.val = i.val + 1
  · rcases hk with hk | hk <;> rcases hl with hl | hl
    · omega
    · rcases hpair l k hl hk with h | h
      · left; linarith
      · right; linarith
    · exact hpair k l hk hl
    · omega
  · obtain ⟨hl1, hl2⟩ := not_or.1 hl
    left
    rw [hp' l hl1 hl2, hq' l hl1 hl2, Complex.natCast_re]
    exact mul_pos_of_mem hl1 hl2 (hp k hk) (hq k hk)
  · obtain ⟨hk1, hk2⟩ := not_or.1 hk
    left
    rw [hp' k hk1 hk2, hq' k hk1 hk2, Complex.natCast_re, ← neg_sub (p l).re, ← neg_sub (q l).re,
      neg_mul_neg]
    exact mul_pos_of_mem hk1 hk2 (hp l hl) (hq l hl)
  · obtain ⟨hk1, hk2⟩ := not_or.1 hk
    obtain ⟨hl1, hl2⟩ := not_or.1 hl
    left
    rw [hp' k hk1 hk2, hq' k hk1 hk2, hp' l hl1 hl2, hq' l hl1 hl2, Complex.natCast_re,
      Complex.natCast_re]
    exact mul_self_pos.2 (sub_ne_zero.2 (by exact_mod_cast hv))

/-- The differences of the two points have the signs of their coordinates. -/
theorem exists_pair_sub (hi : 0 < i.val) {X V : ℝ → ℝ} {s : ℝ} (hb : InBox i X V s) {k l : Fin n}
    (hk : k.val = i.val + 1) (hl : l.val = i.val) :
    ∃ A B, (pairPath i X V k s).re - (pairPath i X V l s).re = A ∧
      (pairPath i X V k s).im - (pairPath i X V l s).im = B ∧
      (0 < V s → 0 < A) ∧ (V s < 0 → A < 0) ∧ (0 < X s → B < 0) ∧ (X s < 0 → 0 < B) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [pairPath_upper hk, pairPath_lower hl, pairPoint_re, pairPoint_re, pairPoint_im, pairPoint_im,
    Real.cos_neg, Real.sin_neg]
  have hn : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hX := hb.1
  have hpi := Real.two_le_pi
  have hlt : |X s| < 1 := lt_of_le_of_lt hX (by rw [div_lt_one (by linarith)]; linarith)
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hlt
  have hc : 0 < Real.cos (X s) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 := Real.exp_pos (midLog i + V s)
  have e2 := Real.exp_pos (midLog i - V s)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [Real.exp_lt_exp.2 (show midLog i - V s < midLog i + V s by linarith)]
  · nlinarith [Real.exp_lt_exp.2 (show midLog i + V s < midLog i - V s by linarith)]
  · have := Real.sin_pos_of_pos_of_lt_pi h (by linarith)
    nlinarith
  · have := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)
    nlinarith

/-- **Two motions of a pair.**  If the two directions or the two heights have the same strict
sign, the configurations have the same order pattern. -/
theorem sameOrderPattern_pairPath (hi : 0 < i.val) {X V X' V' : ℝ → ℝ} {s : ℝ}
    (hb : InBox i X V s) (hb' : InBox i X' V' s) (h : 0 < X s * X' s ∨ 0 < V s * V' s) :
    SameOrderPattern (fun k => pairPath i X V k s) (fun k => pairPath i X' V' k s) := by
  have hsub : Ioc ((i.val : ℝ) - 1 / 2) (i.val + 1) ⊆ Ioo ((i.val : ℝ) - 1) (i.val + 2) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine sameOrderPattern_of_pair (fun k hk => hsub (pairPath_re_mem hi hb hk))
    (fun k hk => hsub (pairPath_re_mem hi hb' hk)) (fun k h1 h2 => pairPath_other h1 h2 X V s)
    (fun k h1 h2 => pairPath_other h1 h2 X' V' s) fun k l hk hl => ?_
  obtain ⟨A, B, hA, hB, a1, a2, b1, b2⟩ := exists_pair_sub hi hb hk hl
  obtain ⟨A', B', hA', hB', a1', a2', b1', b2'⟩ := exists_pair_sub hi hb' hk hl
  simp only [hA, hB, hA', hB']
  rcases h with h | h
  · right
    rcases lt_trichotomy (X s) 0 with h0 | h0 | h0
    · exact mul_pos (b2 h0) (b2' (neg_of_mul_pos_right h h0.le))
    · simp [h0] at h
    · exact mul_pos_of_neg_of_neg (b1 h0) (b1' (pos_of_mul_pos_right h h0.le))
  · left
    rcases lt_trichotomy (V s) 0 with h0 | h0 | h0
    · exact mul_pos_of_neg_of_neg (a2 h0) (a2' (neg_of_mul_pos_right h h0.le))
    · simp [h0] at h
    · exact mul_pos (a1 h0) (a1' (pos_of_mul_pos_right h h0.le))

/-- The sense in which a letter turns, as seen from the origin. -/
def letterSign (b : Bool) : ℝ :=
  bif b then 1 else -1

/-- **A motion of a pair and a letter.**  If the height has the sign of the difference of the
first coordinates of the letter or the direction turns in the sense of the letter, the
configurations have the same order pattern. -/
theorem sameOrderPattern_halfTurn (hi : 0 < i.val) (b : Bool) {X V : ℝ → ℝ} {s : ℝ}
    (hb : InBox i X V s)
    (h : 0 < V s * Real.cos (Real.pi * Real.smoothTransition s) ∨
      0 < X s * (letterSign b * crossBump s)) :
    SameOrderPattern (fun k => halfTurn (i, b) k s) (fun k => pairPath i X V k s) := by
  have hsub : Ioc ((i.val : ℝ) - 1 / 2) (i.val + 1) ⊆ Ioo ((i.val : ℝ) - 1) (i.val + 2) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine sameOrderPattern_of_pair (fun k hk => ?_) (fun k hk => hsub (pairPath_re_mem hi hb hk))
    (fun k h1 h2 => halfTurn_other (i, b) h1 h2 s) (fun k h1 h2 => pairPath_other h1 h2 X V s)
    fun k l hk hl => ?_
  · rcases hk with hk | hk
    · exact ⟨by linarith [(halfTurn_left_re (i, b) hk s).1],
        by linarith [(halfTurn_left_re (i, b) hk s).2]⟩
    · exact ⟨by linarith [(halfTurn_right_re (i, b) hk s).1],
        by linarith [(halfTurn_right_re (i, b) hk s).2]⟩
  obtain ⟨A, B, hA, hB, a1, a2, b1, b2⟩ := exists_pair_sub hi hb hk hl
  simp only [hA, hB, halfTurn_right_re_eq (i, b) hk, halfTurn_left_re_eq (i, b) hl,
    halfTurn_right_im (i, b) hk, halfTurn_left_im (i, b) hl]
  rcases h with h | h
  · left
    have hA' : 0 < Real.cos (Real.pi * Real.smoothTransition s) * A := by
      rcases lt_trichotomy (V s) 0 with h0 | h0 | h0
      · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right h h0.le) (a2 h0)
      · simp [h0] at h
      · exact mul_pos (pos_of_mul_pos_right h h0.le) (a1 h0)
    linarith
  · right
    have hB' : 0 < -(letterSign b * crossBump s) * B := by
      rcases lt_trichotomy (X s) 0 with h0 | h0 | h0
      · exact mul_pos (neg_pos.2 (neg_of_mul_pos_right h h0.le)) (b2 h0)
      · simp [h0] at h
      · exact mul_pos_of_neg_of_neg (neg_neg_of_pos (pos_of_mul_pos_right h h0.le)) (b1 h0)
    cases b <;> simp only [letterSign, cond_true, cond_false] at hB' ⊢ <;> linarith

/-- The coordinates of a pair path which ends with the height `τ halfGap i`. -/
structure IsPairShape (i : Fin (n - 1)) (X V : ℝ → ℝ) (τ : ℝ) : Prop where
  /-- The direction is smooth. -/
  contDiff_dir : ContDiff ℝ ∞ X
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ V
  /-- Before the time `0` the direction is `0`. -/
  dir_of_nonpos : ∀ s, s ≤ 0 → X s = 0
  /-- From the time `1` on the direction is `0`. -/
  dir_of_one_le : ∀ s, 1 ≤ s → X s = 0
  /-- Before the time `0` the height is that of the slots. -/
  height_of_nonpos : ∀ s, s ≤ 0 → V s = halfGap i
  /-- The final height. -/
  height_of_one_le : ∀ s, 1 ≤ s → V s = τ * halfGap i
  /-- The pair stays in its box. -/
  inBox : ∀ s, InBox i X V s

/-- The strands of a word followed by a pair path, for `1 ≤ i`.  For `i = 0` the pair does not start
where the word ends. -/
def wordPath (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (X V : ℝ → ℝ) (a : Fin n)
    (t : ℝ) : ℂ :=
  strand v a t + (pairPath i X V (strandPerm v a) (t - v.length) - ((strandPerm v a).val : ℂ))

variable {v : List (Fin (n - 1) × Bool)} {X V : ℝ → ℝ} {τ : ℝ}

/-- Until the end of the word the path follows the word. -/
theorem wordPath_of_le (hi : 0 < i.val) (h : IsPairShape i X V τ) (a : Fin n) {t : ℝ}
    (ht : t ≤ v.length) : wordPath v i X V a t = strand v a t := by
  rw [wordPath, pairPath_of_eq hi (h.dir_of_nonpos _ (by linarith))
    (h.height_of_nonpos _ (by linarith)), sub_self, add_zero]

/-- After the word the path follows the pair. -/
theorem wordPath_of_ge (a : Fin n) {t : ℝ} (ht : (v.length : ℝ) ≤ t) :
    wordPath v i X V a t = pairPath i X V (strandPerm v a) (t - v.length) := by
  rw [wordPath, strand_of_length_le v a ht, add_sub_cancel]

/-- The strands of a word followed by a pair path are paths of a braid, with the permutation of
the word followed by `ρ` if the pair ends in the slots given by `ρ`. -/
theorem isBraidPath_wordPath (hi : 0 < i.val) (h : IsPairShape i X V τ) {ρ : Equiv.Perm (Fin n)}
    (hρ : ∀ k s, 1 ≤ s → pairPath i X V k s = ((ρ k).val : ℂ)) :
    IsBraidPath (ρ * strandPerm v) (wordPath v i X V) (v.length + 1) where
  nonneg := by positivity
  contDiff a := by
    have hs : ContDiff ℝ ∞ fun t : ℝ => t - v.length := contDiff_id.sub contDiff_const
    have hp : ∀ k, ContDiff ℝ ∞ (pairPath i X V k) := fun k => by
      have hpt : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
          ContDiff ℝ ∞ fun s => pairPoint (f s) (g s) := fun hf hg => by
        simp only [pairPoint, Circle.coe_exp]
        exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hf)).mul
          (((Complex.ofRealCLM.contDiff.comp hg.neg).mul contDiff_const).cexp)
      by_cases hk : k.val = i.val
      · rw [funext (pairPath_lower hk X V)]
        exact hpt (contDiff_const.sub h.contDiff_height) h.contDiff_dir.neg
      by_cases hk' : k.val = i.val + 1
      · rw [funext (pairPath_upper hk' X V)]
        exact hpt (contDiff_const.add h.contDiff_height) h.contDiff_dir
      rw [funext (pairPath_other hk hk' X V)]
      exact contDiff_const
    exact (contDiff_strand v a).add (((hp _).comp hs).sub contDiff_const)
  of_nonpos a t ht := by
    rw [wordPath_of_le hi h a (ht.trans (Nat.cast_nonneg _)), strand_of_nonpos v a ht]
  of_le a t ht := by
    rw [wordPath_of_ge a (by linarith), hρ _ _ (by linarith), Equiv.Perm.mul_apply]
  re_lt a t := by
    rcases le_total t v.length with ht | ht
    · rw [wordPath_of_le hi h a ht]
      linarith [(strand_re_mem v a t).2]
    · rw [wordPath_of_ge a ht]
      set k := strandPerm v a
      have hn : (i.val : ℝ) + 2 ≤ n := by
        have : i.val + 2 ≤ n := by omega
        exact_mod_cast this
      by_cases hk : k.val = i.val ∨ k.val = i.val + 1
      · linarith [(pairPath_re_mem hi (h.inBox (t - v.length)) hk).2]
      · obtain ⟨h1, h2⟩ := not_or.1 hk
        rw [pairPath_other h1 h2, Complex.natCast_re]
        exact_mod_cast k.isLt

/-- Two words followed by pair paths have the same order pattern if the pairs compare. -/
theorem sameOrderPattern_wordPath (hi : 0 < i.val) {X' V' : ℝ → ℝ} {τ' : ℝ}
    (h : IsPairShape i X V τ) (h' : IsPairShape i X' V' τ')
    (hs : ∀ s, 0 < s → 0 < X s * X' s ∨ 0 < V s * V' s) (t : ℝ) :
    SameOrderPattern (fun a => wordPath v i X V a t) (fun a => wordPath v i X' V' a t) := by
  rcases le_or_gt t v.length with ht | ht
  · simp only [wordPath_of_le hi h _ ht, wordPath_of_le hi h' _ ht]
    exact sameOrderPattern_self (strand_injective v t)
  · simp only [wordPath_of_ge _ ht.le]
    exact (sameOrderPattern_pairPath hi (h.inBox _) (h'.inBox _)
      (hs _ (sub_pos.2 ht))).comp_injective (strandPerm v).injective

/-- A word followed by a letter has the same order pattern as the word followed by a pair path,
if the pair compares with the letter. -/
theorem sameOrderPattern_strand_wordPath (hi : 0 < i.val) (b : Bool) (h : IsPairShape i X V τ)
    (hs : ∀ s, 0 < s → 0 < V s * Real.cos (Real.pi * Real.smoothTransition s) ∨
      0 < X s * (letterSign b * crossBump s)) (t : ℝ) :
    SameOrderPattern (fun a => strand (v ++ [(i, b)]) a t)
      (fun a => wordPath v i X V a t) := by
  rcases le_or_gt t v.length with ht | ht
  · simp only [wordPath_of_le hi h _ ht, strand_append_of_le _ _ _ ht]
    exact sameOrderPattern_self (strand_injective v t)
  · have he : ∀ k : Fin n, strand [(i, b)] k (t - v.length) = halfTurn (i, b) k (t - v.length) := by
      intro k
      rcases le_or_gt (t - v.length) 1 with h1 | h1
      · exact if_pos h1
      · rw [strand_of_length_le _ _ (by simpa using h1.le), halfTurn_of_one_le (i, b) k h1.le]
        rfl
    simp only [wordPath_of_ge _ ht.le, strand_append_of_ge _ _ _ ht.le, he]
    exact (sameOrderPattern_halfTurn hi b (h.inBox _)
      (hs _ (sub_pos.2 ht))).comp_injective (strandPerm v).injective

/-- A word followed by a resting pair is the word. -/
theorem wordPath_const (hi : 0 < i.val) :
    wordPath v i (fun _ => 0) (fun _ => halfGap i) = strand v := by
  funext a t
  rw [wordPath, pairPath_of_eq hi (X := fun _ => 0) (V := fun _ => halfGap i) rfl rfl, sub_self,
    add_zero]

end SkeinStructure.TorusLoops.Switch
