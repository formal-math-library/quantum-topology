/-
The strip of a smoothing: the set swept out by a window.
-/
import Canon.Lemmas.Skein.Kauffman.SlideStandard
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip

/-!
# The strip of a smoothing: the set swept out by a window

The strip `Skein.KauffmanSphere.smoothingStrip v v'` turns the rounded corner of a standard
smoothing from the half-axis of direction `v` to the perpendicular half-axis of direction `v'`.
Between the parameters `-9/4` and `9/4` it sweeps out the part in the box of half-side `5/2` of
the band `Skein.KauffmanSphere.smoothingRegion v v'` around the corner
(`Skein.KauffmanSphere.image_smoothingStrip`).  A strand which follows the strip further along
the two arms sweeps out more of the band, and this file says how much: in the coordinates
`a = ⟨p, v⟩`, `b = ⟨p, v'⟩` of the plane, the window `[α, β]` of the strip, `α ≤ -9/4`,
`9/4 ≤ β`, sweeps out the part `a ≤ 1/4 - α`, `b ≤ β + 1/4` of the band.

## Main statements

* `Skein.KCF.image_smoothingStrip_Icc`: the set swept out by a window of the strip.
* `Skein.KCF.smoothingRegion_inter_standardBall`: the part of the band in the standard ball, in
  the coordinates along the two directions.
* `Skein.KCF.image_smoothingStrip_standardBall`: the window `[-11/4, 11/4]` sweeps out the part
  of the band in the standard ball.
* `Skein.KCF.image_smoothingStrip_Icc_comm`: the strip run through backwards sweeps out the same
  set.
* `Skein.KCF.image_window_of_piece`: a strand which on a window is a piece of another strip
  sweeps out a window of that strip.
-/

open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### Perpendicular axes -/

/-- Two consecutive axis directions are orthonormal, with determinant `κ = ±1`, and the two
coordinates along them are, up to sign, the two coordinates of the plane. -/
private theorem axis_corner {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    ∃ κ : ℝ, κ * κ = 1 ∧ (axis d').1 = -κ * (axis d).2 ∧ (axis d').2 = κ * (axis d).1 ∧
      (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 ∧
      ∀ x y : ℝ,
        (|x * (axis d).1 + y * (axis d).2| = |x| ∧ |x * (axis d').1 + y * (axis d').2| = |y|) ∨
        (|x * (axis d).1 + y * (axis d).2| = |y| ∧ |x * (axis d').1 + y * (axis d').2| = |x|) := by
  rcases h with rfl | rfl
  · refine ⟨1, ?_⟩
    fin_cases d <;> simp [axis]
  · refine ⟨-1, ?_⟩
    fin_cases d <;> simp [axis]

/-- Multiplication by a number of square `1` preserves the absolute value. -/
private theorem abs_mul_of_mul_self {κ : ℝ} (hκ : κ * κ = 1) (t : ℝ) : |κ * t| = |t| := by
  have h1 : |κ| = 1 := by
    have h2 : |κ| * |κ| = 1 := by rw [abs_mul_abs_self, hκ]
    nlinarith [abs_nonneg κ]
  rw [abs_mul, h1, one_mul]

/-- A point of the plane `z = 0` lies in the cube of half-side `c` if and only if its two
coordinates along two consecutive axis directions are at most `c` in absolute value. -/
private theorem forall_abs_le_iff {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) {c : ℝ} (hc : 0 ≤ c) :
    (∀ k, |p k| ≤ c) ↔ |p 0 * (axis d).1 + p 1 * (axis d).2| ≤ c ∧
      |p 0 * (axis d').1 + p 1 * (axis d').2| ≤ c := by
  obtain ⟨κ, -, -, -, -, hco⟩ := axis_corner h
  constructor
  · intro hk
    rcases hco (p 0) (p 1) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      exact ⟨hk 0, hk 1⟩
    · rw [h0, h1]
      exact ⟨hk 1, hk 0⟩
  · rintro ⟨hA, hB⟩ k
    have h2 : |p 2| ≤ c := by rwa [hp, abs_zero]
    rcases hco (p 0) (p 1) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0] at hA
      rw [h1] at hB
      fin_cases k
      · exact hA
      · exact hB
      · exact h2
    · rw [h0] at hA
      rw [h1] at hB
      fin_cases k
      · exact hB
      · exact hA
      · exact h2

/-! ### The band around the corner beyond the box -/

/-- Where one coordinate exceeds `5/2`, the inequality of the band around the corner says that
the other coordinate is at most `1/4` in absolute value. -/
private theorem abs_add_sub_smoothAbs_le_iff {a b : ℝ} (ha : 5 / 2 < a) :
    |a + b - smoothAbs (b - a)| ≤ 1 / 2 ↔ |b| ≤ 1 / 4 := by
  have key := abs_sub_smoothAbs_le_iff (x := a) (y := -b) (by rwa [abs_of_pos (by linarith)])
  have e1 : |-b - a| = |a + b| := by
    rw [← abs_neg]
    congr 1
    ring
  have e2 : smoothAbs (a + -b) = smoothAbs (b - a) := by
    rw [← smoothAbs_neg]
    congr 1
    ring
  rw [e1, e2, abs_neg] at key
  have h1 := one_le_smoothAbs (b - a)
  constructor
  · intro hab
    have hpos : 0 ≤ a + b := by linarith [(abs_le.1 hab).1]
    rw [← abs_of_nonneg hpos] at hab
    exact key.1 hab
  · intro hb
    have hpos : 0 ≤ a + b := by linarith [(abs_le.1 hb).1]
    have := key.2 hb
    rwa [abs_of_nonneg hpos] at this

/-- The two coordinates of a point of the band around a corner are at least `-1/4`. -/
private theorem neg_le_of_abs_add_sub_smoothAbs_le {a b : ℝ}
    (h : |a + b - smoothAbs (b - a)| ≤ 1 / 2) : -(1 / 4) ≤ a ∧ -(1 / 4) ≤ b := by
  have h1 := abs_le_smoothAbs (b - a)
  have h2 := abs_le.1 h
  have h3 := abs_le.1 h1
  constructor <;> linarith [h2.1, h3.1, h3.2]

/-- The two coordinates of a point of the flat strip along the entry direction. -/
private theorem flatEnd_entry_coord {d d' : Fin 4} {κ : ℝ}
    (hfst : (axis d').1 = -κ * (axis d).2) (hsnd : (axis d').2 = κ * (axis d).1)
    (hn : (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1) (r t : ℝ) :
    flatEnd (axis d) r t 0 * (axis d).1 + flatEnd (axis d) r t 1 * (axis d).2 = r ∧
      flatEnd (axis d) r t 0 * (axis d').1 + flatEnd (axis d) r t 1 * (axis d').2 =
        κ * t / 4 := by
  constructor
  · show (r * (axis d).1 - t / 4 * (axis d).2) * (axis d).1 +
      (r * (axis d).2 + t / 4 * (axis d).1) * (axis d).2 = r
    linear_combination r * hn
  · show (r * (axis d).1 - t / 4 * (axis d).2) * (axis d').1 +
      (r * (axis d).2 + t / 4 * (axis d).1) * (axis d').2 = κ * t / 4
    rw [hfst, hsnd]
    linear_combination (κ * t / 4) * hn

/-- The two coordinates of a point of the flat strip along the exit direction. -/
private theorem flatEnd_exit_coord {d d' : Fin 4} {κ : ℝ} (hκ : κ * κ = 1)
    (hfst : (axis d').1 = -κ * (axis d).2) (hsnd : (axis d').2 = κ * (axis d).1)
    (hn : (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1) (r t : ℝ) :
    flatEnd (axis d') r t 0 * (axis d).1 + flatEnd (axis d') r t 1 * (axis d).2 =
        -(κ * t) / 4 ∧
      flatEnd (axis d') r t 0 * (axis d').1 + flatEnd (axis d') r t 1 * (axis d').2 = r := by
  constructor
  · show (r * (axis d').1 - t / 4 * (axis d').2) * (axis d).1 +
      (r * (axis d').2 + t / 4 * (axis d').1) * (axis d).2 = -(κ * t) / 4
    rw [hfst, hsnd]
    linear_combination (-(κ * t) / 4) * hn
  · show (r * (axis d').1 - t / 4 * (axis d').2) * (axis d').1 +
      (r * (axis d').2 + t / 4 * (axis d').1) * (axis d').2 = r
    rw [hfst, hsnd]
    linear_combination (r * (κ * κ)) * hn + r * hκ

/-! ### The set swept out by a window -/

/-- **The set swept out by a window of the strip of a smoothing.**  The window `[α, β]` of the
strip which turns from the direction `v` to the direction `v'`, with `α ≤ -9/4` and `9/4 ≤ β`,
sweeps out the part of the band around the corner where the coordinate along `v` is at most
`1/4 - α` and the coordinate along `v'` is at most `β + 1/4`. -/
theorem image_smoothingStrip_Icc {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {α β : ℝ}
    (hα : α ≤ -(9 / 4)) (hβ : 9 / 4 ≤ β) :
    smoothingStrip (axis d) (axis d') '' (Icc α β ×ˢ Icc (-1 : ℝ) 1) =
      {p | p ∈ smoothingRegion (axis d) (axis d') ∧
        p 0 * (axis d).1 + p 1 * (axis d).2 ≤ 1 / 4 - α ∧
        p 0 * (axis d').1 + p 1 * (axis d').2 ≤ β + 1 / 4} := by
  obtain ⟨κ, hκ, hfst, hsnd, hn, -⟩ := axis_corner h
  apply Subset.antisymm
  · rintro _ ⟨⟨T, t⟩, ⟨hT, ht⟩, rfl⟩
    have ht' : |t| ≤ 1 := abs_le.2 ht
    have hκt : |κ * t / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_mul_of_mul_self hκ, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    rcases lt_or_ge T (-(9 / 4)) with h1 | h1
    · -- the entry end
      obtain ⟨hA, hB⟩ := flatEnd_entry_coord hfst hsnd hn (1 / 4 - T) (-t)
      rw [smoothingStrip_of_le h (by linarith) ht']
      have hB' : |κ * -t / 4| ≤ 1 / 4 := by
        rw [mul_neg, neg_div, abs_neg]
        exact hκt
      refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
      · show |flatEnd (axis d) (1 / 4 - T) (-t) 0 * (axis d).1 +
          flatEnd (axis d) (1 / 4 - T) (-t) 1 * (axis d).2 +
          (flatEnd (axis d) (1 / 4 - T) (-t) 0 * (axis d').1 +
            flatEnd (axis d) (1 / 4 - T) (-t) 1 * (axis d').2) -
          smoothAbs (flatEnd (axis d) (1 / 4 - T) (-t) 0 * (axis d').1 +
            flatEnd (axis d) (1 / 4 - T) (-t) 1 * (axis d').2 -
            (flatEnd (axis d) (1 / 4 - T) (-t) 0 * (axis d).1 +
              flatEnd (axis d) (1 / 4 - T) (-t) 1 * (axis d).2))| ≤ 1 / 2
        rw [hA, hB]
        exact (abs_add_sub_smoothAbs_le_iff (by linarith)).2 hB'
      · rw [hA]
        linarith [hT.1]
      · rw [hB]
        linarith [(abs_le.1 hB').2]
    rcases le_or_gt T (9 / 4) with h2 | h2
    · -- the part in the box
      obtain ⟨hreg, hbox⟩ := (image_smoothingStrip h).subset
        (mem_image_of_mem _ (show (T, t) ∈ Icc (-(9 / 4) : ℝ) (9 / 4) ×ˢ Icc (-1 : ℝ) 1 from
          ⟨⟨h1, h2⟩, ht⟩))
      obtain ⟨hA, hB⟩ := (forall_abs_le_iff h hreg.1 (by norm_num)).1 hbox
      exact ⟨hreg, by linarith [(abs_le.1 hA).2], by linarith [(abs_le.1 hB).2]⟩
    · -- the exit end
      obtain ⟨hA, hB⟩ := flatEnd_exit_coord hκ hfst hsnd hn (T + 1 / 4) t
      rw [smoothingStrip_of_ge h (by linarith) ht']
      have hA' : |-(κ * t) / 4| ≤ 1 / 4 := by
        rw [neg_div, abs_neg]
        exact hκt
      refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
      · show |flatEnd (axis d') (T + 1 / 4) t 0 * (axis d).1 +
          flatEnd (axis d') (T + 1 / 4) t 1 * (axis d).2 +
          (flatEnd (axis d') (T + 1 / 4) t 0 * (axis d').1 +
            flatEnd (axis d') (T + 1 / 4) t 1 * (axis d').2) -
          smoothAbs (flatEnd (axis d') (T + 1 / 4) t 0 * (axis d').1 +
            flatEnd (axis d') (T + 1 / 4) t 1 * (axis d').2 -
            (flatEnd (axis d') (T + 1 / 4) t 0 * (axis d).1 +
              flatEnd (axis d') (T + 1 / 4) t 1 * (axis d).2))| ≤ 1 / 2
        rw [hA, hB, add_comm, ← smoothAbs_neg, neg_sub]
        exact (abs_add_sub_smoothAbs_le_iff (by linarith)).2 hA'
      · rw [hA]
        linarith [(abs_le.1 hA').2]
      · rw [hB]
        linarith [hT.2]
  · rintro p ⟨hp, hpA, hpB⟩
    by_cases hbox : p ∈ crossBox
    · obtain ⟨⟨T, t⟩, ⟨hT, ht⟩, rfl⟩ := (image_smoothingStrip h).superset ⟨hp, hbox⟩
      exact ⟨(T, t), ⟨⟨by linarith [hT.1], by linarith [hT.2]⟩, ht⟩, rfl⟩
    · obtain ⟨hp2, hreg⟩ := hp
      change |p 0 * (axis d).1 + p 1 * (axis d).2 + (p 0 * (axis d').1 + p 1 * (axis d').2) -
        smoothAbs (p 0 * (axis d').1 + p 1 * (axis d').2 -
          (p 0 * (axis d).1 + p 1 * (axis d).2))| ≤ 1 / 2 at hreg
      have hbox' := fun hAB => hbox ((forall_abs_le_iff h hp2 (by norm_num)).2 hAB)
      obtain ⟨hA0, hB0⟩ := neg_le_of_abs_add_sub_smoothAbs_le hreg
      -- the two coordinates of the point
      have e0 : p 0 = (p 0 * (axis d).1 + p 1 * (axis d).2) * (axis d).1 +
          (p 0 * (axis d').1 + p 1 * (axis d').2) * (axis d').1 := by
        rw [hfst, hsnd]
        linear_combination (-(p 0)) * hn +
          (p 1 * (axis d).1 * (axis d).2 - p 0 * (axis d).2 * (axis d).2) * hκ
      have e1 : p 1 = (p 0 * (axis d).1 + p 1 * (axis d).2) * (axis d).2 +
          (p 0 * (axis d').1 + p 1 * (axis d').2) * (axis d').2 := by
        rw [hfst, hsnd]
        linear_combination (-(p 1)) * hn - (p 1 * (axis d).1 * (axis d).1) * hκ +
          (p 0 * (axis d).1 * (axis d).2) * hκ
      generalize p 0 * (axis d).1 + p 1 * (axis d).2 = A at hreg hbox' hA0 hB0 hpA hpB e0 e1
      generalize p 0 * (axis d').1 + p 1 * (axis d').2 = B at hreg hbox' hA0 hB0 hpA hpB e0 e1
      rcases lt_or_ge (5 / 2) A with hA | hA
      · -- a point of the entry arm
        have hB := (abs_add_sub_smoothAbs_le_iff hA).1 hreg
        have ht : |-(4 * κ * B)| ≤ 1 := by
          rw [abs_neg, mul_assoc, abs_mul, abs_mul_of_mul_self hκ,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        refine ⟨(1 / 4 - A, -(4 * κ * B)), ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩, ?_⟩
        rw [smoothingStrip_of_le h (by linarith) ht]
        ext i
        fin_cases i
        · show (1 / 4 - (1 / 4 - A)) * (axis d).1 - -(-(4 * κ * B)) / 4 * (axis d).2 = p 0
          rw [e0, hfst]
          ring
        · show (1 / 4 - (1 / 4 - A)) * (axis d).2 + -(-(4 * κ * B)) / 4 * (axis d).1 = p 1
          rw [e1, hsnd]
          ring
        · exact hp2.symm
      · -- a point of the exit arm
        have hB : 5 / 2 < B := by
          by_contra hB
          rw [not_lt] at hB
          exact hbox' ⟨abs_le.2 ⟨by linarith, hA⟩, abs_le.2 ⟨by linarith, hB⟩⟩
        have hreg' : |B + A - smoothAbs (A - B)| ≤ 1 / 2 := by
          rwa [add_comm, ← smoothAbs_neg, neg_sub]
        have hA' := (abs_add_sub_smoothAbs_le_iff hB).1 hreg'
        have ht : |-(4 * κ * A)| ≤ 1 := by
          rw [abs_neg, mul_assoc, abs_mul, abs_mul_of_mul_self hκ,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        refine ⟨(B - 1 / 4, -(4 * κ * A)), ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩, ?_⟩
        rw [smoothingStrip_of_ge h (by linarith) ht]
        ext i
        fin_cases i
        · show (B - 1 / 4 + 1 / 4) * (axis d').1 - -(4 * κ * A) / 4 * (axis d').2 = p 0
          rw [e0, hsnd]
          linear_combination (A * (axis d).1) * hκ
        · show (B - 1 / 4 + 1 / 4) * (axis d').2 + -(4 * κ * A) / 4 * (axis d').1 = p 1
          rw [e1, hfst]
          linear_combination (A * (axis d).2) * hκ
        · exact hp2.symm

/-- The part in the standard ball of the band around a corner, in the coordinates along the two
directions: both are at most `3`. -/
theorem smoothingRegion_inter_standardBall {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    smoothingRegion (axis d) (axis d') ∩ standardBall =
      {p | p ∈ smoothingRegion (axis d) (axis d') ∧ p 0 * (axis d).1 + p 1 * (axis d).2 ≤ 3 ∧
        p 0 * (axis d').1 + p 1 * (axis d').2 ≤ 3} := by
  ext p
  constructor
  · rintro ⟨hp, hball⟩
    obtain ⟨hA, hB⟩ := (forall_abs_le_iff h hp.1 (by norm_num)).1 hball
    exact ⟨hp, (abs_le.1 hA).2, (abs_le.1 hB).2⟩
  · rintro ⟨hp, hA, hB⟩
    obtain ⟨hA0, hB0⟩ := neg_le_of_abs_add_sub_smoothAbs_le hp.2
    exact ⟨hp, (forall_abs_le_iff h hp.1 (by norm_num)).2
      ⟨abs_le.2 ⟨by linarith, hA⟩, abs_le.2 ⟨by linarith, hB⟩⟩⟩

/-- The window `[-11/4, 11/4]` of the strip of a smoothing sweeps out the part in the standard
ball of the band around the corner. -/
theorem image_smoothingStrip_standardBall {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    smoothingStrip (axis d) (axis d') '' (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      smoothingRegion (axis d) (axis d') ∩ standardBall := by
  rw [image_smoothingStrip_Icc h (by norm_num) (by norm_num), smoothingRegion_inter_standardBall h]
  norm_num

/-- The strip of a corner run through backwards sweeps out the same set: the window `[-β, -α]`
of the strip which turns from `v'` to `v` is the window `[α, β]` of the strip which turns from
`v` to `v'`. -/
theorem image_smoothingStrip_Icc_comm {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {α β : ℝ}
    (hα : α ≤ -(9 / 4)) (hβ : 9 / 4 ≤ β) :
    smoothingStrip (axis d') (axis d) '' (Icc (-β) (-α) ×ˢ Icc (-1 : ℝ) 1) =
      smoothingStrip (axis d) (axis d') '' (Icc α β ×ˢ Icc (-1 : ℝ) 1) := by
  have h' : d = d' + 1 ∨ d = d' + 3 := by
    revert h
    revert d d'
    decide
  rw [image_smoothingStrip_Icc h hα hβ,
    image_smoothingStrip_Icc h' (by linarith) (by linarith), smoothingRegion_comm]
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

/-! ### The set swept out by a window of a glued strand -/

/-- A strip which on a window is a piece `P`, run through with the clock `f` and the transverse
sign `e`, sweeps out the window of `P` onto which the clock maps its window. -/
theorem image_window_of_piece {F : Type*} {σ P : ℝ × ℝ → F} {a b c d e : ℝ} {f g : ℝ → ℝ}
    (he : e = 1 ∨ e = -1)
    (h : ∀ m ∈ Icc a b, ∀ s ∈ Icc (-1 : ℝ) 1, σ (m, s) = P (f m, e * s))
    (hf : ∀ m ∈ Icc a b, f m ∈ Icc c d) (hg : ∀ τ ∈ Icc c d, g τ ∈ Icc a b ∧ f (g τ) = τ) :
    σ '' (Icc a b ×ˢ Icc (-1 : ℝ) 1) = P '' (Icc c d ×ˢ Icc (-1 : ℝ) 1) := by
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 := by
    rintro s ⟨h1, h2⟩
    rcases he with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hee : e * e = 1 := by
    rcases he with rfl | rfl <;> norm_num
  ext x
  constructor
  · rintro ⟨⟨m, s⟩, ⟨hm, hs⟩, rfl⟩
    exact ⟨(f m, e * s), ⟨hf m hm, hes s hs⟩, (h m hm s hs).symm⟩
  · rintro ⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩
    obtain ⟨hgτ, hfg⟩ := hg τ hτ
    refine ⟨(g τ, e * s), ⟨hgτ, hes s hs⟩, ?_⟩
    rw [h _ hgτ _ (hes s hs), hfg, ← mul_assoc, hee, one_mul]

end Skein.KCF
