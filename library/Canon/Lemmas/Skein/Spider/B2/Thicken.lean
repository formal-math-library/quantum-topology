/-
Doubling the double chords of a coloured matching.
-/
import Canon.Lemmas.Skein.Spider.B2.Chords

/-!
# Two points for a double strand

A double chord of a coloured matching becomes two crossing chords on the points of the word.

* `Skein.B2.letterAt`: the letter of a point.
* `Skein.B2.thicken`: the matching on the points.
* `Skein.B2.Good.isMatching_thicken`, `Skein.B2.Good.threeFree_thicken`: its properties.
-/

namespace Skein.B2

open Strand

variable {w : List Strand} {f : ℕ → ℕ} {i j y z : ℕ} {c d : Strand} {e e' : ℕ}

/-- The points of a concatenation. -/
theorem points_append (a b : List Strand) : points (a ++ b) = points a + points b := by
  simp [points]

/-- The first point after a letter. -/
theorem offset_succ (h : w[i]? = some c) : offset w (i + 1) = offset w i + width c := by
  simp [offset, points, List.take_add_one, h]

/-- Offsets increase. -/
theorem offset_mono (w : List Strand) (h : i ≤ j) : offset w i ≤ offset w j := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih =>
    refine ih.trans ?_
    simp [offset, points, List.take_add_one]

/-- A letter ends before the next ones begin. -/
theorem offset_add_width_le (h : w[i]? = some c) (hij : i < j) :
    offset w i + width c ≤ offset w j :=
  offset_succ h ▸ offset_mono w hij

/-- The offset after the word. -/
theorem offset_of_length_le (h : w.length ≤ i) : offset w i = points w := by
  rw [offset, List.take_of_length_le h]

/-- The points of a letter are points of the word. -/
theorem offset_add_lt (h : w[i]? = some c) (he : e < width c) : offset w i + e < points w := by
  have := offset_add_width_le h (List.getElem?_eq_some_iff.1 h).1
  rw [offset_of_length_le le_rfl] at this
  omega

/-- Points of different letters are ordered as the letters. -/
theorem offset_add_lt_iff (hi : w[i]? = some c) (he : e < width c) (hj : w[j]? = some d)
    (he' : e' < width d) (hij : i ≠ j) : offset w i + e < offset w j + e' ↔ i < j := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := offset_add_width_le hi h
    exact iff_of_true (by omega) h
  · have := offset_add_width_le hj h
    exact iff_of_false (by omega) (by omega)

/-- A point determines its letter. -/
theorem offset_add_inj (hi : w[i]? = some c) (he : e < width c) (hj : w[j]? = some d)
    (he' : e' < width d) (h : offset w i + e = offset w j + e') : i = j ∧ e = e' := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have := offset_add_width_le hi hij
    omega
  · exact ⟨rfl, by omega⟩
  · have := offset_add_width_le hj hij
    omega

/-- The letter of a point. -/
def letterAt (w : List Strand) (y : ℕ) : ℕ :=
  Nat.findGreatest (fun i => offset w i ≤ y) w.length

/-- A point lies in its letter. -/
theorem exists_eq_offset_add (hy : y < points w) :
    ∃ c e, w[letterAt w y]? = some c ∧ e < width c ∧ y = offset w (letterAt w y) + e := by
  have h₀ : offset w (letterAt w y) ≤ y :=
    Nat.findGreatest_spec (P := fun i => offset w i ≤ y) (Nat.zero_le _) (by simp [offset, points])
  have h₁ : letterAt w y ≤ w.length := Nat.findGreatest_le _
  have h₂ : letterAt w y < w.length := by
    refine lt_of_le_of_ne h₁ fun e => ?_
    rw [e, offset_of_length_le le_rfl] at h₀
    omega
  have h₃ : ¬ offset w (letterAt w y + 1) ≤ y :=
    Nat.findGreatest_is_greatest (P := fun i => offset w i ≤ y) (k := letterAt w y + 1)
      (Nat.lt_succ_self _) h₂
  have hc := List.getElem?_eq_getElem h₂
  rw [offset_succ hc] at h₃
  exact ⟨_, y - offset w (letterAt w y), hc, by omega, by omega⟩

/-- The letter of a point of a letter. -/
theorem letterAt_offset_add (hi : w[i]? = some c) (he : e < width c) :
    letterAt w (offset w i + e) = i := by
  obtain ⟨d, e', hd, he', h⟩ := exists_eq_offset_add (offset_add_lt hi he)
  exact (offset_add_inj hi he hd he' h).1.symm

/-- The matching of the points of a word given by one of its letters. -/
def thicken (w : List Strand) (f : ℕ → ℕ) (y : ℕ) : ℕ :=
  if y < points w then offset w (f (letterAt w y)) + (y - offset w (letterAt w y)) else y

/-- The matching on the points of a letter. -/
theorem thicken_offset_add (hi : w[i]? = some c) (he : e < width c) :
    thicken w f (offset w i + e) = offset w (f i) + e := by
  simp [thicken, offset_add_lt hi he, letterAt_offset_add hi he]

namespace Good

/-- The points are matched. -/
theorem isMatching_thicken (h : Good w f) : IsMatching (points w) (thicken w f) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_, fun y hy => by simp [thicken, hy.not_gt]⟩
  all_goals by_cases hy' : y < points w
  all_goals first
    | (exfalso; omega)
    | (simp [thicken, hy']; done)
    | obtain ⟨c, e, hc, he, hy₀⟩ := exists_eq_offset_add hy'
      rw [hy₀, thicken_offset_add hc he]
  · exact offset_add_lt ((h.colour _).trans hc) he
  · exact fun e' => h.matching.ne _ (List.getElem?_eq_some_iff.1 hc).1
      (offset_add_inj ((h.colour _).trans hc) he hc he e').1
  · rw [thicken_offset_add ((h.colour _).trans hc) he, h.matching.invol]

/-- Chords of different chords cross as these do. -/
theorem crosses_thicken (h : Good w f) (hi : w[i]? = some c) (he : e < width c)
    (hj : w[j]? = some d) (he' : e' < width d) (h₁ : j ≠ i) (h₂ : j ≠ f i) :
    Crosses (thicken w f) (offset w i + e) (offset w j + e') ↔ Crosses f i j := by
  have hi' := (h.colour i).trans hi
  have hj' := (h.colour j).trans hj
  have h₃ : f j ≠ i := fun e => h₂ (by rw [← e, h.matching.invol])
  have h₄ : f j ≠ f i := fun e => h₁ (h.matching.injective e)
  have := offset_add_lt_iff hi he hj he' h₁.symm
  have := offset_add_lt_iff hj he' hi he h₁
  have := offset_add_lt_iff hi' he hj he' h₂.symm
  have := offset_add_lt_iff hj he' hi' he h₂
  have := offset_add_lt_iff hi he hj' he' h₃.symm
  have := offset_add_lt_iff hj' he' hi he h₃
  have := offset_add_lt_iff hi' he hj' he' h₄.symm
  have := offset_add_lt_iff hj' he' hi' he h₄
  simp only [Crosses, Inside, thicken_offset_add hi he, thicken_offset_add hj he']
  omega

/-- The two points of a double letter lie on crossing chords. -/
theorem crosses_thicken_double (h : Good w f) (hi : w[i]? = some Strand.double) :
    Crosses (thicken w f) (offset w i) (offset w i + 1) := by
  have hi' := (h.colour i).trans hi
  have e₀ := thicken_offset_add (f := f) hi (e := 0) (by decide)
  have e₁ := thicken_offset_add (f := f) hi (e := 1) (by decide)
  have hlt : i < w.length := (List.getElem?_eq_some_iff.1 hi).1
  rw [Nat.add_zero, Nat.add_zero] at e₀
  simp only [Crosses, Inside, e₀, e₁]
  rcases Nat.lt_or_gt_of_ne (h.matching.ne i hlt) with hl | hl
  · have := offset_add_width_le hi' hl
    simp only [width] at this
    omega
  · have := offset_add_width_le hi hl
    simp only [width] at this
    omega

/-- Crossing points are on crossing chords or on the two chords of a double chord. -/
theorem crosses_of_crosses_thicken (h : Good w f) (hi : w[i]? = some c) (he : e < width c)
    (hj : w[j]? = some d) (he' : e' < width d)
    (hc : Crosses (thicken w f) (offset w i + e) (offset w j + e')) :
    Crosses f i j ∨ (j = i ∨ j = f i) ∧ e ≠ e' ∧ c = Strand.double := by
  by_cases hs : j = i ∨ j = f i
  · refine .inr ⟨hs, ?_⟩
    have hne : e ≠ e' := by
      rintro rfl
      rcases hs with rfl | rfl
      · exact hc.ne.1 rfl
      · exact hc.ne.2 (thicken_offset_add hi he).symm
    have hd : d = c := by
      rcases hs with rfl | rfl
      · exact Option.some.inj (hj.symm.trans hi)
      · exact Option.some.inj (hj.symm.trans ((h.colour i).trans hi))
    refine ⟨hne, ?_⟩
    subst hd
    cases d with
    | false => simp only [width] at he he'; omega
    | true => rfl
  · rw [not_or] at hs
    exact .inl ((h.crosses_thicken hi he hj he' hs.1 hs.2).1 hc)

/-- The points have no three chords that cross pairwise. -/
theorem threeFree_thicken (h : Good w f) : ThreeFree (points w) (thicken w f) := by
  intro y z u hy hz hu h₁ h₂ h₃
  obtain ⟨c, e₁, hc, he₁, hy'⟩ := exists_eq_offset_add hy
  obtain ⟨c', e₂, hc', he₂, hz'⟩ := exists_eq_offset_add hz
  obtain ⟨c'', e₃, hc'', he₃, hu'⟩ := exists_eq_offset_add hu
  rw [hy', hz'] at h₁
  rw [hz', hu'] at h₂
  rw [hy', hu'] at h₃
  rcases h.crosses_of_crosses_thicken hc he₁ hc' he₂ h₁ with k₁ | ⟨hs₁, n₁, rfl⟩
  · have hn₁ : c ≠ Strand.double := fun e => h.double _ _ (e ▸ hc) k₁
    have hn₂ : c' ≠ Strand.double := fun e => h.double _ _ (e ▸ hc')
      ((h.matching.crosses_comm (List.getElem?_eq_some_iff.1 hc).1
        (List.getElem?_eq_some_iff.1 hc').1).1 k₁)
    have k₃ := (h.crosses_of_crosses_thicken hc he₁ hc'' he₃ h₃).resolve_right
      fun e => hn₁ e.2.2
    have k₂ := (h.crosses_of_crosses_thicken hc' he₂ hc'' he₃ h₂).resolve_right
      fun e => hn₂ e.2.2
    exact h.threeFree _ _ _ (List.getElem?_eq_some_iff.1 hc).1
      (List.getElem?_eq_some_iff.1 hc').1 (List.getElem?_eq_some_iff.1 hc'').1 k₁ k₂ k₃
  · obtain ⟨-, n₃, -⟩ := (h.crosses_of_crosses_thicken hc he₁ hc'' he₃ h₃).resolve_left
      (h.double _ _ hc)
    have hd : w[letterAt w z]? = some Strand.double := by
      rcases hs₁ with e | e
      · rw [e, hc]
      · rw [e, h.colour, hc]
    obtain ⟨-, n₂, -⟩ := (h.crosses_of_crosses_thicken hc' he₂ hc'' he₃ h₂).resolve_left
      (h.double _ _ hd)
    have hw₂ : width c' ≤ 2 := by cases c' <;> simp [width]
    have hw₃ : width c'' ≤ 2 := by cases c'' <;> simp [width]
    simp only [width] at he₁
    omega

end Good

end Skein.B2
