/-
The cells of a periodic blown-up strip cut by two arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Strips
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistLetters

/-!
# The cells of a strip

In a blown-up strip the slits have the heights `n + 1/4` to `n + 3/4` and the gaps those between.
An arc from a gap to the slit of the level `d` opposite and one from the slit to the gap below
that, with their translates, cut the strip into cells, and a continuum that misses them has all
its points of the edges in one cell.

## Main definitions

* `Manifold3.SeifertIsotopy.edgePoint`: the data of a height on an edge against the thresholds.
* `Manifold3.SeifertIsotopy.cutHeight`: the heights of the cuts in their order.

## Main results

* `Manifold3.SeifertIsotopy.exists_inCell_of_disjoint`

This file contains lemmas and auxiliary definitions only.
-/

open Set

noncomputable section

namespace Manifold3.SeifertIsotopy

open Classical in
/-- The point of an edge at the height `ψ`, above or below the threshold `hg` of the gaps or `hs`
of the slits. -/
def edgePoint (right : Bool) (hg hs ψ : ℝ) : EdgePoint :=
  let spot : Prop := Int.fract (ψ - 1 / 4) ≤ 1 / 2
  ⟨right, decide spot, ⌊ψ - 1 / 4⌋,
    decide ((if spot then hs else hg) < ψ - ⌊ψ - 1 / 4⌋)⟩

theorem edgePoint_of_slit {right : Bool} {hg hs ψ : ℝ} {n : ℤ}
    (h : ψ - n ∈ Icc (1 / 4 : ℝ) (3 / 4)) {b : Bool} (hb : b = true ↔ hs < ψ - n) :
    edgePoint right hg hs ψ = ⟨right, true, n, b⟩ := by
  have hf : ⌊ψ - 1 / 4⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hs' : Int.fract (ψ - 1 / 4) ≤ 1 / 2 := by rw [Int.fract, hf]; linarith [h.2]
  cases b <;> simp at hb <;>
    simp only [edgePoint, if_pos hs', decide_eq_true hs', hf] <;> simp <;> linarith

theorem edgePoint_of_gap {right : Bool} {hg hs ψ : ℝ} {n : ℤ}
    (h : ψ - n ∈ Ioo (3 / 4 : ℝ) (5 / 4)) {b : Bool} (hb : b = true ↔ hg < ψ - n) :
    edgePoint right hg hs ψ = ⟨right, false, n, b⟩ := by
  have hf : ⌊ψ - 1 / 4⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hs' : ¬Int.fract (ψ - 1 / 4) ≤ 1 / 2 := by rw [Int.fract, hf]; linarith [h.1]
  cases b <;> simp at hb <;>
    simp only [edgePoint, if_neg hs', decide_eq_false hs', hf] <;> simp <;> linarith

/-- The height of the cut with the index `c` on an edge: `2 m` for the arc from the slit `m`,
`2 m + 1` for the arc from the gap `m`. -/
def cutHeight (d : ℤ) (h₀ h₁ hs : ℝ) (right : Bool) (c : ℤ) : ℝ :=
  (c / 2 : ℤ) + if Even c then (if right then h₁ + (d - 1) else hs) else
    (if right then hs + d else h₀)

theorem cutHeight_two_mul (d : ℤ) (h₀ h₁ hs : ℝ) (right : Bool) (m : ℤ) :
    cutHeight d h₀ h₁ hs right (2 * m) = m + if right then h₁ + (d - 1) else hs := by
  simp [cutHeight]

theorem cutHeight_two_mul_add_one (d : ℤ) (h₀ h₁ hs : ℝ) (right : Bool) (m : ℤ) :
    cutHeight d h₀ h₁ hs right (2 * m + 1) = m + if right then hs + d else h₀ := by
  have h : ¬Even (2 * m + 1) := by simp
  rw [cutHeight, if_neg h, show (2 * m + 1) / 2 = m by omega]

variable {d : ℤ} {h₀ h₁ hs : ℝ}

theorem strictMono_cutHeight (hh₀ : h₀ ∈ Ioo (3 / 4 : ℝ) (5 / 4))
    (hh₁ : h₁ ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hhs : hs ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (right : Bool) :
    StrictMono (cutHeight d h₀ h₁ hs right) := by
  refine strictMono_int_of_lt_succ fun c => ?_
  obtain ⟨m, rfl | rfl⟩ := c.even_or_odd'
  · rw [cutHeight_two_mul, cutHeight_two_mul_add_one]
    cases right <;> simp <;> linarith [hh₀.1, hh₁.1, hh₁.2, hhs.1, hhs.2]
  · rw [cutHeight_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, cutHeight_two_mul]
    cases right <;> simp <;> linarith [hh₀.2, hh₁.1, hhs.1, hhs.2]

/-- A height between the cuts, and its cell. -/
theorem exists_cut_interval (hh₀ : h₀ ∈ Ioo (3 / 4 : ℝ) (5 / 4))
    (hh₁ : h₁ ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hhs : hs ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (right : Bool)
    {ψ : ℝ} (hne : ∀ c, ψ ≠ cutHeight d h₀ h₁ hs right c) :
    ∃ c : ℤ, cutHeight d h₀ h₁ hs right c < ψ ∧ ψ < cutHeight d h₀ h₁ hs right (c + 1) ∧
      (edgePoint right (if right then h₁ else h₀) hs ψ).InCell d (decide ¬Even c) (c / 2) := by
  set g : ℝ := if right then h₁ + (d - 1) else hs with hg
  obtain ⟨m, h1, h2⟩ : ∃ m : ℤ, (m : ℝ) + g ≤ ψ ∧ ψ < m + g + 1 :=
    ⟨⌊ψ - g⌋, by linarith [Int.floor_le (ψ - g)], by linarith [Int.lt_floor_add_one (ψ - g)]⟩
  have hm : ψ ≠ m + g := fun e => hne (2 * m) (by rw [e, cutHeight_two_mul])
  have hlo : (m : ℝ) + g < ψ := lt_of_le_of_ne h1 (Ne.symm hm)
  rcases lt_trichotomy ψ (cutHeight d h₀ h₁ hs right (2 * m + 1)) with hlt | he | hgt
  · refine ⟨2 * m, by rw [cutHeight_two_mul]; exact hlo, hlt, ?_⟩
    rw [cutHeight_two_mul_add_one] at hlt
    rw [decide_eq_false (by simp), show 2 * m / 2 = m by omega, EdgePoint.InCell,
      if_neg Bool.false_ne_true]
    cases right <;> simp only [if_true, Bool.false_eq_true, if_false, g] at hlo hlt ⊢
    · rcases le_or_gt (ψ - m) (3 / 4) with h | h
      · exact Or.inr (Or.inl (edgePoint_of_slit ⟨by linarith [hhs.1], h⟩
          (by simpa using by linarith)))
      · exact Or.inl (edgePoint_of_gap ⟨h, by linarith [hh₀.2]⟩ (by simpa using by linarith))
    · rcases lt_or_ge (ψ - (m + d - 1 : ℤ)) (5 / 4) with h | h
      · refine Or.inr (Or.inr (Or.inl (edgePoint_of_gap ⟨?_, h⟩ ?_)))
        · push_cast; linarith [hh₁.1]
        · simp only [true_iff]; push_cast; linarith
      · refine Or.inr (Or.inr (Or.inr (edgePoint_of_slit ⟨?_, ?_⟩ ?_)))
        · push_cast at h ⊢; linarith
        · push_cast; linarith [hhs.2]
        · simp only [Bool.false_eq_true, false_iff, not_lt]; push_cast; linarith
  · exact absurd he (hne _)
  · refine ⟨2 * m + 1, hgt, ?_, ?_⟩
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, cutHeight_two_mul]
      push_cast
      linarith
    rw [cutHeight_two_mul_add_one] at hgt
    rw [decide_eq_true (by simp), show (2 * m + 1) / 2 = m by omega, EdgePoint.InCell, if_pos rfl]
    cases right <;> simp only [if_true, Bool.false_eq_true, if_false, g] at h2 hgt ⊢
    · rcases lt_or_ge (ψ - m) (5 / 4) with h | h
      · exact Or.inl (edgePoint_of_gap ⟨by linarith [hh₀.1], h⟩ (by simpa using by linarith))
      · refine Or.inr (Or.inl (edgePoint_of_slit ⟨?_, ?_⟩ ?_))
        · push_cast; linarith
        · push_cast; linarith [hhs.2]
        · simp only [Bool.false_eq_true, false_iff, not_lt]; push_cast; linarith
    · rcases le_or_gt (ψ - (m + d : ℤ)) (3 / 4) with h | h
      · refine Or.inr (Or.inr (Or.inr (edgePoint_of_slit ⟨?_, h⟩ ?_)))
        · push_cast; linarith [hhs.1]
        · simp only [true_iff]; push_cast; linarith
      · refine Or.inr (Or.inr (Or.inl (edgePoint_of_gap ⟨h, ?_⟩ ?_)))
        · push_cast; linarith [hh₁.2]
        · simp only [Bool.false_eq_true, false_iff, not_lt]; push_cast; linarith

/-- **One cell.** A continuum in the strip that misses the translates of the two arcs has all its
points of the edges in one cell. -/
theorem exists_inCell_of_disjoint {A B : ℝ → ℂ} (hA : IsStripArc A) (hB : IsStripArc B)
    (hh₀ : h₀ ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hh₁ : h₁ ∈ Ioo (3 / 4 : ℝ) (5 / 4))
    (hhs : hs ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hA0 : (A 0).im = h₀) (hA1 : (A 1).im = hs + d)
    (hB0 : (B 0).im = hs) (hB1 : (B 1).im = h₁ + (d - 1)) {P : Set ℂ} (hP : IsCompact P)
    (hPc : IsPreconnected P) (hPs : ∀ z ∈ P, z.re ∈ Icc (0 : ℝ) 1)
    (hdA : ∀ n : ℤ, Disjoint (stripShift n A '' Icc 0 1) P)
    (hdB : ∀ n : ℤ, Disjoint (stripShift n B '' Icc 0 1) P) {r r' : Bool} {p p' : ℂ}
    (hp : p ∈ P) (hp' : p' ∈ P) (hpr : p.re = if r then 1 else 0)
    (hpr' : p'.re = if r' then 1 else 0) :
    ∃ high m, (edgePoint r (if r then h₁ else h₀) hs p.im).InCell d high m ∧
      (edgePoint r' (if r' then h₁ else h₀) hs p'.im).InCell d high m := by
  -- each cut is an arc across
  have harc : ∀ c : ℤ, ∃ a : ℝ → ℂ, IsStripArc a ∧ Disjoint (a '' Icc 0 1) P ∧
      ∀ right : Bool, (a (if right then 1 else 0)).im = cutHeight d h₀ h₁ hs right c := by
    intro c
    obtain ⟨m, rfl | rfl⟩ := c.even_or_odd'
    · refine ⟨stripShift m B, hB.shift m, hdB m, fun right => ?_⟩
      rw [cutHeight_two_mul]
      cases right <;> simp [stripShift, hB0, hB1] <;> ring
    · refine ⟨stripShift m A, hA.shift m, hdA m, fun right => ?_⟩
      rw [cutHeight_two_mul_add_one]
      cases right <;> simp [stripShift, hA0, hA1] <;> ring
  have hne : ∀ {z : ℂ} {right : Bool}, z ∈ P → z.re = (if right then 1 else 0) →
      ∀ c, z.im ≠ cutHeight d h₀ h₁ hs right c := by
    intro z right hz hre c e
    obtain ⟨a, ha, hd, hend⟩ := harc c
    refine disjoint_left.1 hd (mem_image_of_mem a (?_ : (if right then (1 : ℝ) else 0) ∈ _))
      ((Complex.ext ?_ ?_ : a (if right then 1 else 0) = z) ▸ hz)
    · cases right <;> simp
    · cases right <;> simp [hre, ha.left, ha.right]
    · rw [hend, e]
  obtain ⟨c, hc1, hc2, hc⟩ := exists_cut_interval hh₀ hh₁ hhs r (hne hp hpr)
  obtain ⟨c', hc1', hc2', hc'⟩ := exists_cut_interval hh₀ hh₁ hhs r' (hne hp' hpr')
  suffices key : ∀ {r r' : Bool} {p p' : ℂ} {c c' : ℤ}, p ∈ P → p' ∈ P →
      p.re = (if r then 1 else 0) → p'.re = (if r' then 1 else 0) →
      p.im < cutHeight d h₀ h₁ hs r (c + 1) → cutHeight d h₀ h₁ hs r' c' < p'.im → c' ≤ c by
    obtain rfl : c = c' := le_antisymm (key hp' hp hpr' hpr hc2' hc1) (key hp hp' hpr hpr' hc2 hc1')
    exact ⟨_, _, hc, hc'⟩
  intro r r' p p' c c' hp hp' hpr hpr' hlo hhi
  by_contra! hlt
  obtain ⟨a, ha, hd, hend⟩ := harc (c + 1)
  have hmono := (strictMono_cutHeight (d := d) hh₀ hh₁ hhs r').monotone
    (show c + 1 ≤ c' by omega)
  have e0 : (a 0).im = cutHeight d h₀ h₁ hs false (c + 1) := hend false
  have e1 : (a 1).im = cutHeight d h₀ h₁ hs true (c + 1) := hend true
  obtain ⟨z, hza, hzP⟩ := ha.inter_nonempty hP hPc hPs hp hp'
    (by
      cases r
      · exact Or.inl ⟨hpr, e0 ▸ hlo.le⟩
      · exact Or.inr ⟨hpr, e1 ▸ hlo.le⟩)
    (by
      cases r'
      · exact Or.inl ⟨hpr', e0 ▸ hmono.trans hhi.le⟩
      · exact Or.inr ⟨hpr', e1 ▸ hmono.trans hhi.le⟩)
  exact disjoint_left.1 hd hza hzP

end Manifold3.SeifertIsotopy

end
