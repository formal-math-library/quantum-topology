/-
Chord systems with chords at all four corners.
-/
import Canon.Lemmas.Skein.Punctured.PeelChords
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Chord systems with chords at all four corners

A chord system of the unit square which has a chord at each of the four corners consists of four
chords, one at each corner, which follow each other round the corners
(`Skein.Punctured.IsChordSystem.exists_round`).

At each corner the chord nearest to the corner is considered.  A chord with an end between this
chord and the corner, on either side through the corner, would cross it or lie nearer to the
corner (`Skein.Punctured.IsChordSystem.exists_innermost`).  The end points of the chords on two
opposite sides of the square correspond to each other, so that the nearest chords at two
adjacent corners end at opposite points, and the four nearest chords follow each other and
close up.
-/

noncomputable section

namespace Skein.Punctured

open Set

/-! ### Chords which cut off the corner at the origin -/

/-- A point of the closed quadrant on the line through `(0, a)` and `(b, 0)` lies on the segment
joining these two points. -/
theorem mem_segment_of_line {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℝ × ℝ} (h1 : 0 ≤ z.1)
    (h2 : 0 ≤ z.2) (hz : a * z.1 + b * z.2 = a * b) : z ∈ segment ℝ ((0 : ℝ), a) (b, 0) := by
  refine ⟨z.2 / a, z.1 / b, by positivity, by positivity, ?_, ?_⟩
  · field_simp
    linarith
  · ext
    · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add]
      field_simp
    · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero]
      field_simp

/-- A segment of the closed quadrant from a point on the side of the origin of the line through
`(0, a)` and `(b, 0)` to a point on the other side meets the segment joining `(0, a)` and
`(b, 0)`. -/
theorem exists_mem_segment_of_corner {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q : ℝ × ℝ}
    (hP1 : 0 ≤ P.1) (hP2 : 0 ≤ P.2) (hQ1 : 0 ≤ Q.1) (hQ2 : 0 ≤ Q.2)
    (hP : a * P.1 + b * P.2 ≤ a * b) (hQ : a * b ≤ a * Q.1 + b * Q.2) :
    ∃ z, z ∈ segment ℝ P Q ∧ z ∈ segment ℝ ((0 : ℝ), a) (b, 0) := by
  obtain ⟨fP, hfP⟩ : ∃ fP : ℝ, fP = a * P.1 + b * P.2 - a * b := ⟨_, rfl⟩
  obtain ⟨fQ, hfQ⟩ : ∃ fQ : ℝ, fQ = a * Q.1 + b * Q.2 - a * b := ⟨_, rfl⟩
  have hfP0 : fP ≤ 0 := by linarith
  have hfQ0 : 0 ≤ fQ := by linarith
  rcases eq_or_lt_of_le (sub_nonneg.2 (hfP0.trans hfQ0)) with h | h
  · exact ⟨P, left_mem_segment ℝ P Q, mem_segment_of_line ha hb hP1 hP2 (by linarith)⟩
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -fP / (fQ - fP) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact div_nonneg (by linarith) h.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one h]
      linarith
    have key : t * (fQ - fP) = -fP := by
      rw [ht]
      exact div_mul_cancel₀ _ h.ne'
    refine ⟨(1 - t) • P + t • Q, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_⟩
    apply mem_segment_of_line ha hb
    · have h3 := mul_nonneg (sub_nonneg.2 ht1) hP1
      have h4 := mul_nonneg ht0 hQ1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · have h3 := mul_nonneg (sub_nonneg.2 ht1) hP2
      have h4 := mul_nonneg ht0 hQ2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination key - (1 - t) * hfP - t * hfQ

/-- A point of an open side of the unit square lies in the closed unit square. -/
theorem IsSidePoint.mem_Icc {p : ℝ × ℝ} (hp : IsSidePoint p) :
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rcases hp with ⟨h | h, h0, h1⟩ | ⟨h | h, h0, h1⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Let a chord be disjoint from the chord joining `(0, a)` and `(b, 0)`.  If it has an end on
the left side not above `(0, a)` and its other end is not on the left side, the other end lies
on the bottom side, and the first end lies below `(0, a)`. -/
theorem snd_eq_zero_of_disjoint_corner {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) {P Q : ℝ × ℝ} (hQ : IsSidePoint Q)
    (hd : Disjoint (segment ℝ P Q) (segment ℝ ((0 : ℝ), a) (b, 0))) (hP1 : P.1 = 0)
    (hP0 : 0 ≤ P.2) (hP2 : P.2 ≤ a) (hne : Q.1 ≠ 0) : Q.2 = 0 ∧ P.2 < a := by
  have hlt : P.2 < a := by
    refine lt_of_le_of_ne hP2 fun h => ?_
    have hPe : P = (0, a) := Prod.ext hP1 h
    refine Set.disjoint_left.1 hd (left_mem_segment ℝ P Q) ?_
    rw [hPe]
    exact left_mem_segment ℝ _ _
  refine ⟨?_, hlt⟩
  by_contra hQ2
  obtain ⟨hq1, -, hq2, -⟩ := hQ.mem_Icc
  have hQout : a * b ≤ a * Q.1 + b * Q.2 := by
    rcases hQ with ⟨h | h, h0, h1⟩ | ⟨h | h, h0, h1⟩
    · exact absurd h hne
    · rw [h]
      nlinarith [mul_pos hb h0, mul_pos ha (sub_pos.2 hb1)]
    · exact absurd h hQ2
    · rw [h]
      nlinarith [mul_pos ha h0, mul_pos hb (sub_pos.2 ha1)]
  have hPin : a * P.1 + b * P.2 ≤ a * b := by
    rw [hP1]
    nlinarith [mul_le_mul_of_nonneg_left hP2 hb.le]
  obtain ⟨z, hz1, hz2⟩ := exists_mem_segment_of_corner ha hb (by rw [hP1]) hP0 hq1 hq2 hPin hQout
  exact Set.disjoint_left.1 hd hz1 hz2

/-- Let a chord be disjoint from the chord joining `(0, a)` and `(b, 0)`.  If it has an end on
the bottom side not to the right of `(b, 0)` and its other end is not on the bottom side, the
other end lies on the left side below `(0, a)`. -/
theorem fst_eq_zero_of_disjoint_corner {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) {P Q : ℝ × ℝ} (hQ : IsSidePoint Q)
    (hd : Disjoint (segment ℝ P Q) (segment ℝ ((0 : ℝ), a) (b, 0))) (hP2 : P.2 = 0)
    (hP0 : 0 ≤ P.1) (hP1 : P.1 ≤ b) (hne : Q.2 ≠ 0) : Q.1 = 0 ∧ Q.2 < a := by
  have hlt : P.1 < b := by
    refine lt_of_le_of_ne hP1 fun h => ?_
    have hPe : P = (b, 0) := Prod.ext h hP2
    refine Set.disjoint_left.1 hd (left_mem_segment ℝ P Q) ?_
    rw [hPe]
    exact right_mem_segment ℝ _ _
  obtain ⟨hq1, -, hq2, -⟩ := hQ.mem_Icc
  have hPin : a * P.1 + b * P.2 ≤ a * b := by
    rw [hP2]
    nlinarith [mul_le_mul_of_nonneg_left hP1 ha.le]
  by_contra hcon
  have hQout : a * b ≤ a * Q.1 + b * Q.2 := by
    rcases hQ with ⟨h | h, h0, h1⟩ | ⟨h | h, h0, h1⟩
    · have hle : a ≤ Q.2 := by
        by_contra h'
        exact hcon ⟨h, not_le.1 h'⟩
      rw [h]
      nlinarith [mul_le_mul_of_nonneg_left hle hb.le]
    · rw [h]
      nlinarith [mul_pos hb h0, mul_pos ha (sub_pos.2 hb1)]
    · exact absurd h hne
    · rw [h]
      nlinarith [mul_pos ha h0, mul_pos hb (sub_pos.2 ha1)]
  obtain ⟨z, hz1, hz2⟩ := exists_mem_segment_of_corner ha hb hP0 (by rw [hP2]) hq1 hq2 hPin hQout
  exact Set.disjoint_left.1 hd hz1 hz2

/-- **The chord nearest to the corner at the origin.**  Let the chords from `U k` to `V k` join
points of different open sides of the unit square, repeat with period `N` and be disjoint unless
their indices are congruent modulo `N`.  If one of them cuts off the corner `(0, 0)`, there is
one, from `(0, a)` to `(b, 0)` or back, such that every chord with an end on the left side not
above `(0, a)`, or with an end on the bottom side not to the right of `(b, 0)`, is this chord. -/
theorem exists_innermost_corner {N : ℕ} (hN : 0 < N) {U V : ℤ → ℝ × ℝ}
    (hU : ∀ k, IsSidePoint (U k)) (hV : ∀ k, IsSidePoint (V k))
    (hf : ∀ k, (U k).1 = 0 ∨ (U k).1 = 1 → (V k).1 ≠ (U k).1)
    (hs : ∀ k, (U k).2 = 0 ∨ (U k).2 = 1 → (V k).2 ≠ (U k).2)
    (hd : ∀ k l, ¬ (N : ℤ) ∣ k - l → Disjoint (segment ℝ (U k) (V k)) (segment ℝ (U l) (V l)))
    (hpU : ∀ k, U (k + N) = U k) (hpV : ∀ k, V (k + N) = V k)
    (hc : ∃ k, ((U k).1 = 0 ∧ (V k).2 = 0) ∨ ((U k).2 = 0 ∧ (V k).1 = 0)) :
    ∃ (i : ℤ) (a b : ℝ), 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      ((U i = (0, a) ∧ V i = (b, 0)) ∨ (U i = (b, 0) ∧ V i = (0, a))) ∧
      (∀ j, ((U j).1 = 0 ∧ (U j).2 ≤ a) ∨ ((V j).1 = 0 ∧ (V j).2 ≤ a) → (N : ℤ) ∣ j - i) ∧
      ∀ j, ((U j).2 = 0 ∧ (U j).1 ≤ b) ∨ ((V j).2 = 0 ∧ (V j).1 ≤ b) → (N : ℤ) ∣ j - i := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hmod : ∀ k : ℤ, U (k % N) = U k ∧ V (k % N) = V k := by
    intro k
    have e : k % N = k + (-(k / N)) * N := by
      rw [Int.emod_def]
      ring
    rw [e]
    exact ⟨(Function.Periodic.int_mul hpU _) k, (Function.Periodic.int_mul hpV _) k⟩
  obtain ⟨k₀, hk₀⟩ := hc
  -- a chord at the corner whose end on the left side is lowest
  obtain ⟨i, ⟨-, -, hi⟩, hmin⟩ := Set.exists_min_image
    {j : ℤ | 0 ≤ j ∧ j < N ∧ (((U j).1 = 0 ∧ (V j).2 = 0) ∨ ((U j).2 = 0 ∧ (V j).1 = 0))}
    (fun j => (U j).2 + (V j).2)
    ((Set.finite_Ico (0 : ℤ) N).subset fun j hj => ⟨hj.1, hj.2.1⟩)
    ⟨k₀ % N, Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN', by
      rw [(hmod k₀).1, (hmod k₀).2]
      exact hk₀⟩
  have hmin' : ∀ j : ℤ, ((U j).1 = 0 ∧ (V j).2 = 0) ∨ ((U j).2 = 0 ∧ (V j).1 = 0) →
      (U i).2 + (V i).2 ≤ (U j).2 + (V j).2 := by
    intro j hj
    have h1 := hmin (j % N) ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN', by
      rw [(hmod j).1, (hmod j).2]
      exact hj⟩
    rwa [(hmod j).1, (hmod j).2] at h1
  have hside1 : ∀ p : ℝ × ℝ, IsSidePoint p → p.1 = 0 → 0 < p.2 ∧ p.2 < 1 := by
    rintro p (⟨-, h0, h1⟩ | ⟨-, h0, -⟩) hp
    · exact ⟨h0, h1⟩
    · exact absurd hp h0.ne'
  have hside2 : ∀ p : ℝ × ℝ, IsSidePoint p → p.2 = 0 → 0 < p.1 ∧ p.1 < 1 := by
    rintro p (⟨-, h0, -⟩ | ⟨-, h0, h1⟩) hp
    · exact absurd hp h0.ne'
    · exact ⟨h0, h1⟩
  obtain ⟨a, b, ha, ha1, hb, hb1, hpair, hsum⟩ : ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      ((U i = (0, a) ∧ V i = (b, 0)) ∨ (U i = (b, 0) ∧ V i = (0, a))) ∧
      (U i).2 + (V i).2 = a := by
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨ha, ha1⟩ := hside1 _ (hU i) h1
      obtain ⟨hb, hb1⟩ := hside2 _ (hV i) h2
      exact ⟨(U i).2, (V i).1, ha, ha1, hb, hb1, Or.inl ⟨Prod.ext h1 rfl, Prod.ext rfl h2⟩, by
        rw [h2, add_zero]⟩
    · obtain ⟨hb, hb1⟩ := hside2 _ (hU i) h1
      obtain ⟨ha, ha1⟩ := hside1 _ (hV i) h2
      exact ⟨(V i).2, (U i).1, ha, ha1, hb, hb1, Or.inr ⟨Prod.ext rfl h1, Prod.ext h2 rfl⟩, by
        rw [h1, zero_add]⟩
  have hseg : segment ℝ (U i) (V i) = segment ℝ ((0 : ℝ), a) (b, 0) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
  refine ⟨i, a, b, ha, ha1, hb, hb1, hpair, ?_, ?_⟩
  · intro j hj
    by_contra hnd
    have hdj := hd j i hnd
    rw [hseg] at hdj
    rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · have hne : (V j).1 ≠ 0 := by
        have h3 := hf j (Or.inl hj1)
        rwa [hj1] at h3
      obtain ⟨h2, hlt⟩ := snd_eq_zero_of_disjoint_corner ha ha1 hb hb1 (hV j) hdj hj1
        (hU j).mem_Icc.2.2.1 hj2 hne
      have h4 := hmin' j (Or.inl ⟨hj1, h2⟩)
      rw [hsum, h2] at h4
      linarith
    · have hne : (U j).1 ≠ 0 := fun h0 => hf j (Or.inl h0) (by rw [hj1, h0])
      rw [segment_symm] at hdj
      obtain ⟨h2, hlt⟩ := snd_eq_zero_of_disjoint_corner ha ha1 hb hb1 (hU j) hdj hj1
        (hV j).mem_Icc.2.2.1 hj2 hne
      have h4 := hmin' j (Or.inr ⟨h2, hj1⟩)
      rw [hsum, h2] at h4
      linarith
  · intro j hj
    by_contra hnd
    have hdj := hd j i hnd
    rw [hseg] at hdj
    rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · have hne : (V j).2 ≠ 0 := by
        have h3 := hs j (Or.inl hj1)
        rwa [hj1] at h3
      obtain ⟨h1, hlt⟩ := fst_eq_zero_of_disjoint_corner ha ha1 hb hb1 (hV j) hdj hj1
        (hU j).mem_Icc.1 hj2 hne
      have h4 := hmin' j (Or.inr ⟨hj1, h1⟩)
      rw [hsum, hj1] at h4
      linarith
    · have hne : (U j).2 ≠ 0 := fun h0 => hs j (Or.inl h0) (by rw [hj1, h0])
      rw [segment_symm] at hdj
      obtain ⟨h1, hlt⟩ := fst_eq_zero_of_disjoint_corner ha ha1 hb hb1 (hU j) hdj hj1
        (hV j).mem_Icc.1 hj2 hne
      have h4 := hmin' j (Or.inl ⟨h1, hj1⟩)
      rw [hsum, hj1] at h4
      linarith

/-! ### Reflections of the unit square -/

/-- A reflection `x ↦ s x + c` of the unit interval, with `(s, c) = (1, 0)` or `(-1, 1)`,
preserves the set of the two end points and the open interval. -/
theorem refl_coord {s c : ℝ} (h : (s = 1 ∧ c = 0) ∨ (s = -1 ∧ c = 1)) (x : ℝ) :
    (x = 0 ∨ x = 1 ↔ s * x + c = 0 ∨ s * x + c = 1) ∧
      (0 < x ∧ x < 1 ↔ 0 < s * x + c ∧ s * x + c < 1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩

/-- A reflection of the unit interval is injective. -/
theorem refl_coord_injective {s c : ℝ} (h : (s = 1 ∧ c = 0) ∨ (s = -1 ∧ c = 1)) {x y : ℝ}
    (hxy : s * x + c = s * y + c) : x = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- The reflections of the unit square in its axes carry the open sides to the open sides. -/
theorem IsSidePoint.refl {s₁ c₁ s₂ c₂ : ℝ} (h₁ : (s₁ = 1 ∧ c₁ = 0) ∨ (s₁ = -1 ∧ c₁ = 1))
    (h₂ : (s₂ = 1 ∧ c₂ = 0) ∨ (s₂ = -1 ∧ c₂ = 1)) {p : ℝ × ℝ} (hp : IsSidePoint p) :
    IsSidePoint (s₁ * p.1 + c₁, s₂ * p.2 + c₂) := by
  rcases hp with ⟨hx, h0, h1⟩ | ⟨hy, h0, h1⟩
  · exact Or.inl ⟨(refl_coord h₁ _).1.1 hx, (refl_coord h₂ _).2.1 ⟨h0, h1⟩⟩
  · exact Or.inr ⟨(refl_coord h₂ _).1.1 hy, (refl_coord h₁ _).2.1 ⟨h0, h1⟩⟩

/-- The reflections of the unit square in its axes are involutions which carry segments to
segments. -/
theorem refl_mem_segment {s₁ c₁ s₂ c₂ : ℝ} (h₁ : (s₁ = 1 ∧ c₁ = 0) ∨ (s₁ = -1 ∧ c₁ = 1))
    (h₂ : (s₂ = 1 ∧ c₂ = 0) ∨ (s₂ = -1 ∧ c₂ = 1)) {x y z : ℝ × ℝ}
    (hz : z ∈ segment ℝ ((s₁ * x.1 + c₁, s₂ * x.2 + c₂) : ℝ × ℝ)
      (s₁ * y.1 + c₁, s₂ * y.2 + c₂)) :
    ((s₁ * z.1 + c₁, s₂ * z.2 + c₂) : ℝ × ℝ) ∈ segment ℝ x y := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  refine ⟨α, β, hα, hβ, hαβ, ?_⟩
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext <;> simp <;> ring

variable {N : ℕ} {u v : ℤ → ℝ × ℝ}

/-- **The chord nearest to a corner.**  In the coordinates `(s₁ x + c₁, s₂ y + c₂)` of the unit
square in which a given corner is the origin, a chord system with a chord at this corner has a
chord, from `(0, a)` to `(b, 0)` or back, such that every chord with an end on the side `x = 0`
not above `(0, a)`, or with an end on the side `y = 0` not to the right of `(b, 0)`, is this
chord. -/
theorem IsChordSystem.exists_innermost (h : IsChordSystem N u v) {s₁ c₁ s₂ c₂ : ℝ}
    (h₁ : (s₁ = 1 ∧ c₁ = 0) ∨ (s₁ = -1 ∧ c₁ = 1)) (h₂ : (s₂ = 1 ∧ c₂ = 0) ∨ (s₂ = -1 ∧ c₂ = 1))
    (hc : ∃ k, (s₁ * (u k).1 + c₁ = 0 ∧ s₂ * (v k).2 + c₂ = 0) ∨
      (s₂ * (u k).2 + c₂ = 0 ∧ s₁ * (v k).1 + c₁ = 0)) :
    ∃ (i : ℤ) (a b : ℝ), 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      ((s₁ * (u i).1 + c₁ = 0 ∧ s₂ * (u i).2 + c₂ = a ∧ s₁ * (v i).1 + c₁ = b ∧
          s₂ * (v i).2 + c₂ = 0) ∨
        (s₁ * (u i).1 + c₁ = b ∧ s₂ * (u i).2 + c₂ = 0 ∧ s₁ * (v i).1 + c₁ = 0 ∧
          s₂ * (v i).2 + c₂ = a)) ∧
      (∀ (j : ℤ) (P : ℝ × ℝ), u j = P ∨ v j = P → s₁ * P.1 + c₁ = 0 → s₂ * P.2 + c₂ ≤ a →
        (N : ℤ) ∣ j - i) ∧
      ∀ (j : ℤ) (P : ℝ × ℝ), u j = P ∨ v j = P → s₂ * P.2 + c₂ = 0 → s₁ * P.1 + c₁ ≤ b →
        (N : ℤ) ∣ j - i := by
  obtain ⟨i, a, b, ha, ha1, hb, hb1, hpair, hA, hB⟩ := exists_innermost_corner h.pos
    (U := fun k => (s₁ * (u k).1 + c₁, s₂ * (u k).2 + c₂))
    (V := fun k => (s₁ * (v k).1 + c₁, s₂ * (v k).2 + c₂))
    (fun k => (h.side_start k).refl h₁ h₂) (fun k => (h.side_end k).refl h₁ h₂)
    (fun k hk hkv => h.fst_ne k ((refl_coord h₁ _).1.2 hk) (refl_coord_injective h₁ hkv))
    (fun k hk hkv => h.snd_ne k ((refl_coord h₂ _).1.2 hk) (refl_coord_injective h₂ hkv))
    (fun k l hkl => Set.disjoint_left.2 fun z hz1 hz2 =>
      Set.disjoint_left.1 (h.disjoint k l hkl) (refl_mem_segment h₁ h₂ hz1)
        (refl_mem_segment h₁ h₂ hz2))
    (fun k => by simp only [h.start_add]) (fun k => by simp only [h.end_add]) hc
  refine ⟨i, a, b, ha, ha1, hb, hb1, ?_, ?_, ?_⟩
  · rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨congrArg Prod.fst e1, congrArg Prod.snd e1, congrArg Prod.fst e2,
        congrArg Prod.snd e2⟩
    · exact Or.inr ⟨congrArg Prod.fst e1, congrArg Prod.snd e1, congrArg Prod.fst e2,
        congrArg Prod.snd e2⟩
  · intro j P hP hP1 hP2
    refine hA j ?_
    rcases hP with rfl | rfl
    · exact Or.inl ⟨hP1, hP2⟩
    · exact Or.inr ⟨hP1, hP2⟩
  · intro j P hP hP1 hP2
    refine hB j ?_
    rcases hP with rfl | rfl
    · exact Or.inl ⟨hP1, hP2⟩
    · exact Or.inr ⟨hP1, hP2⟩

/-! ### Chords with a common point, and consecutive chords -/

/-- The chords of a chord system with congruent indices are equal. -/
theorem IsChordSystem.eq_of_dvd (h : IsChordSystem N u v) {k l : ℤ} (hkl : (N : ℤ) ∣ k - l) :
    u k = u l ∧ v k = v l := by
  obtain ⟨m, hm⟩ := hkl
  have e : k = l + m * N := by linear_combination hm
  rw [e]
  exact ⟨(Function.Periodic.int_mul h.start_add m) l, (Function.Periodic.int_mul h.end_add m) l⟩

/-- Two chords of a chord system with a common point have congruent indices. -/
theorem IsChordSystem.dvd_of_mem (h : IsChordSystem N u v) {k l : ℤ} {z : ℝ × ℝ}
    (hk : z ∈ segment ℝ (u k) (v k)) (hl : z ∈ segment ℝ (u l) (v l)) : (N : ℤ) ∣ k - l := by
  by_contra hkl
  exact Set.disjoint_left.1 (h.disjoint k l hkl) hk hl

/-- A chord with an end at an end of the chord from `X` to `Y` (or back) is this chord. -/
theorem IsChordSystem.eq_or_eq_of_dvd (h : IsChordSystem N u v) {i j : ℤ} {P X Y : ℝ × ℝ}
    (hj : u j = P ∨ v j = P) (hdvd : (N : ℤ) ∣ j - i)
    (hp : (u i = X ∧ v i = Y) ∨ (u i = Y ∧ v i = X)) : P = X ∨ P = Y := by
  obtain ⟨e1, e2⟩ := h.eq_of_dvd hdvd
  rcases hj with rfl | rfl <;> rcases hp with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact Or.inl (e1.trans f1)
  · exact Or.inr (e1.trans f1)
  · exact Or.inr (e2.trans f2)
  · exact Or.inl (e2.trans f2)

/-- A chord which starts at an end of the chord from `X` to `Y` (or back) ends at the other
end. -/
theorem IsChordSystem.end_eq_of_start_eq (h : IsChordSystem N u v) {i j : ℤ} {X Y : ℝ × ℝ}
    (hp : (u i = X ∧ v i = Y) ∨ (u i = Y ∧ v i = X)) (hXY : X ≠ Y) :
    (u j = X → v j = Y) ∧ (u j = Y → v j = X) := by
  have key : ∀ Z, Z = X ∨ Z = Y → u j = Z → u j = u i ∧ v j = v i := by
    intro Z hZ hj
    have hZi : Z = u i ∨ Z = v i := by
      rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hZ with hZ | hZ
      · exact Or.inl (hZ.trans e1.symm)
      · exact Or.inr (hZ.trans e2.symm)
      · exact Or.inr (hZ.trans e2.symm)
      · exact Or.inl (hZ.trans e1.symm)
    refine h.eq_of_dvd (h.dvd_of_mem (z := Z) ?_ ?_)
    · rw [← hj]
      exact left_mem_segment ℝ _ _
    · rcases hZi with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨e1, e2⟩ := key X (Or.inl rfl) hj
    rcases hp with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e2.trans f2
    · exact absurd (hj.symm.trans (e1.trans f1)) hXY
  · obtain ⟨e1, e2⟩ := key Y (Or.inr rfl) hj
    rcases hp with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact absurd (hj.symm.trans (e1.trans f1)).symm hXY
    · exact e2.trans f2

/-- The next chord starts at the point opposite to the end of a chord. -/
theorem IsChordSystem.next (h : IsChordSystem N u v) (k : ℤ) :
    ((v k).1 = 0 → u (k + 1) = (1, (v k).2)) ∧ ((v k).1 = 1 → u (k + 1) = (0, (v k).2)) ∧
      ((v k).2 = 0 → u (k + 1) = ((v k).1, 1)) ∧ ((v k).2 = 1 → u (k + 1) = ((v k).1, 0)) := by
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · rw [(h.cross k).1 hx]
    ext <;> simp [hx]
  · rw [(h.cross k).2.1 hx]
    ext <;> simp [hx]
  · rw [(h.cross k).2.2.1 hx]
    ext <;> simp [hx]
  · rw [(h.cross k).2.2.2 hx]
    ext <;> simp [hx]

/-- The previous chord ends at the point opposite to the start of a chord. -/
theorem IsChordSystem.prev (h : IsChordSystem N u v) (k : ℤ) :
    ((u k).1 = 0 → v (k - 1) = (1, (u k).2)) ∧ ((u k).1 = 1 → v (k - 1) = (0, (u k).2)) ∧
      ((u k).2 = 0 → v (k - 1) = ((u k).1, 1)) ∧ ((u k).2 = 1 → v (k - 1) = ((u k).1, 0)) := by
  have hn := h.next (k - 1)
  rw [sub_add_cancel] at hn
  rcases h.side_end (k - 1) with ⟨hx | hx, h0, h1⟩ | ⟨hy | hy, h0, h1⟩
  · have e := hn.1 hx
    have e1 : (u k).1 = 1 := by rw [e]
    have e2 : (u k).2 = (v (k - 1)).2 := by rw [e]
    refine ⟨fun hh => ?_, fun _ => Prod.ext hx e2.symm, fun hh => ?_, fun hh => ?_⟩
    · rw [e1] at hh
      exact absurd hh one_ne_zero
    · exact absurd (e2.symm.trans hh) h0.ne'
    · exact absurd (e2.symm.trans hh) h1.ne
  · have e := hn.2.1 hx
    have e1 : (u k).1 = 0 := by rw [e]
    have e2 : (u k).2 = (v (k - 1)).2 := by rw [e]
    refine ⟨fun _ => Prod.ext hx e2.symm, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · rw [e1] at hh
      exact absurd hh zero_ne_one
    · exact absurd (e2.symm.trans hh) h0.ne'
    · exact absurd (e2.symm.trans hh) h1.ne
  · have e := hn.2.2.1 hy
    have e1 : (u k).1 = (v (k - 1)).1 := by rw [e]
    have e2 : (u k).2 = 1 := by rw [e]
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun _ => Prod.ext e1.symm hy⟩
    · exact absurd (e1.symm.trans hh) h0.ne'
    · exact absurd (e1.symm.trans hh) h1.ne
    · rw [e2] at hh
      exact absurd hh one_ne_zero
  · have e := hn.2.2.2 hy
    have e1 : (u k).1 = (v (k - 1)).1 := by rw [e]
    have e2 : (u k).2 = 0 := by rw [e]
    refine ⟨fun hh => ?_, fun hh => ?_, fun _ => Prod.ext e1.symm hy, fun hh => ?_⟩
    · exact absurd (e1.symm.trans hh) h0.ne'
    · exact absurd (e1.symm.trans hh) h1.ne
    · rw [e2] at hh
      exact absurd hh zero_ne_one

/-- The point opposite to an end of a chord is an end of a chord. -/
theorem IsChordSystem.exists_opposite (h : IsChordSystem N u v) {i : ℤ} {P : ℝ × ℝ}
    (hP : u i = P ∨ v i = P) :
    (P.1 = 0 → ∃ j, u j = (1, P.2) ∨ v j = (1, P.2)) ∧
      (P.1 = 1 → ∃ j, u j = (0, P.2) ∨ v j = (0, P.2)) ∧
      (P.2 = 0 → ∃ j, u j = (P.1, 1) ∨ v j = (P.1, 1)) ∧
      (P.2 = 1 → ∃ j, u j = (P.1, 0) ∨ v j = (P.1, 0)) := by
  rcases hP with rfl | rfl
  · exact ⟨fun hh => ⟨i - 1, Or.inr ((h.prev i).1 hh)⟩,
      fun hh => ⟨i - 1, Or.inr ((h.prev i).2.1 hh)⟩,
      fun hh => ⟨i - 1, Or.inr ((h.prev i).2.2.1 hh)⟩,
      fun hh => ⟨i - 1, Or.inr ((h.prev i).2.2.2 hh)⟩⟩
  · exact ⟨fun hh => ⟨i + 1, Or.inl ((h.next i).1 hh)⟩,
      fun hh => ⟨i + 1, Or.inl ((h.next i).2.1 hh)⟩,
      fun hh => ⟨i + 1, Or.inl ((h.next i).2.2.1 hh)⟩,
      fun hh => ⟨i + 1, Or.inl ((h.next i).2.2.2 hh)⟩⟩

/-- A chord system in which the chord `K + 4` starts where the chord `K` starts, and the chords
`K + 1` and `K + 2` start elsewhere, has period `4`. -/
theorem IsChordSystem.period_eq_four (h : IsChordSystem N u v) {K : ℤ}
    (h4 : u (K + 4) = u K) (h1 : u (K + 1) ≠ u K) (h2 : u (K + 2) ≠ u K) : N = 4 := by
  have hd4 : (N : ℤ) ∣ K + 4 - K := by
    refine h.dvd_of_mem (z := u K) ?_ (left_mem_segment ℝ _ _)
    rw [← h4]
    exact left_mem_segment ℝ _ _
  rw [add_sub_cancel_left] at hd4
  have hd4' : N ∣ 4 := by exact_mod_cast hd4
  have hle : N ≤ 4 := Nat.le_of_dvd (by norm_num) hd4'
  have hpos := h.pos
  interval_cases N
  · exact absurd (h.eq_of_dvd (k := K + 1) (l := K) (by simp)).1 h1
  · exact absurd (h.eq_of_dvd (k := K + 2) (l := K) (by simp)).1 h2
  · omega
  · rfl

/-- The chords from `(0, a)` to `(b, 0)` and from `(1, a)` to `(c, 0)` meet when `c ≤ b`. -/
theorem exists_mem_segment_of_le {a b c : ℝ} (hb : 0 < b) (hc1 : c < 1) (hcb : c ≤ b) :
    ∃ z, z ∈ segment ℝ ((0 : ℝ), a) (b, 0) ∧ z ∈ segment ℝ ((1 : ℝ), a) (c, 0) := by
  have hpos : 0 < 1 + b - c := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (1 + b - c) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hpos]
    linarith
  have key : t * (1 + b - c) = 1 := by
    rw [ht]
    field_simp
  refine ⟨(t * b, (1 - t) * a), ⟨1 - t, t, by linarith, ht0.le, by ring, ?_⟩,
    ⟨1 - t, t, by linarith, ht0.le, by ring, ?_⟩⟩
  · ext <;> simp
  · ext
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk]
      linear_combination -key
    · simp

/-! ### Four chords round the corners -/

/-- **Four chords round the corners.**  A chord system which has a chord at each of the four
corners of the unit square consists of four chords, one at each corner, which follow each other
round the corners: either from the left side to the bottom side, from the top to the left, from
the right to the top and from the bottom to the right, or in the opposite direction.  The chord
at the corner `(0, 0)` meets the bottom side to the left of the chord at the corner `(1, 0)`. -/
theorem IsChordSystem.exists_round {N : ℕ} {u v : ℤ → ℝ × ℝ} (h : IsChordSystem N u v)
    (hc : ∀ e : ℝ × ℝ, e.1 = 0 ∨ e.1 = 1 → e.2 = 0 ∨ e.2 = 1 →
      ∃ k, IsCornerChord e (u k) (v k)) :
    N = 4 ∧ ∃ K : ℤ,
      ((u K).1 = 0 ∧ (v K).2 = 0 ∧ (u (K + 1)).2 = 1 ∧ (v (K + 1)).1 = 0 ∧ (u (K + 2)).1 = 1 ∧
        (v (K + 2)).2 = 1 ∧ (u (K + 3)).2 = 0 ∧ (v (K + 3)).1 = 1 ∧ (v K).1 < (u (K + 3)).1) ∨
      ((u K).2 = 0 ∧ (v K).1 = 0 ∧ (u (K + 1)).1 = 1 ∧ (v (K + 1)).2 = 0 ∧ (u (K + 2)).2 = 1 ∧
        (v (K + 2)).1 = 1 ∧ (u (K + 3)).1 = 0 ∧ (v (K + 3)).2 = 1 ∧ (u K).1 < (v (K + 1)).1) := by
  -- the chords nearest to the four corners
  obtain ⟨i₀, a₀, b₀, ha₀, ha₀', hb₀, hb₀', hq₀, Av₀, Ah₀⟩ :=
    h.exists_innermost (s₁ := 1) (c₁ := 0) (s₂ := 1) (c₂ := 0)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by
        obtain ⟨k, hk⟩ := hc (0, 0) (Or.inl rfl) (Or.inl rfl)
        have hk' : ((u k).1 = 0 ∧ (v k).2 = 0) ∨ ((u k).2 = 0 ∧ (v k).1 = 0) := hk
        exact ⟨k, hk'.imp (fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩)
          fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩)
  have hp₀ : (u i₀ = (0, a₀) ∧ v i₀ = (b₀, 0)) ∨ (u i₀ = (b₀, 0) ∧ v i₀ = (0, a₀)) := by
    rcases hq₀ with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · exact Or.inl ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
    · exact Or.inr ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
  have hv₀ : u i₀ = (0, a₀) ∨ v i₀ = (0, a₀) := hp₀.imp And.left And.right
  have hh₀ : u i₀ = (b₀, 0) ∨ v i₀ = (b₀, 0) := hp₀.symm.imp And.left And.right
  obtain ⟨i₁, a₁, b₁, ha₁, ha₁', hb₁, hb₁', hq₁, Av₁, Ah₁⟩ :=
    h.exists_innermost (s₁ := -1) (c₁ := 1) (s₂ := 1) (c₂ := 0)
      (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by
        obtain ⟨k, hk⟩ := hc (1, 0) (Or.inr rfl) (Or.inl rfl)
        have hk' : ((u k).1 = 1 ∧ (v k).2 = 0) ∨ ((u k).2 = 0 ∧ (v k).1 = 1) := hk
        exact ⟨k, hk'.imp (fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩)
          fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩)
  have hp₁ : (u i₁ = (1, a₁) ∧ v i₁ = (1 - b₁, 0)) ∨ (u i₁ = (1 - b₁, 0) ∧ v i₁ = (1, a₁)) := by
    rcases hq₁ with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · exact Or.inl ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
    · exact Or.inr ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
  have hv₁ : u i₁ = (1, a₁) ∨ v i₁ = (1, a₁) := hp₁.imp And.left And.right
  have hh₁ : u i₁ = (1 - b₁, 0) ∨ v i₁ = (1 - b₁, 0) := hp₁.symm.imp And.left And.right
  obtain ⟨i₂, a₂, b₂, ha₂, ha₂', hb₂, hb₂', hq₂, Av₂, Ah₂⟩ :=
    h.exists_innermost (s₁ := 1) (c₁ := 0) (s₂ := -1) (c₂ := 1)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by
        obtain ⟨k, hk⟩ := hc (0, 1) (Or.inl rfl) (Or.inr rfl)
        have hk' : ((u k).1 = 0 ∧ (v k).2 = 1) ∨ ((u k).2 = 1 ∧ (v k).1 = 0) := hk
        exact ⟨k, hk'.imp (fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩)
          fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩)
  have hp₂ : (u i₂ = (0, 1 - a₂) ∧ v i₂ = (b₂, 1)) ∨ (u i₂ = (b₂, 1) ∧ v i₂ = (0, 1 - a₂)) := by
    rcases hq₂ with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · exact Or.inl ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
    · exact Or.inr ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
  have hv₂ : u i₂ = (0, 1 - a₂) ∨ v i₂ = (0, 1 - a₂) := hp₂.imp And.left And.right
  have hh₂ : u i₂ = (b₂, 1) ∨ v i₂ = (b₂, 1) := hp₂.symm.imp And.left And.right
  obtain ⟨i₃, a₃, b₃, ha₃, ha₃', hb₃, hb₃', hq₃, Av₃, Ah₃⟩ :=
    h.exists_innermost (s₁ := -1) (c₁ := 1) (s₂ := -1) (c₂ := 1)
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by
        obtain ⟨k, hk⟩ := hc (1, 1) (Or.inr rfl) (Or.inr rfl)
        have hk' : ((u k).1 = 1 ∧ (v k).2 = 1) ∨ ((u k).2 = 1 ∧ (v k).1 = 1) := hk
        exact ⟨k, hk'.imp (fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩)
          fun hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩)
  have hp₃ : (u i₃ = (1, 1 - a₃) ∧ v i₃ = (1 - b₃, 1)) ∨
      (u i₃ = (1 - b₃, 1) ∧ v i₃ = (1, 1 - a₃)) := by
    rcases hq₃ with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · exact Or.inl ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
    · exact Or.inr ⟨Prod.ext (by dsimp only; linarith) (by dsimp only; linarith),
        Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩
  have hv₃ : u i₃ = (1, 1 - a₃) ∨ v i₃ = (1, 1 - a₃) := hp₃.imp And.left And.right
  have hh₃ : u i₃ = (1 - b₃, 1) ∨ v i₃ = (1 - b₃, 1) := hp₃.symm.imp And.left And.right
  -- the nearest chords at adjacent corners end at opposite points
  have ha01 : a₀ = a₁ := by
    rcases le_total a₀ a₁ with hle | hle
    · obtain ⟨j, hj⟩ : ∃ j, u j = (1, a₀) ∨ v j = (1, a₀) := (h.exists_opposite hv₀).1 rfl
      rcases h.eq_or_eq_of_dvd hj (Av₁ j _ hj (show -1 * (1 : ℝ) + 1 = 0 by norm_num)
        (show 1 * a₀ + 0 ≤ a₁ by linarith)) hp₁ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    · obtain ⟨j, hj⟩ : ∃ j, u j = (0, a₁) ∨ v j = (0, a₁) := (h.exists_opposite hv₁).2.1 rfl
      rcases h.eq_or_eq_of_dvd hj (Av₀ j _ hj (show 1 * (0 : ℝ) + 0 = 0 by norm_num)
        (show 1 * a₁ + 0 ≤ a₀ by linarith)) hp₀ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have ha23 : a₂ = a₃ := by
    rcases le_total a₂ a₃ with hle | hle
    · obtain ⟨j, hj⟩ : ∃ j, u j = (1, 1 - a₂) ∨ v j = (1, 1 - a₂) := (h.exists_opposite hv₂).1 rfl
      rcases h.eq_or_eq_of_dvd hj (Av₃ j _ hj (show -1 * (1 : ℝ) + 1 = 0 by norm_num)
        (show -1 * (1 - a₂) + 1 ≤ a₃ by linarith)) hp₃ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    · obtain ⟨j, hj⟩ : ∃ j, u j = (0, 1 - a₃) ∨ v j = (0, 1 - a₃) := (h.exists_opposite hv₃).2.1 rfl
      rcases h.eq_or_eq_of_dvd hj (Av₂ j _ hj (show 1 * (0 : ℝ) + 0 = 0 by norm_num)
        (show -1 * (1 - a₃) + 1 ≤ a₂ by linarith)) hp₂ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have hb02 : b₀ = b₂ := by
    rcases le_total b₀ b₂ with hle | hle
    · obtain ⟨j, hj⟩ : ∃ j, u j = (b₀, 1) ∨ v j = (b₀, 1) := (h.exists_opposite hh₀).2.2.1 rfl
      rcases h.eq_or_eq_of_dvd hj (Ah₂ j _ hj (show -1 * (1 : ℝ) + 1 = 0 by norm_num)
        (show 1 * b₀ + 0 ≤ b₂ by linarith)) hp₂ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    · obtain ⟨j, hj⟩ : ∃ j, u j = (b₂, 0) ∨ v j = (b₂, 0) := (h.exists_opposite hh₂).2.2.2 rfl
      rcases h.eq_or_eq_of_dvd hj (Ah₀ j _ hj (show 1 * (0 : ℝ) + 0 = 0 by norm_num)
        (show 1 * b₂ + 0 ≤ b₀ by linarith)) hp₀ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have hb13 : b₁ = b₃ := by
    rcases le_total b₁ b₃ with hle | hle
    · obtain ⟨j, hj⟩ : ∃ j, u j = (1 - b₁, 1) ∨ v j = (1 - b₁, 1) :=
        (h.exists_opposite hh₁).2.2.1 rfl
      rcases h.eq_or_eq_of_dvd hj (Ah₃ j _ hj (show -1 * (1 : ℝ) + 1 = 0 by norm_num)
        (show -1 * (1 - b₁) + 1 ≤ b₃ by linarith)) hp₃ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    · obtain ⟨j, hj⟩ : ∃ j, u j = (1 - b₃, 0) ∨ v j = (1 - b₃, 0) :=
        (h.exists_opposite hh₃).2.2.2 rfl
      rcases h.eq_or_eq_of_dvd hj (Ah₁ j _ hj (show 1 * (0 : ℝ) + 0 = 0 by norm_num)
        (show -1 * (1 - b₃) + 1 ≤ b₁ by linarith)) hp₁ with e | e <;>
        linarith [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
  rw [← ha01] at hp₁
  rw [← ha23, ← hb13] at hp₃
  rw [← hb02] at hp₂
  have hne₀ : ((0 : ℝ), a₀) ≠ (b₀, 0) := fun e => hb₀.ne (Prod.mk.inj e).1
  have hne₁ : ((1 : ℝ), a₀) ≠ (1 - b₁, 0) := fun e => ha₀.ne' (Prod.mk.inj e).2
  have hne₂ : ((0 : ℝ), 1 - a₂) ≠ (b₀, 1) := fun e => hb₀.ne (Prod.mk.inj e).1
  have hne₃ : ((1 : ℝ), 1 - a₂) ≠ (1 - b₁, 1) := fun e => by
    have h1 := (Prod.mk.inj e).2
    linarith
  have hidx2 : i₀ + 1 + 1 = i₀ + 2 := by ring
  have hidx3 : i₀ + 2 + 1 = i₀ + 3 := by ring
  have hidx4 : i₀ + 3 + 1 = i₀ + 4 := by ring
  -- the four nearest chords follow each other
  rcases hp₀ with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have e1 : u (i₀ + 1) = (b₀, 1) := by
      have h1 := (h.next i₀).2.2.1 (by rw [hv])
      rw [hv] at h1
      exact h1
    have f1 : v (i₀ + 1) = (0, 1 - a₂) := (h.end_eq_of_start_eq hp₂ hne₂).2 e1
    have e2 : u (i₀ + 2) = (1, 1 - a₂) := by
      have h1 := (h.next (i₀ + 1)).1 (by rw [f1])
      rw [hidx2, f1] at h1
      exact h1
    have f2 : v (i₀ + 2) = (1 - b₁, 1) := (h.end_eq_of_start_eq hp₃ hne₃).1 e2
    have e3 : u (i₀ + 3) = (1 - b₁, 0) := by
      have h1 := (h.next (i₀ + 2)).2.2.2 (by rw [f2])
      rw [hidx3, f2] at h1
      exact h1
    have f3 : v (i₀ + 3) = (1, a₀) := (h.end_eq_of_start_eq hp₁ hne₁).2 e3
    have e4 : u (i₀ + 4) = (0, a₀) := by
      have h1 := (h.next (i₀ + 3)).2.1 (by rw [f3])
      rw [hidx4, f3] at h1
      exact h1
    have hN4 : N = 4 := h.period_eq_four (K := i₀) (by rw [e4, hu])
      (by
        rw [e1, hu]
        exact fun e => hb₀.ne' (Prod.mk.inj e).1)
      (by
        rw [e2, hu]
        exact fun e => one_ne_zero (Prod.mk.inj e).1)
    have hlt : b₀ < 1 - b₁ := by
      by_contra hcon
      obtain ⟨z, hz1, hz2⟩ := exists_mem_segment_of_le (a := a₀) hb₀
        (by linarith : 1 - b₁ < 1) (not_lt.1 hcon)
      have hdj := h.disjoint i₀ (i₀ + 3) (by
        rw [hN4]
        rintro ⟨m, hm⟩
        push_cast at hm
        omega)
      rw [hu, hv, e3, f3] at hdj
      refine Set.disjoint_left.1 hdj hz1 ?_
      rw [segment_symm]
      exact hz2
    refine ⟨hN4, i₀, Or.inl ⟨by rw [hu], by rw [hv], by rw [e1], by rw [f1], by rw [e2],
      by rw [f2], by rw [e3], by rw [f3], ?_⟩⟩
    rw [hv, e3]
    exact hlt
  · have e1 : u (i₀ + 1) = (1, a₀) := by
      have h1 := (h.next i₀).1 (by rw [hv])
      rw [hv] at h1
      exact h1
    have f1 : v (i₀ + 1) = (1 - b₁, 0) := (h.end_eq_of_start_eq hp₁ hne₁).1 e1
    have e2 : u (i₀ + 2) = (1 - b₁, 1) := by
      have h1 := (h.next (i₀ + 1)).2.2.1 (by rw [f1])
      rw [hidx2, f1] at h1
      exact h1
    have f2 : v (i₀ + 2) = (1, 1 - a₂) := (h.end_eq_of_start_eq hp₃ hne₃).2 e2
    have e3 : u (i₀ + 3) = (0, 1 - a₂) := by
      have h1 := (h.next (i₀ + 2)).2.1 (by rw [f2])
      rw [hidx3, f2] at h1
      exact h1
    have f3 : v (i₀ + 3) = (b₀, 1) := (h.end_eq_of_start_eq hp₂ hne₂).1 e3
    have e4 : u (i₀ + 4) = (b₀, 0) := by
      have h1 := (h.next (i₀ + 3)).2.2.2 (by rw [f3])
      rw [hidx4, f3] at h1
      exact h1
    have hN4 : N = 4 := h.period_eq_four (K := i₀) (by rw [e4, hu])
      (by
        rw [e1, hu]
        exact fun e => ha₀.ne' (Prod.mk.inj e).2)
      (by
        rw [e2, hu]
        exact fun e => one_ne_zero (Prod.mk.inj e).2)
    have hlt : b₀ < 1 - b₁ := by
      by_contra hcon
      obtain ⟨z, hz1, hz2⟩ := exists_mem_segment_of_le (a := a₀) hb₀
        (by linarith : 1 - b₁ < 1) (not_lt.1 hcon)
      have hdj := h.disjoint i₀ (i₀ + 1) (by
        rw [hN4]
        rintro ⟨m, hm⟩
        push_cast at hm
        omega)
      rw [hu, hv, e1, f1] at hdj
      refine Set.disjoint_left.1 hdj ?_ hz2
      rw [segment_symm]
      exact hz1
    refine ⟨hN4, i₀, Or.inr ⟨by rw [hu], by rw [hv], by rw [e1], by rw [f1], by rw [e2],
      by rw [f2], by rw [e3], by rw [f3], ?_⟩⟩
    rw [hu, f1]
    exact hlt

end Skein.Punctured
