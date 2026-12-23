/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.Horocycle

/-!
# Triangles of vectors with bounded lambda lengths fill the plane

Let vectors of the plane be attached to the points of a set, with a set of pairs, the edges,
such that beyond every edge there is a triangle of edges in counterclockwise order and the
absolute values of the determinants along edges lie between two positive bounds.  Then every
point of the upper half-plane lies in one of the triangles.

From an edge that does not see the point `z` on its near side one steps across: one end of the
edge, the pivot `r`, is kept, and the cotangent `B_z(p, q) / [p q]` of the angle under which the
edge is seen decreases by at least a constant times `Q_z(r)`.  As the product of the heights
`Q_z` of the two ends is bounded below, one of them is bounded below, and a pivot of small
height can be kept only finitely often; so the cotangent would become negative.

## Main statements

* `Teichmuller.sub_horoPair_div_fst`, `Teichmuller.sub_horoPair_div_snd`: the decrease at a step.
* `Teichmuller.exists_triangle_horoSide_nonpos`: the point lies in a triangle beyond the edge.
-/

open UpperHalfPlane

namespace Teichmuller

variable {C : Type*} {u : C → ℝ × ℝ} {E : C → C → Prop} {m M : ℝ}

/-- The decrease of the cotangent when the first end of the edge is kept. -/
theorem sub_horoPair_div_fst (z : ℍ) {p q c : ℝ × ℝ} (h : 0 < vecDet3 q p c) :
    horoPair z p q / vecDet p q - horoPair z p c / vecDet p c =
      horoHeight z p * (|vecDet c q| / (|vecDet p c| * |vecDet p q|)) := by
  obtain ⟨h1, h2, -⟩ := vecDet3_ne_zero h
  have h1' : vecDet p q ≠ 0 := fun e => h1 (by rw [vecDet_swap, e, neg_zero])
  have hneg : vecDet c q / (vecDet p c * vecDet p q) < 0 := by
    have e : vecDet3 q p c = -(vecDet c q / (vecDet p c * vecDet p q)) *
        (vecDet p c * vecDet p q) ^ 2 := by
      rw [vecDet3, vecDet_swap p q]
      field_simp
    have hsq : 0 < (vecDet p c * vecDet p q) ^ 2 := by positivity
    rw [e] at h
    linarith [pos_of_mul_pos_left h hsq.le]
  rw [← neg_sub, horoPair_div_sub z h1' h2, ← abs_mul, ← abs_div, abs_of_neg hneg]
  ring

/-- The decrease of the cotangent when the second end of the edge is kept. -/
theorem sub_horoPair_div_snd (z : ℍ) {p q c : ℝ × ℝ} (h : 0 < vecDet3 q p c) :
    horoPair z p q / vecDet p q - horoPair z c q / vecDet c q =
      horoHeight z q * (|vecDet p c| / (|vecDet c q| * |vecDet p q|)) := by
  obtain ⟨h1, h2, h3⟩ := vecDet3_ne_zero h
  have h1' : vecDet q c ≠ 0 := fun e => h3 (by rw [vecDet_swap, e, neg_zero])
  have e := horoPair_div_sub z h1 (c := c) h1'
  have hpos : 0 < vecDet c p / (vecDet q c * vecDet q p) := by
    have e' : vecDet3 q p c = vecDet c p / (vecDet q c * vecDet q p) *
        (vecDet q c * vecDet q p) ^ 2 := by
      rw [vecDet3, vecDet_swap q c, vecDet_swap c p]
      field_simp
    rw [e'] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  have habs : |vecDet p c| / (|vecDet c q| * |vecDet p q|) =
      vecDet c p / (vecDet q c * vecDet q p) := by
    rw [← abs_of_pos hpos, abs_div, abs_mul, vecDet_swap c p, abs_neg, vecDet_swap c q, abs_neg,
      vecDet_swap q p, abs_neg]
  rw [habs, ← mul_div_assoc, ← e, horoPair_comm z q p, horoPair_comm z q c,
    vecDet_swap q p, vecDet_swap q c]
  ring

/-- **The triangles fill the plane.**  If beyond every edge there is a triangle and the
determinants along edges are bounded from above and below, then beyond an edge `p q` on the far
side of which `z` lies there is a triangle containing `z`. -/
theorem exists_triangle_horoSide_nonpos
    (hface : ∀ p q, E p q → ∃ c, E p c ∧ E c q ∧ 0 < vecDet3 (u q) (u p) (u c))
    (hm : 0 < m) (hlo : ∀ p q, E p q → m ≤ |vecDet (u p) (u q)|)
    (hhi : ∀ p q, E p q → |vecDet (u p) (u q)| ≤ M) (z : ℍ) {p q : C} (hpq : E p q)
    (hside : 0 < horoSide z (u p) (u q)) :
    ∃ a b c, E b a ∧ E b c ∧ E c a ∧ 0 < vecDet3 (u a) (u b) (u c) ∧
      horoSide z (u a) (u b) ≤ 0 ∧ horoSide z (u b) (u c) ≤ 0 ∧
      horoSide z (u c) (u a) ≤ 0 := by
  by_contra hno
  -- the cotangent of the angle under which an edge is seen
  let k : C → C → ℝ := fun p q => horoPair z (u p) (u q) / vecDet (u p) (u q)
  have hk : ∀ p q, E p q → (0 < k p q ↔ 0 < horoSide z (u p) (u q)) := by
    intro p q h
    have hne : vecDet (u p) (u q) ≠ 0 := abs_pos.1 (hm.trans_le (hlo p q h))
    have e : horoSide z (u p) (u q) = k p q * vecDet (u p) (u q) ^ 2 := by
      simp only [k, horoSide]
      field_simp
    rw [e, mul_pos_iff_of_pos_right (by positivity)]
  have hM : 0 < M := hm.trans_le ((hlo p q hpq).trans (hhi p q hpq))
  set ε := m / (M * M) with hεdef
  have hε : 0 < ε := by positivity
  -- one step
  have hstep : ∀ p q, E p q → 0 < k p q → ∃ c,
      (E p c ∧ 0 < k p c ∧ k p c ≤ k p q - ε * horoHeight z (u p)) ∨
      (E c q ∧ 0 < k c q ∧ k c q ≤ k p q - ε * horoHeight z (u q)) := by
    intro p q h hp
    obtain ⟨c, hpc, hcq, hor⟩ := hface p q h
    have hbound : ∀ a b d e f g, E a b → E d e → E f g →
        ε ≤ |vecDet (u a) (u b)| / (|vecDet (u d) (u e)| * |vecDet (u f) (u g)|) := by
      intro a b d e f g h1 h2 h3
      have := hlo a b h1
      have := hm.trans_le (hlo d e h2)
      have := hm.trans_le (hlo f g h3)
      rw [hεdef]
      apply div_le_div₀ (abs_nonneg _) (hlo a b h1) (by positivity)
      exact mul_le_mul (hhi d e h2) (hhi f g h3) (abs_nonneg _) hM.le
    refine ⟨c, ?_⟩
    by_cases hA : 0 < horoSide z (u p) (u c)
    · refine Or.inl ⟨hpc, (hk p c hpc).2 hA, ?_⟩
      have h1 := sub_horoPair_div_fst z hor
      have h2 := mul_le_mul_of_nonneg_left (hbound c q p c p q hcq hpc h)
        (horoHeight_nonneg z (u p))
      simp only [k]
      linarith
    · have hB : 0 < horoSide z (u c) (u q) := by
        by_contra hB
        have h0 := (hk p q h).1 hp
        exact hno ⟨q, p, c, h, hpc, hcq, hor, by rw [horoSide_swap]; linarith, not_lt.1 hA,
          not_lt.1 hB⟩
      refine Or.inr ⟨hcq, (hk c q hcq).2 hB, ?_⟩
      have h1 := sub_horoPair_div_snd z hor
      have h2 := mul_le_mul_of_nonneg_left (hbound p c c q p q hpc hcq h)
        (horoHeight_nonneg z (u q))
      simp only [k]
      linarith
  have hpos : ∀ p q, E p q → 0 < horoHeight z (u p) ∧ 0 < horoHeight z (u q) ∧
      m ^ 2 ≤ horoHeight z (u p) * horoHeight z (u q) := by
    intro p q h
    have hprod : m ^ 2 ≤ horoHeight z (u p) * horoHeight z (u q) := by
      rw [horoHeight_mul_horoHeight]
      nlinarith [hlo p q h, sq_abs (vecDet (u p) (u q)), sq_nonneg (horoPair z (u p) (u q))]
    have := horoHeight_nonneg z (u p)
    have := horoHeight_nonneg z (u q)
    refine ⟨lt_of_le_of_ne ‹_› ?_, lt_of_le_of_ne ‹_› ?_, hprod⟩ <;>
    · intro e
      rw [← e] at hprod
      nlinarith
  -- a pivot of small height can be kept only finitely often
  have hfst : ∀ (n : ℕ) (p q : C), E p q → 0 < k p q → horoHeight z (u q) < m →
      k p q < n * (ε * horoHeight z (u q)) →
      ∃ p' q', E p' q' ∧ 0 < k p' q' ∧ k p' q' ≤ k p q - ε * m := by
    intro n
    induction n with
    | zero => intro p q _ h0 _ hn; simp at hn; linarith
    | succ n ih =>
      intro p q h h0 hq hn
      obtain ⟨hp1, hq1, hprod⟩ := hpos p q h
      have hp2 : m ≤ horoHeight z (u p) := by nlinarith
      obtain ⟨c, ⟨hE, hc, hle⟩ | ⟨hE, hc, hle⟩⟩ := hstep p q h h0
      · exact ⟨p, c, hE, hc, hle.trans (by gcongr)⟩
      · push_cast at hn
        obtain ⟨p', q', h', hk', hle'⟩ := ih c q hE hc hq (by linarith)
        exact ⟨p', q', h', hk', by nlinarith [mul_pos hε hq1]⟩
  have hsnd : ∀ (n : ℕ) (p q : C), E p q → 0 < k p q → horoHeight z (u p) < m →
      k p q < n * (ε * horoHeight z (u p)) →
      ∃ p' q', E p' q' ∧ 0 < k p' q' ∧ k p' q' ≤ k p q - ε * m := by
    intro n
    induction n with
    | zero => intro p q _ h0 _ hn; simp at hn; linarith
    | succ n ih =>
      intro p q h h0 hq hn
      obtain ⟨hp1, hq1, hprod⟩ := hpos p q h
      have hq2 : m ≤ horoHeight z (u q) := by nlinarith
      obtain ⟨c, ⟨hE, hc, hle⟩ | ⟨hE, hc, hle⟩⟩ := hstep p q h h0
      · push_cast at hn
        obtain ⟨p', q', h', hk', hle'⟩ := ih p c hE hc hq (by linarith)
        exact ⟨p', q', h', hk', by nlinarith [mul_pos hε hp1]⟩
      · exact ⟨c, q, hE, hc, hle.trans (by gcongr)⟩
  -- so the cotangent drops by a fixed amount
  have hdrop : ∀ p q, E p q → 0 < k p q →
      ∃ p' q', E p' q' ∧ 0 < k p' q' ∧ k p' q' ≤ k p q - ε * m := by
    intro p q h h0
    obtain ⟨hp1, hq1, -⟩ := hpos p q h
    rcases lt_or_ge (horoHeight z (u q)) m with hq | hq
    · obtain ⟨n, hn⟩ := exists_nat_gt (k p q / (ε * horoHeight z (u q)))
      exact hfst n p q h h0 hq ((div_lt_iff₀ (by positivity)).1 hn)
    · rcases lt_or_ge (horoHeight z (u p)) m with hp | hp
      · obtain ⟨n, hn⟩ := exists_nat_gt (k p q / (ε * horoHeight z (u p)))
        exact hsnd n p q h h0 hp ((div_lt_iff₀ (by positivity)).1 hn)
      · obtain ⟨c, ⟨hE, hc, hle⟩ | ⟨hE, hc, hle⟩⟩ := hstep p q h h0
        · exact ⟨p, c, hE, hc, hle.trans (by gcongr)⟩
        · exact ⟨c, q, hE, hc, hle.trans (by gcongr)⟩
  have hmain : ∀ (n : ℕ) (p q : C), E p q → 0 < k p q → ¬ k p q < n * (ε * m) := by
    intro n
    induction n with
    | zero => intro p q _ h0; simp; linarith
    | succ n ih =>
      intro p q h h0 hn
      push_cast at hn
      obtain ⟨p', q', h', hk', hle⟩ := hdrop p q h h0
      exact ih p' q' h' hk' (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (k p q / (ε * m))
  exact hmain n p q hpq ((hk p q hpq).2 hside) ((div_lt_iff₀ (by positivity)).1 hn)

end Teichmuller
