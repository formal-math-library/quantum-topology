/-
A straight wave with both levels beside a part with no unit.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.GapShape
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LineCrossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTight
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveEnds

/-!
# A straight wave beside a part with no unit

Let a straight wave turn once in each strip of a part of multiplicity two and cross it at two
different levels inside. Then two of its crossings next to each other in that part turn opposite
ways. If the windings across the other part are no units, the crossing between is a gap that is
no unit, while in the orbit of a product of two powers each gap between opposite signs is one.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.false_of_straight_nonunit`
-/

open Set
open FreeGroup (of syllableProd GapShape)

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {c : ℝ → ℂ} {a a₁ b₁ b : ℝ} {k P α₀ : ℤ} {s : ℤ → ℝ}

/-- Two different rises in a part leave neighbouring crossings there with different rises. -/
private theorem exists_change {c : ℝ → ℂ} {k P : ℤ} {s : ℤ → ℝ} {i : Fin 3}
    (hlev : ∃ j j', 0 < j ∧ j + 1 < 2 * P ∧ stripPart (k + j) = i ∧ 0 < j' ∧ j' + 1 < 2 * P ∧
      stripPart (k + j') = i ∧
      ⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋ ≠ ⌊(c (s (j' + 1))).im⌋ - ⌊(c (s j')).im⌋) :
    ∃ j, 0 < j ∧ j + 3 < 2 * P ∧ stripPart (k + j) = i ∧
      ⌊(c (s (j + 3))).im⌋ - ⌊(c (s (j + 2))).im⌋ ≠ ⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋ := by
  by_contra hno
  push Not at hno
  set rise : ℤ → ℤ := fun j => ⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋ with hrise
  have hrun : ∀ (j : ℤ) (n : ℕ), 0 < j → j + 2 * n + 1 < 2 * P → stripPart (k + j) = i →
      rise (j + 2 * n) = rise j := by
    intro j n hj
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hlt hk
      have := hno (j + 2 * n) (by omega) (by push_cast at hlt; omega)
        (by rwa [← add_assoc, stripPart_add_two_mul])
      rw [← ih (by push_cast at hlt; omega) hk]
      simp only [hrise]
      push_cast
      ring_nf at this ⊢
      exact this
  obtain ⟨j₁, j, h0, h1, hk, hj0, hj1, hjk, hne⟩ := hlev
  obtain ⟨m, hm⟩ := LevelFrame.exists_eq_add_two_mul (hjk.trans hk.symm)
  rcases le_or_gt 0 m with g | g
  · have := hrun j₁ m.toNat h0 (by omega) hk
    rw [show j₁ + 2 * (m.toNat : ℤ) = j by omega] at this
    simp only [hrise] at this
    omega
  · have := hrun j (-m).toNat hj0 (by omega) hjk
    rw [show j + 2 * ((-m).toNat : ℤ) = j₁ by omega] at this
    simp only [hrise] at this
    omega

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- Three crossings in turn of a straight wave with two levels in a part of multiplicity two turn
opposite ways in that part. -/
private theorem exists_opposite_run {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    {W : Fin 3 → M → Circle} (hW : ∀ i, i ≠ 0 → F.IsPartTurn i (W i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q))
    (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s)
    (hthin : ∀ j, 0 < j → j + 1 < 2 * P → stripPart (k + j) = q →
      |α q + β q * (⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋)| ≤ 1)
    (hlev : ∃ j j', 0 < j ∧ j + 1 < 2 * P ∧ stripPart (k + j) = q ∧ 0 < j' ∧ j' + 1 < 2 * P ∧
      stripPart (k + j') = q ∧
      ⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋ ≠ ⌊(c (s (j' + 1))).im⌋ - ⌊(c (s j')).im⌋) :
    ∃ (t : ℕ → ℝ) (w₀ : ℕ → ℤ), (∀ p ≤ 2 * 1,
        F.IsPiece (fun x => (γ x : M)) (if Even p then q else r) (t p) (t (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun x => (γ x : M)) (t p) (t (p + 1)) (w₀ p)) ∧
      (∀ p ≤ 2 * 1, Even p → w₀ p = 1 ∨ w₀ p = -1) ∧ t (2 * 1 + 1) ≤ t 0 + 1 ∧
      decide (0 < w₀ 0) ≠ decide (0 < w₀ 2) ∧ ∃ d, w₀ 1 = α r + β r * d := by
  obtain ⟨z, hz⟩ : Odd (α q) := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have := Int.isUnit_iff.1 (hcq.isUnit_of_dvd' h2 (hβq ▸ dvd_rfl))
    omega
  have hs := h.straight
  have hodd : ∀ j, 0 < j → j + 1 < 2 * P → stripPart (k + j) = q →
      α q + β q * (⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋) = 1 ∨
        α q + β q * (⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋) = -1 := fun j h0 h1 hk => by
    have := abs_le.1 (hthin j h0 h1 hk)
    rw [hβq] at this ⊢
    omega
  obtain ⟨j, hj0, hj3, hjk, hne⟩ := exists_change hlev
  have hjk2 : stripPart (k + (j + 2)) = q := by
    rw [← add_assoc, show k + j + 2 = k + j + 2 * 1 by ring, stripPart_add_two_mul, hjk]
  have hjk1 : stripPart (k + (j + 1)) = r := by
    have e : stripPart (k + (j + 1)) ≠ stripPart (k + j) := by
      rw [← add_assoc]
      unfold stripPart
      simp only [Int.even_add_one]
      split_ifs <;> decide
    rw [hjk] at e
    have h0 : stripPart (k + (j + 1)) ≠ 0 := by unfold stripPart; split_ifs <;> decide
    revert e h0 hq hr hqr
    generalize stripPart (k + (j + 1)) = x
    intro hq hr hqr e h0
    fin_cases q <;> fin_cases r <;> fin_cases x <;> simp at *
  -- the run of the three crossings
  set w₀ : ℕ → ℤ := fun p => α (if Even p then q else r) + β (if Even p then q else r) *
    (⌊(c (s (j + p + 1))).im⌋ - ⌊(c (s (j + p))).im⌋) with hw₀
  have hrun : ∀ p : ℕ, p ≤ 2 * 1 → F.IsPiece (fun x => (γ x : M)) (if Even p then q else r)
      (s (j + p)) (s (j + (p + 1 : ℕ))) ∧ HasWinding (W (if Even p then q else r))
        (fun x => (γ x : M)) (s (j + p)) (s (j + (p + 1 : ℕ))) (w₀ p) := by
    intro p hp
    have hpart : stripPart (k + (j + p)) = if Even p then q else r := by
      interval_cases p
      · simpa using hjk
      · simpa using hjk1
      · simpa using hjk2
    rw [show j + ((p + 1 : ℕ) : ℤ) = j + p + 1 by push_cast; ring]
    exact hs.isPiece h.isReturn h.le_left h.right_le (hW _ (by split_ifs <;> assumption))
      (by omega) (by omega) hpart
  have h02 : (w₀ 0 = 1 ∧ w₀ 2 = -1 ∨ w₀ 0 = -1 ∧ w₀ 2 = 1) := by
    have a0 := hodd j hj0 (by omega) hjk
    have a2 := hodd (j + 2) (by omega) (by omega) hjk2
    rw [show j + 2 + 1 = j + 3 by ring] at a2
    simp only [hw₀, Nat.cast_zero, add_zero, Nat.cast_ofNat, if_pos Even.zero, if_pos even_two]
    rw [show j + 2 + 1 = j + 3 by ring]
    rw [hβq] at a0 a2 ⊢
    generalize ⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋ = A₀ at a0 hne ⊢
    generalize ⌊(c (s (j + 3))).im⌋ - ⌊(c (s (j + 2))).im⌋ = A₂ at a2 hne ⊢
    clear * - a0 a2 hne
    rcases a0 with a0 | a0 <;> rcases a2 with a2 | a2
    · omega
    · exact .inl ⟨a0, a2⟩
    · exact .inr ⟨a0, a2⟩
    · omega
  have hw1 : w₀ 1 = α r + β r * (⌊(c (s (j + 1 + 1))).im⌋ - ⌊(c (s (j + 1))).im⌋) := by
    simp [hw₀]
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ p, t p = s (j + p) := ⟨_, fun _ => rfl⟩
  simp only [← ht] at hrun
  clear_value w₀
  have hunit' : ∀ p ≤ 2 * 1, Even p → w₀ p = 1 ∨ w₀ p = -1 := fun p hp hev => by
    interval_cases p
    · rcases h02 with g | g <;> simp [g.1]
    · simp at hev
    · rcases h02 with g | g <;> simp [g.2]
  have hspan : t (2 * 1 + 1) ≤ t 0 + 1 := by
    rw [ht, ht]
    have e1 := hs.le_of_le le_rfl (show 0 ≤ j + ((0 : ℕ) : ℤ) by omega) (by omega)
    have e2 := hs.le_of_le (show 0 ≤ j + ((2 * 1 + 1 : ℕ) : ℤ) by omega)
      (show j + ((2 * 1 + 1 : ℕ) : ℤ) ≤ 2 * P by omega) le_rfl
    rw [hs.first] at e1
    rw [hs.last] at e2
    linarith [h.le_left, h.right_le, h.length_le]
  exact ⟨t, w₀, hrun, hunit', hspan, by rcases h02 with g | g <;> simp [g.1, g.2], _, hw1⟩

end LevelFrame

namespace LevelFrame.IsTautCircle

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- **No straight wave with both levels beside a part with no unit.** The two levels of the part
`q` of multiplicity two go on with a middle level, the wave turns once in each of its strips and
crosses there at two levels inside, and the word of the circle is in the orbit of a product of two powers. -/
theorem false_of_straight_nonunit (hT : F.IsTautCircle γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle}
    {R : Fin 3 → M → ℝ} (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 2 ≤ β r) (hcr : IsCoprime (α r) (β r))
    (hunit : ∀ d, (α r + β r * d).natAbs ≠ 1) {k₀ e l : ℤ} (hk₀ : stripPart k₀ = q)
    (hmid : F.IsMiddleLevel γ k₀ e l) {k₁ j₁ : ℤ} (hk₁ : stripPart k₁ = r)
    (hj₁ : HasLevel (F.crossingEnds γ k₁) j₁) (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s)
    (hthin : ∀ j, 0 < j → j + 1 < 2 * P → stripPart (k + j) = q →
      |α q + β q * (⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋)| ≤ 1)
    (hlev : ∃ j j', 0 < j ∧ j + 1 < 2 * P ∧ stripPart (k + j) = q ∧ 0 < j' ∧ j' + 1 < 2 * P ∧
      stripPart (k + j') = q ∧
      ⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋ ≠ ⌊(c (s (j' + 1))).im⌋ - ⌊(c (s j')).im⌋)
    (horb : ∀ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ), StrictMono ν → ν (2 * N) = ν 0 + 1 →
      (∀ p, (if Even p then q else r) ≠ 0 ∧
        F.IsPiece (fun x => (γ x : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun x => (γ x : M)) (ν p) (ν (p + 1)) (w p)) →
      ∃ (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ), IsConj
        (((List.range (2 * N)).map fun p =>
          of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod)
        (φ (of 0 ^ A * of 1 ^ B))) : False := by
  obtain ⟨t, w₀, hrun, hunit', hspan, hne, d, hw1⟩ := LevelFrame.exists_opposite_run (r := r) hq hr
    hqr (fun i hi => (hM i hi).isPartTurn) hβq hcq h hthin hlev
  obtain ⟨x, y, z', hxy, hyz, -, gy, gz, -, he⟩ := hmid.low_before
  obtain ⟨x', y', z'', hxy', hyz', -, gy', gz', -, he'⟩ := hmid.high_before
  obtain ⟨N, ν, w, n, g, rest, hν, hν2, -, -, hpieces, hn, hg, -, htight, hprod⟩ :=
    hT.exists_tight_word hfin hq hr hqr hM hβq hcq hβr hcr hk₀ (e := e) (l := l)
      ⟨_, hyz, gy, gz, he⟩ ⟨_, hyz', gy', gz', he'⟩ hmid hk₁ hj₁ (.inr (hunit j₁)) (m := 1)
      (t := t) (w₀ := w₀) hrun hunit' hspan
  obtain ⟨φ, A, B, hconj⟩ := horb N ν w hν hν2 hpieces
  rw [← hprod] at hconj
  have hgap := (FreeGroup.gapShape_of_isConj φ A B htight hconj).opposite
    ((decide (0 < w₀ 0), w₀ 1), (decide (0 < w₀ 2), g)) (by simp [List.cyclicPairs, List.succPairs, List.range_succ])
    hne
  exact hunit d (hw1 ▸ hgap)

end LevelFrame.IsTautCircle

end Manifold3.SeifertIsotopy
