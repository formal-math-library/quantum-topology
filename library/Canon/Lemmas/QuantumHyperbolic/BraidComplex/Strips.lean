/-
The faces of a closed braid diagram between neighbouring slots.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Edges
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Gaps between marked letters

Going round the word, the marked letters cut the turn into gaps: the gaps of the letters at a slot
are the edges, those of the letters at a pair of slots are the faces between these slots.

## Main definitions

* `QuantumHyperbolic.BraidComplex.IsGap`: the length of the gap after a marked letter.
* `QuantumHyperbolic.BraidComplex.stripLength`: the length of the face after a crossing.

## Main results

* `QuantumHyperbolic.BraidComplex.exists_gap`: every letter is in a gap.
* `QuantumHyperbolic.BraidComplex.IsGap.unique`: the inside of a gap is in that gap only.
-/

noncomputable section

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (P : Fin w.length → Prop)

/-- The marked letter `c` is followed by `D` steps without a mark up to the next marked one. -/
structure IsGap (c : Fin w.length) (D : ℕ) : Prop where
  /-- The gap starts at a marked letter. -/
  mark : P c
  /-- A gap has a positive length. -/
  pos : 0 < D
  /-- A gap is at most once round. -/
  le : D ≤ w.length
  /-- A gap ends at a marked letter. -/
  mark_end : P (later w c D)
  /-- No letter inside is marked. -/
  unmarked : ∀ k, 0 < k → k < D → ¬ P (later w c k)

variable {w P}

/-- Two letters a number of steps apart, as times up to turns. -/
theorem later_eq_of_time {c c' : Fin w.length} {k : ℕ} {j : ℤ}
    (h : (c.val : ℝ) + k = c'.val + j * w.length) : later w c k = c' := by
  have h' : ((c.val + k : ℕ) : ℤ) = c'.val + j * w.length := by
    have : ((((c.val + k : ℕ) : ℤ)) : ℝ) = ((c'.val + j * w.length : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine Fin.ext ?_
  show (c.val + k) % w.length = c'.val
  have : (((c.val + k) % w.length : ℕ) : ℤ) = c'.val := by
    rw [Int.natCast_emod, h', Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast c'.isLt)]
  exact_mod_cast this

/-- **The gap of a point.** A time inside a gap is in no other gap and at no end of one. -/
theorem IsGap.unique {c c' : Fin w.length} {D D' : ℕ} (h : IsGap w P c D) (h' : IsGap w P c' D')
    {u u' : ℝ} (hu0 : 0 < u) (hu1 : u < D) (hu0' : 0 ≤ u') (hu1' : u' ≤ D') (j : ℤ)
    (he : (c.val : ℝ) + u = c'.val + u' + j * w.length) : c = c' ∧ u = u' := by
  rcases hu0'.eq_or_lt with h0 | h0
  · subst h0
    have hk : ∃ k : ℕ, (k : ℝ) = u := by
      refine ⟨((c'.val : ℤ) - c.val + j * w.length).toNat, ?_⟩
      have hi : u = (((c'.val : ℤ) - c.val + j * w.length : ℤ) : ℝ) := by push_cast; linarith
      have hpos : (0 : ℤ) ≤ (c'.val : ℤ) - c.val + j * w.length := by
        have := hu0.le; rw [hi] at this; exact_mod_cast this
      rw [hi]
      exact_mod_cast Int.toNat_of_nonneg hpos
    obtain ⟨k, rfl⟩ := hk
    exact absurd ((later_eq_of_time (c := c) (k := k) (j := j) (c' := c') (by linarith)).symm ▸ h'.mark)
      (h.unmarked k (by exact_mod_cast hu0) (by exact_mod_cast hu1))
  rcases hu1'.eq_or_lt with h1 | h1
  · subst h1
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) = u := ⟨(c'.val : ℤ) + D' - c.val + j * w.length, by
      push_cast; linarith⟩
    lift k to ℕ using (by exact_mod_cast hk ▸ hu0.le) with k'
    push_cast at hk
    subst hk
    have e : later w c k' = later w c' D' := by
      obtain ⟨i, hi⟩ : ∃ i : ℤ, ((later w c' D').val : ℝ) = c'.val + D' + i * w.length := by
        refine ⟨-(((c'.val + D') / w.length : ℕ) : ℤ), ?_⟩
        have hm := Nat.mod_add_div (c'.val + D') w.length
        have : (((c'.val + D') % w.length : ℕ) : ℝ) + w.length * ((c'.val + D') / w.length : ℕ) =
            c'.val + D' := by exact_mod_cast hm
        simp only [Int.cast_neg, Int.cast_natCast]
        show (((c'.val + D') % w.length : ℕ) : ℝ) = _
        linarith
      refine later_eq_of_time (j := j - i) ?_
      push_cast
      linarith
    exact absurd (e ▸ h'.mark_end) (h.unmarked k' (by exact_mod_cast hu0) (by exact_mod_cast hu1))
  obtain ⟨d, hd⟩ : ∃ d : ℤ, u - u' = d :=
    ⟨(c'.val : ℤ) - c.val + j * w.length, by push_cast; linarith⟩
  rcases lt_trichotomy d 0 with hd0 | hd0 | hd0
  · lift -d to ℕ using (by omega) with k hk
    have hk' : (k : ℝ) = -(d : ℝ) := by exact_mod_cast hk
    have hkpos : 0 < k := by omega
    refine absurd ((later_eq_of_time (c := c') (c' := c) (k := k) (j := -j) (by
      push_cast; linarith)).symm ▸ h.mark) (h'.unmarked k hkpos ?_)
    have : (k : ℝ) < D' := by linarith
    exact_mod_cast this
  · subst hd0
    simp only [Int.cast_zero, sub_eq_zero] at hd
    subst hd
    exact ⟨(later_zero w c).symm.trans
      (later_eq_of_time (j := j) (by push_cast; linarith)), rfl⟩
  · lift d to ℕ using hd0.le with k
    push_cast at hd
    refine absurd ((later_eq_of_time (c := c) (c' := c') (k := k) (j := j) (by linarith)).symm ▸
      h'.mark) (h.unmarked k (by omega) ?_)
    have : (k : ℝ) < D := by linarith
    exact_mod_cast this

/-- A gap is fixed by its end. -/
theorem IsGap.unique_end {c c' : Fin w.length} {D D' : ℕ} (h : IsGap w P c D)
    (h' : IsGap w P c' D') (he : later w c D = later w c' D') : c = c' := by
  have hs : ∀ (a : Fin w.length) (d : ℕ), d ≤ w.length →
      later w (later w a d) (w.length - d) = a := fun a d hd => by
    rw [later_later, Nat.add_sub_cancel' hd, later_length]
  rcases lt_trichotomy D D' with hlt | heq | hlt
  · refine absurd ?_ (h'.unmarked (D' - D) (by omega) (Nat.sub_lt h'.pos h.pos))
    have := hs c D h.le
    rw [he, later_later, show D' + (w.length - D) = D' - D + w.length by have := h.le; omega,
      later_add_length] at this
    exact this ▸ h.mark
  · rw [← hs c D h.le, he, heq, hs c' D' h'.le]
  · refine absurd ?_ (h.unmarked (D - D') (by omega) (Nat.sub_lt h.pos h'.pos))
    have := hs c' D' h'.le
    rw [← he, later_later, show D + (w.length - D') = D - D' + w.length by
      have := h'.le; omega, later_add_length] at this
    exact this ▸ h'.mark

open Classical in
/-- **Every letter is in a gap.** -/
theorem exists_gap (D : Fin w.length → ℕ) (hD : ∀ c, P c → IsGap w P c (D c)) (hP : ∃ c, P c)
    (c₀ : Fin w.length) : ∃ c k, P c ∧ k < D c ∧ later w c k = c₀ := by
  have hex : ∃ d, d < w.length ∧ P (later w c₀ (w.length - d)) := by
    obtain ⟨c, hc⟩ := hP
    refine ⟨(c₀.val + w.length - c.val) % w.length, Nat.mod_lt _ c.pos, ?_⟩
    convert hc using 1
    refine Fin.ext ?_
    show (c₀.val + (w.length - (c₀.val + w.length - c.val) % w.length)) % w.length = c.val
    have := c.isLt; have := c₀.isLt
    rcases le_or_gt c.val c₀.val with h | h
    · rw [show c₀.val + w.length - c.val = c₀.val - c.val + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show c₀.val - c.val < w.length by omega),
        show c₀.val + (w.length - (c₀.val - c.val)) = c.val + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
    · rw [Nat.mod_eq_of_lt (show c₀.val + w.length - c.val < w.length by omega),
        show c₀.val + (w.length - (c₀.val + w.length - c.val)) = c.val by omega,
        Nat.mod_eq_of_lt c.isLt]
  obtain ⟨hdL, hdP⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hg := hD _ hdP
  refine ⟨_, d, hdP, ?_, by rw [later_later, Nat.sub_add_cancel hdL.le, later_length]⟩
  by_contra hle
  rw [not_lt] at hle
  refine Nat.find_min hex (Nat.sub_lt (hg.pos.trans_le hle) hg.pos) ⟨by omega, ?_⟩
  rw [show w.length - (d - D (later w c₀ (w.length - d))) =
    w.length - d + D (later w c₀ (w.length - d)) by omega, ← later_later]
  exact hg.mark_end

variable (w)

/-- A crossing at a pair of slots is met again. -/
theorem exists_stripLength (c : Fin w.length) :
    ∃ d, 0 < d ∧ gen w (later w c d) = gen w c :=
  ⟨w.length, c.pos, by rw [later_length]⟩

/-- The number of letters to the next crossing at the same pair of slots. -/
def stripLength (c : Fin w.length) : ℕ := Nat.find (exists_stripLength w c)

/-- The faces between two slots are gaps. -/
theorem isGap_strip {m : ℕ} {c : Fin w.length} (h : gen w c = m) :
    IsGap w (fun c => gen w c = m) c (stripLength w c) where
  mark := h
  pos := (Nat.find_spec (exists_stripLength w c)).1
  le := Nat.find_min' _ ⟨c.pos, by rw [later_length]⟩
  mark_end := (Nat.find_spec (exists_stripLength w c)).2.trans h
  unmarked k hk0 hk hk' := Nat.find_min (exists_stripLength w c) hk ⟨hk0, hk'.trans h.symm⟩

/-- The edges are gaps. -/
theorem isGap_edge (e : Edge w) :
    IsGap w (fun c => MeetsSlot w c (slot w (source w e))) e.1 (offset w e) where
  mark := meetsSlot_slot w (source w e)
  pos := one_le_offset w e
  le := offset_le w e
  mark_end := meetsSlot_later_offset w e
  unmarked _ hk0 hk := not_meetsSlot_of_lt w e hk0 hk

end QuantumHyperbolic.BraidComplex

end
