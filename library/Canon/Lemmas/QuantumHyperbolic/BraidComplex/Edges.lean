/-
The edges of the closed diagram of a braid word.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Basic

/-!
# The edges of a closed braid

An edge runs along one slot from the crossing where it starts to the next crossing at this slot,
going round the word.  So the last ends of the edges are exactly the ends that arrive, and every
level of a slot with a crossing is passed by one edge.

## Main results

* `QuantumHyperbolic.BraidComplex.slot_target`: an edge stays in its slot.
* `QuantumHyperbolic.BraidComplex.existsUnique_target_eq`: every arriving end ends one edge.
* `QuantumHyperbolic.BraidComplex.existsUnique_passing`: the edge over a level of a slot.
-/

noncomputable section

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- Whether the crossing `c` is at the slot `m`. -/
def MeetsSlot (c : Fin w.length) (m : ℕ) : Prop := gen w c = m ∨ gen w c + 1 = m

/-- The letter `k` places after `c`, going round. -/
def later (c : Fin w.length) (k : ℕ) : Fin w.length :=
  ⟨(c.val + k) % w.length, Nat.mod_lt _ c.pos⟩

/-- The letter of number `k` places after a letter `k'` places after `c`. -/
theorem later_later (c : Fin w.length) (k k' : ℕ) :
    later w (later w c k) k' = later w c (k + k') :=
  Fin.ext (by simp [later, Nat.add_assoc])

/-- Going once round gives the letter back. -/
theorem later_add_length (c : Fin w.length) (k : ℕ) : later w c (k + w.length) = later w c k :=
  Fin.ext (by simp [later, ← Nat.add_assoc])

/-- Nothing later is the letter itself. -/
@[simp] theorem later_zero (c : Fin w.length) : later w c 0 = c :=
  Fin.ext (by simp [later, Nat.mod_eq_of_lt c.isLt])

/-- A whole turn later is the letter itself. -/
@[simp] theorem later_length (c : Fin w.length) : later w c w.length = c := by
  exact Fin.ext (by simp [later, Nat.mod_eq_of_lt c.isLt])

/-- The crossing of an end meets its slot. -/
theorem meetsSlot_slot (h : End w) : MeetsSlot w h.1 (slot w h) := by
  rcases h with ⟨c, o, i⟩
  cases i
  · exact Or.inl (by simp [slot])
  · exact Or.inr (by simp [slot])

/-- A crossing meets two slots below the number of strands. -/
theorem gen_succ_lt {w : List (Fin (n - 1) × Bool)} (c : Fin w.length) : gen w c + 1 < n := by
  have := (w.get c).1.isLt
  unfold gen
  omega

/-- The slots are below the number of strands. -/
theorem slot_lt {w : List (Fin (n - 1) × Bool)} (h : End w) : slot w h < n := by
  have := gen_succ_lt h.1
  have := Bool.toNat_le h.2.2
  simp only [slot]
  omega

/-- The last end of an edge is `offset` letters later. -/
theorem target_fst (e : Edge w) : (target w e).1 = later w e.1 (offset w e) := rfl

/-- The last end of an edge arrives. -/
@[simp] theorem target_snd_fst (e : Edge w) : (target w e).2.1 = false := rfl

/-- An edge has a positive length. -/
theorem one_le_offset (e : Edge w) : 1 ≤ offset w e := (Nat.find_spec (exists_offset w e)).1

/-- An edge is at most once round. -/
theorem offset_le (e : Edge w) : offset w e ≤ w.length := by
  refine Nat.find_min' _ ⟨e.1.pos, ?_⟩
  have : (e.1.val + w.length) % w.length = e.1.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt e.1.isLt]
  simp only [this, Fin.eta, slot, source]
  cases e.2 <;> simp

/-- The crossing at the end of an edge meets its slot. -/
theorem meetsSlot_later_offset (e : Edge w) :
    MeetsSlot w (later w e.1 (offset w e)) (slot w (source w e)) :=
  (Nat.find_spec (exists_offset w e)).2

/-- No crossing inside an edge meets its slot. -/
theorem not_meetsSlot_of_lt (e : Edge w) {k : ℕ} (hk : 0 < k) (hk' : k < offset w e) :
    ¬ MeetsSlot w (later w e.1 k) (slot w (source w e)) :=
  fun h => Nat.find_min (exists_offset w e) hk' ⟨hk, h⟩

/-- An edge stays in its slot. -/
theorem slot_target (e : Edge w) : slot w (target w e) = slot w (source w e) := by
  rcases meetsSlot_later_offset w e with h | h
  · have h2 : gen w (later w e.1 (offset w e)) + (gen w (later w e.1 (offset w e)) !=
        slot w (source w e)).toNat = slot w (source w e) := by simp [h]
    exact h2
  · have hne : gen w (later w e.1 (offset w e)) ≠ slot w (source w e) := by omega
    have h2 : gen w (later w e.1 (offset w e)) + (gen w (later w e.1 (offset w e)) !=
        slot w (source w e)).toNat = slot w (source w e) := by
      rw [bne_iff_ne.2 hne]; simpa using h
    exact h2

/-- Ends at one crossing with one leaving bit and one slot are equal. -/
theorem end_ext {h h' : End w} (h1 : h.1 = h'.1) (h2 : h.2.1 = h'.2.1)
    (h3 : slot w h = slot w h') : h = h' := by
  rcases h with ⟨c, o, i⟩
  rcases h' with ⟨c', o', i'⟩
  obtain rfl : c = c' := h1
  obtain rfl : o = o' := h2
  cases i <;> cases i' <;> simp [slot] at h3 ⊢

/-- An edge of a slot is fixed by its first crossing. -/
theorem edge_ext {e e' : Edge w} (h1 : e.1 = e'.1)
    (h2 : slot w (source w e) = slot w (source w e')) : e = e' := by
  have := end_ext w (h := source w e) (h' := source w e') h1 rfl h2
  exact Prod.ext h1 (congrArg (·.2.2) this)

/-- **The edge over a level.** At a slot that some crossing meets there is exactly one edge which
passes from before the letter `c` to `c` or further. -/
theorem existsUnique_passing (c : Fin w.length) {m : ℕ} (hm : ∃ c', MeetsSlot w c' m) :
    ∃! e : Edge w, slot w (source w e) = m ∧
      ∃ k, 0 < k ∧ k ≤ offset w e ∧ later w e.1 k = c := by
  classical
  have hex : ∃ d, 0 < d ∧ d ≤ w.length ∧ MeetsSlot w (later w c (w.length - d)) m := by
    obtain ⟨c', hc'⟩ := hm
    rcases lt_or_ge c'.val c.val with h | h
    · refine ⟨c.val - c'.val, by omega, by omega, ?_⟩
      convert hc' using 1
      ext
      simp only [later]
      rw [show c.val + (w.length - (c.val - c'.val)) = c'.val + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt c'.isLt]
    · refine ⟨c.val + w.length - c'.val, by omega, by omega, ?_⟩
      convert hc' using 1
      ext
      simp only [later]
      rw [show c.val + (w.length - (c.val + w.length - c'.val)) = c'.val by omega,
        Nat.mod_eq_of_lt c'.isLt]
  obtain ⟨hd0, hdL, hdm⟩ := Nat.find_spec hex
  set d := Nat.find hex
  set s := later w c (w.length - d) with hs
  obtain ⟨i, hi⟩ : ∃ i, slot w (source w (s, i)) = m := by
    rcases hdm with h | h
    · exact ⟨false, by simp [slot, source, h]⟩
    · exact ⟨true, by simp [slot, source, h]⟩
  have hsd : later w s d = c := by
    rw [hs, later_later, Nat.sub_add_cancel hdL, later_length]
  refine ⟨(s, i), ⟨hi, d, hd0, ?_, hsd⟩, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := meetsSlot_later_offset w (s, i)
    rw [hi] at h1
    have h0 := one_le_offset w (s, i)
    refine Nat.find_min hex (show d - offset w (s, i) < d by omega) ⟨by omega, by omega, ?_⟩
    rw [show w.length - (d - offset w (s, i)) = w.length - d + offset w (s, i) by omega,
      ← later_later]
    exact h1
  · rintro ⟨c₁, i₁⟩ ⟨hm₁, k, hk0, hkle, hk⟩
    have hk2 : k ≤ w.length := hkle.trans (offset_le w _)
    have h1 : later w c (w.length - k) = c₁ := by
      rw [← hk, later_later, Nat.add_sub_cancel' hk2, later_length]
    have hkd : k = d := by
      refine le_antisymm ?_ (Nat.find_min' hex ⟨hk0, hk2, by rw [h1, ← hm₁]; exact meetsSlot_slot w (source w (c₁, i₁))⟩)
      by_contra hlt
      rw [not_le] at hlt
      refine not_meetsSlot_of_lt w (c₁, i₁) (show 0 < k - d by omega) (by omega) ?_
      rw [hm₁]
      show MeetsSlot w (later w c₁ (k - d)) m
      rw [← h1, later_later, show w.length - k + (k - d) = w.length - d by omega]
      exact hdm
    refine edge_ext w ?_ (hm₁.trans hi.symm)
    show c₁ = s
    rw [← h1, hkd]

/-- **The edge into an end.** Every arriving end is the last end of exactly one edge. -/
theorem existsUnique_target_eq (h : End w) (hout : h.2.1 = false) :
    ∃! e : Edge w, target w e = h := by
  obtain ⟨e, ⟨hm, k, hk0, hkle, hk⟩, huniq⟩ :=
    existsUnique_passing w h.1 ⟨h.1, meetsSlot_slot w h⟩
  have hke : k = offset w e := by
    refine le_antisymm hkle (Nat.le_of_not_lt fun hlt => not_meetsSlot_of_lt w e hk0 hlt ?_)
    rw [hk, hm]
    exact meetsSlot_slot w h
  refine ⟨e, end_ext w (by rw [target_fst, ← hke, hk]) hout.symm
    (by rw [slot_target, hm]), fun e' he' => huniq e' ⟨?_, offset w e', one_le_offset w e', le_rfl, ?_⟩⟩
  · rw [← slot_target, he']
  · rw [← target_fst, he']

/-- The last ends of two edges differ. -/
theorem target_injective : Function.Injective (target w) := fun e _ h =>
  (existsUnique_target_eq w (target w e) rfl).unique rfl h.symm

end QuantumHyperbolic.BraidComplex

end
