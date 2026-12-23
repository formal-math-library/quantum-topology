/-
The edges of a closed braid diagram at the level of the start of the word.
-/
import Canon.Braid.Geometric
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Edges
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The edges of a closed braid diagram along the word

An edge that does not pass the level `0` ends at the next crossing of the word on its slot; one
that passes it starts at the last and ends at the first crossing on its slot. Every end is the
first or the last end of exactly one edge.
When the permutation of the strands is one cycle every slot has a crossing, and exactly one edge
is cut: the one that passes the level `0` in the slot `0`.

## Main results

* `QuantumHyperbolic.BraidComplex.endEquiv`: the ends are the first and the last ends of edges.
* `QuantumHyperbolic.BraidComplex.exists_slot_eq`: every slot has a crossing.
* `QuantumHyperbolic.BraidComplex.existsUnique_isCut`: one edge is cut.
-/

noncomputable section

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The offset of an edge is positive and meets its slot. -/
theorem offset_spec (e : Edge w) : 0 < offset w e ∧
    (gen w (target w e).1 = slot w (source w e) ∨
      gen w (target w e).1 + 1 = slot w (source w e)) :=
  Nat.find_spec (exists_offset w e)

/-- The first crossing later in the word on the slot of an edge ends it. -/
theorem offset_le_sub {e : Edge w} {h : End w} (hs : slot w h = slot w (source w e))
    (hlt : e.1.val < h.1.val) : e.1.val + offset w e ≤ h.1.val := by
  have : offset w e ≤ h.1.val - e.1.val := by
    refine Nat.find_le ⟨by omega, ?_⟩
    have : (e.1.val + (h.1.val - e.1.val)) % w.length = h.1.val := by
      rw [Nat.add_sub_cancel' hlt.le, Nat.mod_eq_of_lt h.1.isLt]
    simp only [this, Fin.eta]
    rw [← hs]
    cases hb : h.2.2 <;> simp [slot, hb]
  omega

/-- A crossing on the slot of an edge ends it within a turn. -/
theorem offset_le_add {e : Edge w} {h : End w} (hs : slot w h = slot w (source w e)) :
    e.1.val + offset w e ≤ h.1.val + w.length := by
  have := e.1.isLt
  have : offset w e ≤ h.1.val + w.length - e.1.val := by
    refine Nat.find_le ⟨by omega, ?_⟩
    have : (e.1.val + (h.1.val + w.length - e.1.val)) % w.length = h.1.val := by
      rw [Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt h.1.isLt]
    simp only [this, Fin.eta]
    rw [← hs]
    cases hb : h.2.2 <;> simp [slot, hb]
  omega

/-- The crossing at the end of an edge. -/
theorem target_val (e : Edge w) :
    (target w e).1.val + (if wraps w e then w.length else 0) = e.1.val + offset w e := by
  have h := offset_le_add (h := source w e) (e := e) rfl
  have := e.1.isLt
  change (e.1.val + offset w e) % w.length + _ = _
  by_cases hl : w.length ≤ e.1.val + offset w e
  · rw [if_pos (by simpa [wraps] using hl), Nat.mod_eq_sub_mod hl,
      Nat.mod_eq_of_lt (by simp [source] at h; omega), Nat.sub_add_cancel hl]
  · rw [if_neg (by simpa [wraps] using hl), Nat.mod_eq_of_lt (by omega), add_zero]

/-- An edge that does not pass the level `0` ends later in the word. -/
theorem lt_target_of_not_wraps {e : Edge w} (he : wraps w e = false) :
    e.1.val < (target w e).1.val := by
  have := target_val e
  have := (offset_spec e).1
  simp only [he, Bool.false_eq_true, if_false] at *
  omega

/-- An edge passes the level `0` when no later crossing is on its slot. -/
theorem wraps_iff {e : Edge w} :
    wraps w e = true ↔ ∀ h : End w, slot w h = slot w (source w e) → h.1.val ≤ e.1.val := by
  refine ⟨fun he h hs => ?_, fun H => ?_⟩
  · by_contra hlt
    have := offset_le_sub hs (not_le.1 hlt)
    have := h.1.isLt
    simp only [wraps, decide_eq_true_eq] at he
    omega
  · by_contra he
    have := lt_target_of_not_wraps (e := e) (by simpa using he)
    exact absurd (H _ (slot_target w e)) (by omega)

/-- An edge that passes the level `0` ends at the first crossing on its slot. -/
theorem target_le_of_wraps {e : Edge w} (he : wraps w e = true) {h : End w}
    (hs : slot w h = slot w (source w e)) : (target w e).1.val ≤ h.1.val := by
  have := offset_le_add hs
  have := target_val e
  simp only [he, if_true] at *
  omega

/-- The ends are the first ends and the last ends of the edges. -/
def endEquiv : Edge w ⊕ Edge w ≃ End w :=
  Equiv.ofBijective (Sum.elim (source w) (target w)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨Function.Injective.sumElim (fun e e' h => ?_) (target_injective w) fun e e' h => ?_, ?_⟩
    · simpa [source, Prod.ext_iff] using h
    · exact absurd (congrArg (fun x : End w => x.2.1) h) (by simp [source, target])
    · simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      ring

/-- A slot without a crossing is fixed by the permutation of the strands. -/
theorem strandPerm_apply_of_forall_ne {u : List (Fin (n - 1) × Bool)} {s : Fin n}
    (h : ∀ x ∈ u, x.1.val ≠ s.val ∧ x.1.val + 1 ≠ s.val) : Braid.strandPerm u s = s := by
  induction u with
  | nil => simp [Braid.strandPerm_nil]
  | cons x u ih =>
    obtain ⟨h1, h2⟩ := h x (by simp)
    have h' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [Braid.strandPerm_cons]
    simp only [Equiv.Perm.mul_apply, Braid.BraidGroup.adjSwap]
    rw [Equiv.swap_apply_of_ne_of_ne] <;>
      first | exact h' | (intro e; have := congrArg Fin.val e; simp at this; omega)

/-- Every slot of a braid whose closure is a knot has a crossing. -/
theorem exists_slot_eq (hn : 2 ≤ n) (hw : (Braid.strandPerm w).IsCycleOn Set.univ) {s : ℕ}
    (hs : s < n) : ∃ h : End w, slot w h = s := by
  by_contra hne
  push Not at hne
  have hfix : Braid.strandPerm w ⟨s, hs⟩ = ⟨s, hs⟩ :=
    strandPerm_apply_of_forall_ne fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
      exact ⟨by simpa [slot, gen] using hne (i, false, false),
        by simpa [slot, gen] using hne (i, false, true)⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ ⟨s, hs⟩ :=
    Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) _
  have hsame : (Braid.strandPerm w).SameCycle ⟨s, hs⟩ y := hw.2 (Set.mem_univ _) (Set.mem_univ y)
  exact hy (hsame.eq_of_left hfix).symm

/-- Without the generator `k` a word keeps the strands up to `k` among themselves. -/
theorem strandPerm_le_iff {u : List (Fin (n - 1) × Bool)} {k : ℕ} (h : ∀ x ∈ u, x.1.val ≠ k)
    (s : Fin n) : (Braid.strandPerm u s).val ≤ k ↔ s.val ≤ k := by
  induction u generalizing s with
  | nil => simp [Braid.strandPerm_nil]
  | cons x u ih =>
    have hx := h x (by simp)
    rw [Braid.strandPerm_cons]
    simp only [Equiv.Perm.mul_apply, Braid.BraidGroup.adjSwap]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy), Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp [Fin.ext_iff] at * <;> omega

/-- Neighbouring slots of a braid whose closure is a knot share a crossing. -/
theorem exists_gen_eq (hw : (Braid.strandPerm w).IsCycleOn Set.univ) {k : ℕ} (hk : k + 1 < n) :
    ∃ c, gen w c = k := by
  by_contra hne
  push Not at hne
  have hinv : ∀ s : Fin n, (Braid.strandPerm w s).val ≤ k ↔ s.val ≤ k :=
    strandPerm_le_iff fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
      exact hne i
  obtain ⟨i, hi⟩ := (hw.2 (Set.mem_univ (⟨0, by omega⟩ : Fin n))
    (Set.mem_univ (⟨k + 1, hk⟩ : Fin n))).exists_nat_pow_eq
  have hpow : ∀ i : ℕ, ((Braid.strandPerm w ^ i) ⟨0, by omega⟩).val ≤ k := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rwa [pow_succ', Equiv.Perm.mul_apply, hinv]
  have := hpow i
  rw [hi] at this
  simp at this

/-- Exactly one edge is cut. -/
theorem existsUnique_isCut (h0 : ∃ h : End w, slot w h = 0) :
    ∃! e : Edge w, isCut w e = true := by
  obtain ⟨h, hh⟩ := h0
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun c : Fin w.length => gen w c = 0) Fin.val
    ⟨h.1, by simp only [slot] at hh; simp; omega⟩
  rw [Finset.mem_filter] at hc
  have hcut : isCut w (c, false) = true := by
    have hw : wraps w (c, false) = true := wraps_iff.2 fun h' hs => by
      simp [slot, source, hc.2] at hs
      exact hmax h'.1 (by simp; omega)
    simp [isCut, hw, slot, source, hc.2]
  refine ⟨(c, false), hcut, fun e he => ?_⟩
  simp only [isCut, Bool.and_eq_true, beq_iff_eq] at he hcut
  exact edge_ext w (Fin.ext (le_antisymm (wraps_iff.1 hcut.1 _ (he.2.trans hcut.2.symm))
    (wraps_iff.1 he.1 _ (hcut.2.trans he.2.symm)))) (he.2.trans hcut.2.symm)

end QuantumHyperbolic.BraidComplex

end
