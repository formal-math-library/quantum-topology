/-
Deleting crossings from a signed Gauss code, by first returns to the crossings that stay.
-/
import Canon.Lemmas.Virtual.Arrow.CodeComponents

/-!
# Deleted crossings of a signed Gauss code

When crossings are deleted from a signed Gauss code, the passage after a passage that stays is the
first one after it that stays, and the number of components is kept.  This describes the code that
is left.

## Main results

* `Reidemeister.exists_iterate_eq_skipList`: removing points from the cycles of a permutation.
* `Reidemeister.GaussCode.embeds_killList_iff`: deleting crossings.
-/

open Function Virtual.Arrow

namespace Reidemeister

/-- When the points of `l` are removed from the cycles of `σ`, each other point is sent to the next
point of its cycle outside `l`. -/
theorem exists_iterate_eq_skipList {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {l : List α}
    {p : α} (hp : p ∉ l) : skipList σ l p ∉ l ∧ ∃ k, 0 < k ∧ σ^[k] p = skipList σ l p ∧
      ∀ j, 0 < j → j < k → σ^[j] p ∈ l := by
  induction l generalizing p with
  | nil => exact ⟨List.not_mem_nil, 1, one_pos, rfl, fun j h h' => by omega⟩
  | cons q l ih =>
    obtain ⟨hpq, hpl⟩ := not_or.1 (List.mem_cons.not.1 hp)
    obtain ⟨h, k, hk, hk', hj⟩ := ih hpl
    by_cases hq : skipList σ l p = q
    · rw [hq] at h hk'
      obtain ⟨h₂, k₂, hk₂, hk₂', hj₂⟩ := ih h
      have hs : skipList σ (q :: l) p = skipList σ l q := skipPoint_apply_of_eq _ hq
      have hqq : skipList σ l q ≠ q := fun e =>
        hpq ((skipList σ l).injective (hq.trans e.symm))
      refine ⟨?_, k₂ + k, by omega, ?_, fun j h0 h1 => ?_⟩
      · rw [hs]
        exact List.mem_cons.not.2 (not_or.2 ⟨hqq, h₂⟩)
      · rw [iterate_add_apply, hk', hk₂', hs]
      · rcases lt_trichotomy j k with hjk | rfl | hjk
        · exact List.mem_cons_of_mem _ (hj j h0 hjk)
        · rw [hk']
          exact List.mem_cons_self
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hjk
          have hi := hj₂ (i + 1) (by omega) (by omega)
          rw [show k + i + 1 = i + 1 + k by omega, iterate_add_apply, hk']
          exact List.mem_cons_of_mem _ hi
    · have hs : skipList σ (q :: l) p = skipList σ l p := skipPoint_apply_of_ne _ hq hpq
      exact ⟨by rw [hs]; exact List.mem_cons.not.2 (not_or.2 ⟨hq, h⟩), k, hk, by rw [hk', hs],
        fun j h0 h1 => List.mem_cons_of_mem _ (hj j h0 h1)⟩

/-- The next point outside a set is told by the number of steps. -/
theorem eq_of_iterate {α : Type*} {σ : α → α} {s : α → Prop} {p q q' : α} {k k' : ℕ} (hk : 0 < k)
    (h : σ^[k] p = q) (hj : ∀ j, 0 < j → j < k → s (σ^[j] p)) (hk' : 0 < k') (h' : σ^[k'] p = q')
    (hj' : ∀ j, 0 < j → j < k' → s (σ^[j] p)) (hq : ¬ s q) (hq' : ¬ s q') : q = q' := by
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact absurd (h ▸ hj' k hk hlt) hq
  · exact h.symm.trans h'
  · exact absurd (h' ▸ hj k' hk' hlt) hq'

namespace GaussCode

variable {C C₀ : Type*} [Fintype C] [DecidableEq C] [Fintype C₀] [DecidableEq C₀]

/-- A code is what is left of another when the crossings of a list are deleted exactly when each
passage is followed by the next one that stays, the signs are kept and so is the number of
components. -/
theorem embeds_killList_iff {G : GaussCode C} {G₀ : GaussCode C₀} {cs : List C} (hcs : cs.Nodup)
    {f : C₀ → C} (hf : Injective f) (hrange : ∀ c, c ∈ cs ↔ ∀ b, f b ≠ c) :
    G₀.Embeds (G.killList cs) f ↔ (∀ b, G₀.sgn b = G.sgn (f b)) ∧
      (∀ p, ∃ k, 0 < k ∧ G.nxt^[k] (Prod.map f id p) = Prod.map f id (G₀.nxt p) ∧
        ∀ j, 0 < j → j < k → (G.nxt^[j] (Prod.map f id p)).1 ∈ cs) ∧
      componentCount G₀ = componentCount G := by
  have hout : ∀ p : C₀ × Bool, Prod.map f id p ∉ passagesOf cs := fun p h =>
    (hrange _).1 (mem_passagesOf.1 h) p.1 rfl
  have hmem : ∀ q : C × Bool, q ∈ passagesOf cs ↔ q.1 ∈ cs := fun q => mem_passagesOf
  constructor
  · intro h
    refine ⟨fun b => ?_, fun p => ?_, (componentCount_of_deletion h hcs hrange).symm⟩
    · rw [← h.2.2.1 b, killList_sgn]
    · obtain ⟨-, k, hk, hk', hj⟩ := exists_iterate_eq_skipList G.nxt (hout p)
      refine ⟨k, hk, ?_, fun j h0 h1 => (hmem _).1 (hj j h0 h1)⟩
      rw [hk', ← killList_nxt]
      exact h.2.1 p
  · rintro ⟨hs, hn, hc⟩
    have key : ∀ p, (G.killList cs).nxt (f p.1, p.2) = (f (G₀.nxt p).1, (G₀.nxt p).2) := by
      intro p
      obtain ⟨h, k, hk, hk', hj⟩ := exists_iterate_eq_skipList G.nxt (hout p)
      obtain ⟨l, hl, hl', hi⟩ := hn p
      rw [killList_nxt]
      exact eq_of_iterate (s := (· ∈ passagesOf cs)) hk hk' hj hl hl'
        (fun j h0 h1 => (hmem _).2 (hi j h0 h1)) h (hout _)
    have h : GaussCode.Embeds ⟨G₀.nxt, G₀.sgn, (G.killList cs).loops⟩ (G.killList cs) f :=
      ⟨hf, key, fun b => by rw [killList_sgn, hs], rfl⟩
    have hc' := componentCount_of_deletion h hcs hrange
    refine ⟨hf, key, fun b => by rw [killList_sgn, hs], ?_⟩
    rw [← hc] at hc'
    exact Nat.add_left_cancel hc'

end GaussCode

end Reidemeister
