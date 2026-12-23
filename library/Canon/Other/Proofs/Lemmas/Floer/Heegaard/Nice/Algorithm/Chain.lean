import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Faces

/-!
# Chains of squares

A path that enters a face through an alpha edge and, while the face is an unmarked square far
enough from the marked faces, leaves it through the opposite edge. Such a path ends, passes no
square twice and can be walked backwards.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap}

/-- Across an alpha edge and on to the following one of the face that is entered. -/
def next (M : SquareMap) (x : M.Dart) : M.Dart := M.sB (M.fA x)

/-- An unmarked square at distance at least `d`. -/
def IsPassable (M : SquareMap) (d : ℕ) (x : M.Dart) : Prop :=
  ¬ M.marked x ∧ M.half x = 2 ∧ d ≤ M.dist x

/-- The path from `p` crosses `n` passable faces and then meets one that is not. -/
structure IsChain (M : SquareMap) (d : ℕ) (p : M.Dart) (n : ℕ) : Prop where
  passable : ∀ m < n, M.IsPassable d (M.fA (M.next^[m] p))
  stop : ¬ M.IsPassable d (M.fA (M.next^[n] p))

theorem next_injective : Injective M.next := M.sB_injective.comp M.fA_injective

theorem SameFace.isPassable_iff {x y : M.Dart} (h : M.SameFace x y) {d : ℕ} :
    M.IsPassable d x ↔ M.IsPassable d y := by
  simp [IsPassable, h.marked_iff, h.half_eq, h.dist_eq]

@[simp] theorem parity_next_iterate (m : ℕ) (x : M.Dart) :
    M.parity (M.next^[m] x) = M.parity x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', next, M.parity_sB, M.parity_fA, ih, Bool.not_not]

theorem sameFace_next (x : M.Dart) : M.SameFace (M.fA x) (M.next x) := sameFace_sB _

variable {d : ℕ} {p : M.Dart} {n : ℕ}

theorem exists_isChain (hp : ¬ M.IsPassable d p) : ∃ n, M.IsChain d p n := by
  classical
  have h : ∃ m, ¬ M.IsPassable d (M.fA (M.next^[m] p)) := by
    by_contra hall
    push Not at hall
    obtain ⟨k, hk, hk'⟩ := mem_periodicPts.1 (next_injective.mem_periodicPts p)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm := (sameFace_next _).isPassable_iff.1 (hall m)
    rw [← iterate_succ_apply' M.next, Nat.succ_eq_add_one, hk'] at hm
    exact hp hm
  exact ⟨Nat.find h, fun m hm => not_not.1 (Nat.find_min h hm), Nat.find_spec h⟩

theorem IsChain.unique (h : M.IsChain d p n) {n' : ℕ} (h' : M.IsChain d p n') : n = n' := by
  rcases lt_trichotomy n n' with hlt | he | hlt
  exacts [absurd (h'.passable _ hlt) h.stop, he, absurd (h.passable _ hlt) h'.stop]

theorem IsChain.passable_succ (h : M.IsChain d p n) {m : ℕ} (hm : m < n) :
    M.IsPassable d (M.next^[m + 1] p) := by
  rw [iterate_succ_apply']
  exact (sameFace_next _).isPassable_iff.1 (h.passable m hm)

theorem IsChain.next_reverse (h : M.IsChain d p n) {m : ℕ} (hm : m < n) :
    M.next (M.fA (M.sA (M.next^[m + 1] p))) = M.fA (M.sA (M.next^[m] p)) := by
  rw [iterate_succ_apply', next, next, M.fA_fA, sA_sB_comm (h.passable m hm).2.1, M.sB_sB,
    M.sA_fA]

theorem IsChain.ne_reverse (h : M.IsChain d p n) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    M.next^[a] p ≠ M.fA (M.sA (M.next^[b] p)) := by
  suffices key : ∀ k a, a + k ≤ n → M.next^[a + k] p ≠ M.fA (M.sA (M.next^[a] p)) by
    rcases le_total b a with hba | hab
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
      exact key k b ha
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact fun e => key k a hb (by rw [e, M.sA_fA, M.fA_fA, M.sA_sA])
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact fun a _ e => M.sA_ne_fA _ (by simpa using (congrArg M.fA e).symm)
  | one =>
    intro a ha e
    rw [iterate_succ_apply', next, ← M.sA_fA] at e
    exact sA_ne_sB_of_half (h.passable a (by omega)).2.1.ge e.symm
  | more k ih _ =>
    intro a ha e
    rw [← h.next_reverse (m := a) (by omega), show a + (k + 2) = (a + 1 + k) + 1 by omega,
      iterate_succ_apply' M.next (a + 1 + k)] at e
    exact ih (a + 1) (by omega) (next_injective e)

theorem IsChain.not_sameFace (h : M.IsChain d p n) (hp : ¬ M.IsPassable d p) {i j : ℕ}
    (hij : i < j) (hj : j ≤ n) : ¬ M.SameFace (M.next^[i] p) (M.next^[j] p) := by
  intro hs
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rcases i with - | i
  · exact hp (hs.isPassable_iff.2 (h.passable_succ (by omega)))
  have hi : i < n := by omega
  obtain ⟨k, hk, e | e⟩ := sameFace_iff_exists.1 hs
  swap
  · simpa using congrArg M.parity e
  rw [(h.passable_succ hi).2.1] at hk
  interval_cases k
  · rw [iterate_zero_apply, show j + 1 = (i + 1) + ((j - (i + 1)) + 1) by omega,
      iterate_add_apply] at e
    have e' := next_injective.iterate (i + 1) e
    exact hp (e' ▸ h.passable_succ (by omega))
  · rw [iterate_one, rot, iterate_succ_apply' M.next i, next,
      sA_sB_comm (h.passable i hi).2.1, M.sB_sB, M.sA_fA] at e
    exact h.ne_reverse hj (by omega) e

theorem IsChain.next_iterate_reverse (h : M.IsChain d p n) {m : ℕ} (hm : m ≤ n) :
    M.next^[m] (M.fA (M.sA (M.next^[n] p))) = M.fA (M.sA (M.next^[n - m] p)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', ih (by omega), show n - m = (n - (m + 1)) + 1 by omega,
      h.next_reverse (by omega)]

/-- The path back. -/
theorem IsChain.reverse (h : M.IsChain d p n) (hp : ¬ M.IsPassable d p) :
    M.IsChain d (M.fA (M.sA (M.next^[n] p))) n where
  passable m hm := by
    rw [h.next_iterate_reverse hm.le, M.fA_fA, show n - m = (n - m - 1) + 1 by omega]
    exact (sameFace_sA _).isPassable_iff.1 (h.passable_succ (by omega))
  stop := by
    rw [h.next_iterate_reverse le_rfl, M.fA_fA, Nat.sub_self, iterate_zero_apply]
    exact mt (sameFace_sA _).isPassable_iff.2 hp

/-- A colouring that changes only at `z` is constant along a path that starts off `z`. -/
theorem IsChain.col_eq (h : M.IsChain d p n) {z : Set M.Dart}
    (hfA : ∀ x, M.fA x ∈ z ↔ x ∈ z) (hz : ∀ x, M.IsPassable d x → x ∈ z → M.sB x ∈ z)
    {col : M.Dart → Bool} (hB : ∀ x, col (M.sB x) = col x) (hA : ∀ x, col (M.fA x) = col x)
    (hp : p ∉ z) : col (M.fA (M.next^[n] p)) = col p := by
  suffices key : ∀ m ≤ n, M.next^[m] p ∉ z ∧ col (M.next^[m] p) = col p from
    (hA _).trans (key n le_rfl).2
  intro m hm
  induction m with
  | zero => exact ⟨hp, rfl⟩
  | succ m ih =>
    obtain ⟨hn, he⟩ := ih (by omega)
    refine ⟨fun hc => hn ((hfA _).1 ?_), by rw [iterate_succ_apply', next, hB, hA, he]⟩
    have := hz _ (h.passable_succ (m := m) (by omega)) hc
    rwa [iterate_succ_apply', next, M.sB_sB] at this

end Canon.Floer.Heegaard.SquareMap

end
