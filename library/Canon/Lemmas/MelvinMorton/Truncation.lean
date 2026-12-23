/-
Naturality, truncation and filtration of the Verma-type state sum.
-/
import Canon.Lemmas.MelvinMorton.StateSum
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Naturality and truncation of the state sum

The amplitudes commute with ring homomorphisms, and at `t = Q ^ N` the labels `≥ N` are never
reached from below, so the state sum of a word whose permutation is a single cycle is finite.

## Main results

* `MelvinMorton.map_normalisedStateSum`: naturality.
* `MelvinMorton.normalisedStateSum_eq_of_le`: truncation.
-/

namespace MelvinMorton

universe u v

variable {ι : Type u} [DecidableEq ι] {R : Type v} [CommRing R]

namespace Crossing

/-- The label at the left position after a positive crossing. -/
theorem move_left_of_pos (c : Crossing ι) (h : c.pos = true) (s : ι → ℕ) (n : ℕ) :
    c.move s n c.left = s c.right + n := by
  simp [move, h, Function.update_of_ne c.ne]

/-- The label at the right position after a positive crossing. -/
theorem move_right_of_pos (c : Crossing ι) (h : c.pos = true) (s : ι → ℕ) (n : ℕ) :
    c.move s n c.right = s c.left - n := by
  simp [move, h]

/-- The label at the left position after a negative crossing. -/
theorem move_left_of_neg (c : Crossing ι) (h : c.pos = false) (s : ι → ℕ) (n : ℕ) :
    c.move s n c.left = s c.right - n := by
  simp [move, h, Function.update_of_ne c.ne]

/-- The label at the right position after a negative crossing. -/
theorem move_right_of_neg (c : Crossing ι) (h : c.pos = false) (s : ι → ℕ) (n : ℕ) :
    c.move s n c.right = s c.left + n := by
  simp [move, h]

/-- A crossing does not change the labels away from its two positions. -/
theorem move_of_ne (c : Crossing ι) (s : ι → ℕ) (n : ℕ) {x : ι} (hl : x ≠ c.left)
    (hr : x ≠ c.right) : c.move s n x = s x := by
  unfold move
  split_ifs <;> simp [Function.update_of_ne hl, Function.update_of_ne hr]

/-- The transposition of a crossing sends its left position to its right position. -/
theorem swap_left (c : Crossing ι) : c.swap c.left = c.right := by
  simp [swap]

/-- The transposition of a crossing sends its right position to its left position. -/
theorem swap_right (c : Crossing ι) : c.swap c.right = c.left := by
  simp [swap]

/-- The transposition of a crossing fixes every other position. -/
theorem swap_of_ne (c : Crossing ι) {x : ι} (hl : x ≠ c.left) (hr : x ≠ c.right) :
    c.swap x = x := by
  simp [swap, Equiv.swap_apply_of_ne_of_ne hl hr]

/-- Along a strand a crossing that moves `n` units changes the label by at most `n`
(upper bound). -/
theorem move_swap_le (c : Crossing ι) (s : ι → ℕ) (n : ℕ) (x : ι) :
    c.move s n (c.swap x) ≤ s x + n := by
  by_cases hl : x = c.left
  · subst hl
    rw [swap_left]
    cases h : c.pos
    · rw [move_right_of_neg c h]
    · rw [move_right_of_pos c h]; omega
  · by_cases hr : x = c.right
    · subst hr
      rw [swap_right]
      cases h : c.pos
      · rw [move_left_of_neg c h]; omega
      · rw [move_left_of_pos c h]
    · rw [swap_of_ne c hl hr, move_of_ne c s n hl hr]; omega

omit [DecidableEq ι] in
/-- Weights commute with ring homomorphisms. -/
theorem map_weight {S : Type*} [CommRing S] (f : R →+* S) (t Q : Rˣ) (c : Crossing ι)
    (s : ι → ℕ) (n : ℕ) :
    f (c.weight t Q s n) =
      c.weight (Units.map (f : R →* S) t) (Units.map (f : R →* S) Q) s n := by
  unfold weight
  split_ifs <;> simp [map_gaussBinom, map_prod]

omit [DecidableEq ι] in
/-- At `t = Q ^ N` a positive crossing cannot bring a label `≥ N` of its left strand
below `N`. -/
theorem weight_eq_zero_of_pos (Q : Rˣ) (N : ℕ) (c : Crossing ι) (h : c.pos = true)
    (s : ι → ℕ) (n : ℕ) (h1 : N ≤ s c.left) (h2 : s c.left - n < N) :
    c.weight (Q ^ N) Q s n = 0 := by
  have hmem : s c.left - N ∈ Finset.range n := by
    rw [Finset.mem_range]; omega
  have hfac : (1 : R) - ((Q ^ N : Rˣ) : R) * ((Q⁻¹ : Rˣ) : R) ^ (s c.left - (s c.left - N)) = 0 := by
    have : s c.left - (s c.left - N) = N := by omega
    rw [this, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel]
    simp
  simp only [weight, h, if_true]
  rw [Finset.prod_eq_zero hmem hfac, mul_zero]

omit [DecidableEq ι] in
/-- At `t = Q ^ N` a negative crossing cannot bring a label `≥ N` of its right strand
below `N`. -/
theorem weight_eq_zero_of_neg (Q : Rˣ) (N : ℕ) (c : Crossing ι) (h : c.pos = false)
    (s : ι → ℕ) (n : ℕ) (h1 : N ≤ s c.right) (h2 : s c.right - n < N) :
    c.weight (Q ^ N) Q s n = 0 := by
  have hmem : s c.right - N ∈ Finset.range n := by
    rw [Finset.mem_range]; omega
  have hfac : (1 : R) - (((Q ^ N)⁻¹ : Rˣ) : R) * (Q : R) ^ (s c.right - (s c.right - N)) = 0 := by
    have : s c.right - (s c.right - N) = N := by omega
    rw [this, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel]
    simp
  simp only [weight, h, Bool.false_eq_true, if_false]
  rw [Finset.prod_eq_zero hmem hfac, mul_zero]

/-- At `t = Q ^ N`, if the weight of a crossing does not vanish, a label `≥ N` stays
`≥ N` along its strand. -/
theorem le_move_swap_of_weight_ne_zero (Q : Rˣ) (N : ℕ) (c : Crossing ι) (s : ι → ℕ) (n : ℕ)
    (hw : c.weight (Q ^ N) Q s n ≠ 0) (x : ι) (hx : N ≤ s x) :
    N ≤ c.move s n (c.swap x) := by
  by_cases hl : x = c.left
  · subst hl
    rw [swap_left]
    cases h : c.pos
    · rw [move_right_of_neg c h]; omega
    · rw [move_right_of_pos c h]
      by_contra hlt
      exact hw (weight_eq_zero_of_pos Q N c h s n hx (by omega))
  · by_cases hr : x = c.right
    · subst hr
      rw [swap_right]
      cases h : c.pos
      · rw [move_left_of_neg c h]
        by_contra hlt
        exact hw (weight_eq_zero_of_neg Q N c h s n hx (by omega))
      · rw [move_left_of_pos c h]; omega
    · rw [swap_of_ne c hl hr, move_of_ne c s n hl hr]; exact hx

end Crossing

variable [Fintype ι]

/-- Amplitudes commute with ring homomorphisms. -/
theorem map_amp {S : Type*} [CommRing S] (f : R →+* S) (t Q : Rˣ) (w : List (Crossing ι))
    (s s' : ι → ℕ) :
    f (amp t Q w s s') =
      amp (Units.map (f : R →* S) t) (Units.map (f : R →* S) Q) w s s' := by
  induction w generalizing s with
  | nil => simp only [amp_nil]; split_ifs <;> simp
  | cons c w ih => simp only [amp_cons, map_sum, map_mul, Crossing.map_weight, ih]

/-- Partial state sums commute with ring homomorphisms. -/
theorem map_stateSum {S : Type*} [CommRing S] (f : R →+* S) (t Q : Rˣ) (w : List (Crossing ι))
    (o : ι) (M : ℕ) :
    f (stateSum t Q w o M) =
      stateSum (Units.map (f : R →* S) t) (Units.map (f : R →* S) Q) w o M := by
  simp [stateSum, map_sum, map_amp]

/-- Normalised partial state sums commute with ring homomorphisms. -/
theorem map_normalisedStateSum {S : Type*} [CommRing S] (f : R →+* S) (t Q : Rˣ)
    (w : List (Crossing ι)) (o : ι) (M : ℕ) :
    f (normalisedStateSum t Q w o M) =
      normalisedStateSum (Units.map (f : R →* S) t) (Units.map (f : R →* S) Q) w o M := by
  have h : ∀ u : Rˣ, f (u : R) = ((Units.map (f : R →* S) u : Sˣ) : S) := fun u => rfl
  rw [normalisedStateSum, normalisedStateSum, map_mul, map_stateSum, h, map_zpow, map_mul,
    map_inv]

/-- At `t = Q ^ N`, if an amplitude does not vanish, every label `≥ N` below is carried by
the permutation of the word to a label `≥ N` above. -/
theorem le_of_amp_ne_zero (Q : Rˣ) (N : ℕ) (w : List (Crossing ι)) (s s' : ι → ℕ)
    (h : amp (Q ^ N) Q w s s' ≠ 0) (x : ι) (hx : N ≤ s x) : N ≤ s' (wordPerm w x) := by
  induction w generalizing s x with
  | nil =>
    simp only [amp_nil] at h
    split_ifs at h with hs
    · subst hs; simpa [wordPerm] using hx
    · exact absurd rfl h
  | cons c w ih =>
    simp only [amp_cons] at h
    obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : c.weight (Q ^ N) Q s n ≠ 0 := left_ne_zero_of_mul hn
    have h2 : amp (Q ^ N) Q w (c.move s n) s' ≠ 0 := right_ne_zero_of_mul hn
    have := ih (c.move s n) h2 (c.swap x)
      (Crossing.le_move_swap_of_weight_ne_zero Q N c s n h1 x hx)
    simpa [wordPerm] using this

/-- Truncation. At `t = Q ^ N`, for a word whose permutation is a single cycle through all
positions, a diagonal amplitude with a label `< N` somewhere vanishes unless all labels are
`< N`. -/
theorem amp_diag_eq_zero (Q : Rˣ) (N : ℕ) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (s : ι → ℕ) (o x : ι) (ho : s o < N)
    (hx : N ≤ s x) : amp (Q ^ N) Q w s s = 0 := by
  by_contra h
  have key : ∀ k : ℕ, N ≤ s ((wordPerm w ^ k) x) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have := le_of_amp_ne_zero Q N w s s h _ ih
      rwa [pow_succ', Equiv.Perm.mul_apply]
  obtain ⟨k, hk⟩ := (hw.2 (Set.mem_univ x) (Set.mem_univ o)).exists_nat_pow_eq
  have := key k
  rw [hk] at this
  omega

/-- At `t = Q ^ N` with `N ≥ 1`, for a word whose permutation is a single cycle through all
positions, the partial state sums over all boxes of size `M ≥ N - 1` agree. -/
theorem stateSum_eq_of_le (Q : Rˣ) (N : ℕ) (hN : 1 ≤ N) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (M : ℕ) (hM : N - 1 ≤ M) :
    stateSum (Q ^ N) Q w o M = stateSum (Q ^ N) Q w o (N - 1) := by
  unfold stateSum
  symm
  apply Finset.sum_subset
  · intro s hs
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs ⊢
    exact ⟨fun i => by have := hs.1 i; omega, hs.2⟩
  · intro s hs hs'
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs hs'
    have : ∃ x, N ≤ s x := by
      by_contra hcon
      simp only [not_exists, not_le] at hcon
      exact hs' ⟨fun i => by have := hcon i; omega, hs.2⟩
    obtain ⟨x, hx⟩ := this
    rw [amp_diag_eq_zero Q N w hw s o x (by omega) hx, mul_zero]

/-- The same for the normalised partial state sums. -/
theorem normalisedStateSum_eq_of_le (Q : Rˣ) (N : ℕ) (hN : 1 ≤ N) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (M : ℕ) (hM : N - 1 ≤ M) :
    normalisedStateSum (Q ^ N) Q w o M = normalisedStateSum (Q ^ N) Q w o (N - 1) := by
  rw [normalisedStateSum, normalisedStateSum, stateSum_eq_of_le Q N hN w hw o M hM]

end MelvinMorton
