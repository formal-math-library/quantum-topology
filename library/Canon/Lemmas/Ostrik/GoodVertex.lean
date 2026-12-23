/-
The vertices of the diagrams whose walk meets only trivial twists.
-/
import Canon.Lemmas.Ostrik.LeafWalk
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The vertices with trivial twist

A vertex `v` of a graph is twist free at level `k` if every step `n ≤ k` at which its walk returns
has `4 (k + 2) ∣ n (n + 2)`. Up to an automorphism the diagrams `A`, `D` with even index, `E₆` and
`E₈` have exactly one such vertex, and `D` with odd index and `E₇` have none.

* `SmallNormGraph.IsWalk.relabel`: walks are carried along bijections of the vertices.
* `SmallNormGraph.twistFree_path`, `twistFree_fork`, `twistFree_eSix`, `not_twistFree_eSeven`,
  `twistFree_eEight`: the classification.
-/

namespace SmallNormGraph

variable {I J : Type*} [Fintype I] [Fintype J] {k : ℕ}

/-- The walk from `v` returns only at steps with trivial twist. -/
def TwistFree (k : ℕ) (N : ℕ → I → ℕ) (v : I) : Prop :=
  ∀ n ≤ k, N n v ≠ 0 → 4 * (k + 2) ∣ n * (n + 2)

/-- A walk is carried along a bijection of the vertices that keeps the adjacency numbers. -/
theorem IsWalk.relabel {B : I → I → ℕ} {B' : J → J → ℕ} {v : I} {N : ℕ → I → ℕ}
    (h : IsWalk B v k N) (e : J ≃ I) (he : ∀ a b, B (e a) (e b) = B' a b) :
    IsWalk B' (e.symm v) k (fun n j => N n (e j)) where
  zero_self := by rw [e.apply_symm_apply]; exact h.zero_self
  zero_ne j hj := h.zero_ne _ fun E => hj (by rw [← E, e.symm_apply_apply])
  one j := by rw [h.one, ← he, e.apply_symm_apply]
  step n j hn := by
    rw [h.step n (e j) hn, ← e.sum_comp]
    simp only [he]

/-- A vertex with two neighbours is not twist free. -/
theorem IsWalk.not_twistFree_of_two {B : I → I → ℕ} {v a b : I} {N : ℕ → I → ℕ}
    (h : IsWalk B v k N) (hk : 2 ≤ k) (hB : ∀ x y, B x y = B y x) (hab : a ≠ b)
    (ha : B v a ≠ 0) (hb : B v b ≠ 0) : ¬TwistFree k N v := by
  classical
  intro ht
  refine not_dvd_two (k := k) (by omega) (ht 2 hk (h.two_ne_zero hk hB ?_))
  calc 2 ≤ B v a + B v b := by omega
    _ = ∑ i ∈ ({a, b} : Finset I), B v i := (Finset.sum_pair hab).symm
    _ ≤ ∑ i, B v i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- On a path with `k + 1` vertices only the two ends are twist free. -/
theorem twistFree_path {v : Fin (k + 1)} {N : ℕ → Fin (k + 1) → ℕ}
    (h : IsWalk (onFin pathAdj (k + 1)) v k N) (ht : TwistFree k N v) :
    (v : ℕ) = 0 ∨ (v : ℕ) = k := by
  by_contra hv
  refine h.not_twistFree_of_two (a := ⟨(v : ℕ) - 1, by omega⟩) (b := ⟨(v : ℕ) + 1, by omega⟩)
    (by omega) (fun x y => by simp only [onFin, pathAdj]; split_ifs <;> omega)
    (fun e => by simp only [Fin.ext_iff] at e; omega) ?_ ?_ ht
  all_goals dsimp only [onFin, pathAdj]; split_ifs <;> omega

/-- The first end of a path is twist free, and its walk returns only at step `0`. -/
theorem twistFree_path_zero {N : ℕ → Fin (k + 1) → ℕ}
    (h : IsWalk (onFin pathAdj (k + 1)) 0 k N) : TwistFree k N 0 := by
  intro n hn hne
  rw [(path_end_support h n hn).1.1 hne]
  simp

/-- The reversal of a path keeps the adjacency numbers. -/
theorem path_rev (k : ℕ) (a b : Fin (k + 1)) :
    onFin pathAdj (k + 1) a.rev b.rev = onFin pathAdj (k + 1) a b := by
  simp only [onFin, pathAdj, Fin.val_rev]
  split_ifs <;> omega

/-- The fork with `m` vertices has a twist free vertex only for even `m`; it is then the long end,
up to the symmetry of the fork with four vertices. -/
theorem twistFree_fork {m : ℕ} (hm : 4 ≤ m) {v : Fin m} {N : ℕ → Fin m → ℕ}
    (h : IsWalk (onFin forkAdj m) v (2 * m - 4) N) (ht : TwistFree (2 * m - 4) N v) :
    Even m ∧ ((v : ℕ) + 1 = m ∨ m = 4 ∧ (v : ℕ) ≤ 1) := by
  have hv' := v.isLt
  by_cases hend : (v : ℕ) + 1 = m
  · have h4 : 4 ∣ 2 * m - 4 := by
      have := ht _ le_rfl ((forkLong_support hm hend h _ le_rfl).1.2 (Or.inr rfl))
      exact (dvd_last_iff _).1 this
    exact ⟨Nat.even_iff.2 (by omega), Or.inl hend⟩
  by_cases hshort : (v : ℕ) ≤ 1
  · have h4 : m = 4 := by
      by_contra hne
      exact not_dvd_four (k := 2 * m - 4) (by omega)
        (ht 4 (by omega) (forkShort_four_ne_zero hm hshort h))
    exact ⟨by rw [h4]; decide, Or.inr ⟨h4, hshort⟩⟩
  exfalso
  have hsym : ∀ x y, onFin forkAdj m x y = onFin forkAdj m y x := fun x y => by
    simp only [onFin, forkAdj]; split_ifs <;> omega
  refine h.not_twistFree_of_two (a := ⟨(v : ℕ) - 1, by omega⟩) (b := ⟨(v : ℕ) + 1, by omega⟩)
    (by omega) hsym (fun e => by simp only [Fin.ext_iff] at e; omega) ?_ ?_ ht
  all_goals dsimp only [onFin, forkAdj]; split_ifs <;> omega

/-- The long end of a fork with evenly many vertices is twist free. -/
theorem twistFree_fork_end {m : ℕ} (hm : 4 ≤ m) (he : Even m) {v : Fin m}
    (hv : (v : ℕ) + 1 = m) {N : ℕ → Fin m → ℕ}
    (h : IsWalk (onFin forkAdj m) v (2 * m - 4) N) : TwistFree (2 * m - 4) N v := by
  intro n hn hne
  obtain ⟨r, hr⟩ := he
  rcases (forkLong_support hm hv h n hn).1.1 hne with rfl | rfl
  · simp
  · exact (dvd_last_iff _).2 (by omega)

/-- The long ends are the twist free vertices of `E₆`. -/
theorem twistFree_eSix {v : Fin 6} {N : ℕ → Fin 6 → ℕ}
    (h : IsWalk (onFin (twigAdj 2 5) 6) v 10 N) (ht : TwistFree 10 N v) : v = 0 ∨ v = 4 := by
  have two : ∀ a b, a ≠ b → onFin (twigAdj 2 5) 6 v a ≠ 0 → onFin (twigAdj 2 5) 6 v b ≠ 0 →
      False := fun a b hab ha hb =>
    h.not_twistFree_of_two (by omega) (by decide) hab ha hb ht
  fin_cases v
  · exact Or.inl rfl
  · exact (two 0 2 (by decide) (by decide) (by decide)).elim
  · exact (two 1 3 (by decide) (by decide) (by decide)).elim
  · exact (two 2 4 (by decide) (by decide) (by decide)).elim
  · exact Or.inr rfl
  · exact absurd (ht 4 (by omega) (eSixShort_ne_zero h)) (by decide)

/-- The end `0` of `E₆` is twist free. -/
theorem twistFree_eSix_end {N : ℕ → Fin 6 → ℕ} (h : IsWalk (onFin (twigAdj 2 5) 6) 0 10 N) :
    TwistFree 10 N 0 := by
  intro n hn hne
  rcases (eSixEnd_support h n hn).1.1 hne with rfl | rfl <;> decide

/-- The automorphism of `E₆`. -/
theorem eSix_swap : ∃ e : Fin 6 ≃ Fin 6, e 0 = 4 ∧ e 4 = 0 ∧
    ∀ a b, onFin (twigAdj 2 5) 6 (e a) (e b) = onFin (twigAdj 2 5) 6 a b :=
  ⟨⟨![4, 3, 2, 1, 0, 5], ![4, 3, 2, 1, 0, 5], by decide, by decide⟩, rfl, rfl, by decide⟩

/-- No vertex of `E₇` is twist free. -/
theorem not_twistFree_eSeven {v : Fin 7} {N : ℕ → Fin 7 → ℕ}
    (h : IsWalk (onFin (twigAdj 2 6) 7) v 16 N) : ¬TwistFree 16 N v := by
  intro ht
  have two : ∀ a b, a ≠ b → onFin (twigAdj 2 6) 7 v a ≠ 0 → onFin (twigAdj 2 6) 7 v b ≠ 0 →
      False := fun a b hab ha hb =>
    h.not_twistFree_of_two (by omega) (by decide) hab ha hb ht
  fin_cases v
  · exact absurd (ht 6 (by omega) (eSevenMiddle_ne_zero h)) (by decide)
  · exact two 0 2 (by decide) (by decide) (by decide)
  · exact two 1 3 (by decide) (by decide) (by decide)
  · exact two 2 4 (by decide) (by decide) (by decide)
  · exact two 3 5 (by decide) (by decide) (by decide)
  · exact absurd (ht 8 (by omega) (eSevenLong_ne_zero h)) (by decide)
  · exact absurd (ht 4 (by omega) (eSevenShort_ne_zero h)) (by decide)

/-- The long end is the twist free vertex of `E₈`. -/
theorem twistFree_eEight {v : Fin 8} {N : ℕ → Fin 8 → ℕ}
    (h : IsWalk (onFin (twigAdj 2 7) 8) v 28 N) (ht : TwistFree 28 N v) : v = 6 := by
  have two : ∀ a b, a ≠ b → onFin (twigAdj 2 7) 8 v a ≠ 0 → onFin (twigAdj 2 7) 8 v b ≠ 0 →
      False := fun a b hab ha hb =>
    h.not_twistFree_of_two (by omega) (by decide) hab ha hb ht
  fin_cases v
  · exact absurd (ht 6 (by omega) (eEightMiddle_ne_zero h)) (by decide)
  · exact (two 0 2 (by decide) (by decide) (by decide)).elim
  · exact (two 1 3 (by decide) (by decide) (by decide)).elim
  · exact (two 2 4 (by decide) (by decide) (by decide)).elim
  · exact (two 3 5 (by decide) (by decide) (by decide)).elim
  · exact (two 4 6 (by decide) (by decide) (by decide)).elim
  · rfl
  · exact absurd (ht 4 (by omega) (eEightShort_ne_zero h)) (by decide)

/-- The long end of `E₈` is twist free. -/
theorem twistFree_eEight_end {N : ℕ → Fin 8 → ℕ} (h : IsWalk (onFin (twigAdj 2 7) 8) 6 28 N) :
    TwistFree 28 N 6 := by
  intro n hn hne
  rcases (eEightLong_support h n hn).1.1 hne with rfl | rfl | rfl | rfl <;> decide

/-- An end of the fork with four vertices is carried to any other by an automorphism. -/
theorem forkFour_swap (v : Fin 4) (hv : v ≠ 2) : ∃ e : Fin 4 ≃ Fin 4, e 3 = v ∧
    ∀ a b, onFin forkAdj 4 (e a) (e b) = onFin forkAdj 4 a b := by
  refine ⟨Equiv.swap 3 v, Equiv.swap_apply_left 3 v, ?_⟩
  revert v
  decide

end SmallNormGraph
