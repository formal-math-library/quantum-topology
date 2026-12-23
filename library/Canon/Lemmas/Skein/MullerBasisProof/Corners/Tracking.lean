/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve.Innermost

/-!
# The pieces of a normal system in a chain of corners

Let the pieces of a cut closed curve of a normal system be paired as the numbers of points on
the sides force it, and let these numbers come from corner numbers `x`.  A piece which starts
from the point of rank `r` of a side cuts off the corner at which the side starts exactly when
`r` is less than the corner number there, and then it leaves by the point of rank `r` from the
other end of the next side, so that the following piece starts again with rank `r`.  So along a
chain of glued corners `(g i, l i)`, `i < n`, the curve cuts off all the corners if and only if
`r < x (g i) (l i)` for all of them.

## Main statements

* `Surface.IsForcedPair.of_rank_lt`, `Surface.IsForcedPair.rank_lt_of_eq_add_two`: one triangle.
* `Surface.IdealTriangulation.IsCutStructure.corner_run`: the run along the chain.
* `Surface.IdealTriangulation.IsCutStructure.rank_lt_of_corner_run`: the converse.
-/

open Set

namespace Surface

variable {N x : Fin 3 → ℕ} {k l : Fin 3} {r r' : ℕ}

/-- The point of rank `r < x k` of the side `k` is joined to the point of the side `k + 2` which
has rank `r` from the other end. -/
theorem IsForcedPair.of_rank_lt (h : IsForcedPair N k r l r')
    (hN : ∀ i, N i = x i + x (i + 1)) (hr : r < x k) :
    l = k + 2 ∧ r' + r + 1 = N (k + 2) := by
  have h3 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have h2 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  rcases h with ⟨-, -, h'⟩ | ⟨h₁, h₂, -⟩
  · rw [hN, hN, hN, h3, h2] at h'
    omega
  · exact ⟨h₁, h₂⟩

/-- An arc from the side `k` to the side `k + 2` starts with a rank less than the corner number
at `k`. -/
theorem IsForcedPair.rank_lt_of_eq_add_two (h : IsForcedPair N k r l r')
    (hN : ∀ i, N i = x i + x (i + 1)) (hl : l = k + 2) : r < x k := by
  have h3 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have h2 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  rcases h with ⟨h₁, -, -⟩ | ⟨-, -, h'⟩
  · subst hl
    exact absurd h₁ (by fin_cases k <;> decide)
  · rw [hN, hN, hN, h3, h2] at h'
    omega

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {C : Set S} {δ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ} {x : F → Fin 3 → ℕ} {n : ℕ} {g : ℕ → F} {l : ℕ → Fin 3}

/-- **A run along a chain of corners.**  If the piece `0` starts on the side `l 0` of the face
`g 0` at the point of rank `r`, less than all the corner numbers of the chain, then the piece
`i` cuts off the corner `(g i, l i)`, with rank `r` from the vertex at both ends. -/
theorem IsCutStructure.corner_run (h : lam.IsCutStructure δ m t f a b y) (hC : range δ ⊆ C)
    (hfin : ∀ f k, (lam.sideParams C f k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hN : ∀ f k, (lam.sideParams C f k).ncard = x f k + x f (k + 1))
    (hside : ∀ i, i + 1 < n → lam.side (g i) (l i + 2) = lam.side (g (i + 1)) (l (i + 1)) ∧
      (g i, l i + 2) ≠ (g (i + 1), l (i + 1)))
    (h0 : (f 0, a 0) = (g 0, l 0)) {r : ℕ}
    (hr : lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) = r)
    (hx : ∀ i < n, r < x (g i) (l i)) (i : ℕ) (hi : i < n) :
    (f i, a i) = (g i, l i) ∧ lam.sideRank C (f i) (a i) (y i (t i) (a i + 1)) = r ∧
      b i = a i + 2 ∧
      lam.sideRank C (f i) (b i) (y i (t ((i : ℤ) + 1)) (b i + 1)) + r + 1 =
        (lam.sideParams C (f i) (b i)).ncard := by
  -- the last two statements follow from the first two
  have key : ∀ j : ℕ, j < n → (f j, a j) = (g j, l j) →
      lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)) = r → b j = a j + 2 ∧
      lam.sideRank C (f j) (b j) (y j (t ((j : ℤ) + 1)) (b j + 1)) + r + 1 =
        (lam.sideParams C (f j) (b j)).ncard := by
    intro j hj hc hrank
    obtain ⟨ef, ea⟩ := Prod.mk.inj hc
    have hFj := hF j
    rw [hrank] at hFj
    obtain ⟨e1, e2⟩ := hFj.of_rank_lt (hN (f j)) (by rw [ef, ea]; exact hx j hj)
    refine ⟨e1, ?_⟩
    rw [show (lam.sideParams C (f j) (b j)).ncard = (lam.sideParams C (f j) (a j + 2)).ncard
      from by rw [e1]]
    exact e2
  induction i with
  | zero => exact ⟨by simpa using h0, by simpa using hr, key 0 hi (by simpa using h0)
      (by simpa using hr)⟩
  | succ i ih =>
    obtain ⟨e1, -, e3, e4⟩ := ih (Nat.lt_of_succ_lt hi)
    obtain ⟨ef, ea⟩ := Prod.mk.inj e1
    obtain ⟨hse, hne⟩ := hside i hi
    have hnext : (f ((i : ℤ) + 1), a ((i : ℤ) + 1)) = (g (i + 1), l (i + 1)) := by
      rw [← ea, ← ef, ← e3] at hse hne
      rcases lam.sideLeTwo (g (i + 1), l (i + 1)) (f i, b i) (f ((i : ℤ) + 1), a ((i : ℤ) + 1))
          hse.symm (h.side_eq i) with e | e | e
      · exact absurd e.symm hne
      · exact absurd e (h.side_ne i)
      · exact e.symm
    have hrank : lam.sideRank C (f ((i : ℤ) + 1)) (a ((i : ℤ) + 1))
        (y ((i : ℤ) + 1) (t ((i : ℤ) + 1)) (a ((i : ℤ) + 1) + 1)) = r := by
      have h1 := h.sideRank_start_succ hC hfin i
      omega
    have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
    have k := key (i + 1) hi (by rw [hcast]; exact hnext) (by rw [hcast]; exact hrank)
    rw [hcast] at k ⊢
    exact ⟨hnext, hrank, k⟩

/-- **The converse.**  If the pieces `i < n` cut off the corners at which they start, with one
rank `r` from the vertex at the first start, then `r` is less than their corner numbers. -/
theorem IsCutStructure.rank_lt_of_corner_run (h : lam.IsCutStructure δ m t f a b y)
    (hC : range δ ⊆ C) (hfin : ∀ f k, (lam.sideParams C f k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hN : ∀ f k, (lam.sideParams C f k).ncard = x f k + x f (k + 1))
    (hb : ∀ i < n, b (i : ℤ) = a i + 2) {r : ℕ}
    (hr : lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) = r) (i : ℕ) (hi : i < n) :
    lam.sideRank C (f i) (a i) (y i (t i) (a i + 1)) = r ∧ r < x (f i) (a i) := by
  have hrank : ∀ j : ℕ, j < n → lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)) = r := by
    intro j hj
    induction j with
    | zero => simpa using hr
    | succ j ih =>
      have hFj := hF j
      rw [ih (Nat.lt_of_succ_lt hj)] at hFj
      obtain ⟨-, e2⟩ := hFj.of_rank_lt (hN (f j))
        (hFj.rank_lt_of_eq_add_two (hN (f j)) (hb j (Nat.lt_of_succ_lt hj)))
      rw [← hb j (Nat.lt_of_succ_lt hj)] at e2
      have h1 := h.sideRank_start_succ hC hfin j
      push_cast
      omega
  have hFi := hF i
  rw [hrank i hi] at hFi
  exact ⟨hrank i hi, hFi.rank_lt_of_eq_add_two (hN (f i)) (hb i hi)⟩

end IdealTriangulation

end Surface
