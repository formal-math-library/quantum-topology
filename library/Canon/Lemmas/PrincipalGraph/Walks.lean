import Canon.PrincipalGraph.Pointed
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Matrix.Mul

/-!
# Counting walks in pointed graphs

The number of walks of length `n` from the base vertex to a vertex, in a pointed multigraph with
finitely many neighbours at each vertex. For a finite graph these are entries of powers of the
adjacency matrix.

## Main definitions

* `PointedGraph.walkCount G n v`: the number of walks of length `n` from the base to `v`.
-/

universe u v

namespace PointedGraph

variable {V : Type u} {W : Type v}

/-- The number of walks of length `n` from the base vertex to `v`, for a graph with finitely
many neighbours at each vertex. -/
noncomputable def walkCount (G : PointedGraph V) : ℕ → V → ℕ
  | 0 => fun v => Set.indicator {G.base} 1 v
  | n + 1 => fun v => ∑ᶠ w, G.walkCount n w * G.adj v w

variable (G : PointedGraph V)

/-- Walks of length zero: one at the base and none elsewhere. -/
theorem walkCount_zero (v : V) [Decidable (v = G.base)] :
    G.walkCount 0 v = if v = G.base then 1 else 0 := by
  split_ifs with h <;> simp [walkCount, h]

/-- There is one walk of length zero from the base to itself. -/
theorem walkCount_zero_base : G.walkCount 0 G.base = 1 := by
  simp [walkCount]

/-- A walk of length `n + 1` is a walk of length `n` followed by an edge. -/
theorem walkCount_succ (n : ℕ) (v : V) :
    G.walkCount (n + 1) v = ∑ᶠ w, G.walkCount n w * G.adj v w :=
  rfl

/-- Walks of length one are edges at the base. -/
theorem walkCount_one (v : V) : G.walkCount 1 v = G.adj v G.base := by
  rw [walkCount_succ, finsum_eq_single _ G.base fun w hw => by simp [walkCount, hw],
    walkCount_zero_base, one_mul]

/-- A walk of length `n + 1` over a finite set containing the neighbours of its end. -/
theorem walkCount_succ_eq_sum (n : ℕ) (v : V) (u : Finset V) (hu : ∀ w, G.adj v w ≠ 0 → w ∈ u) :
    G.walkCount (n + 1) v = ∑ w ∈ u, G.walkCount n w * G.adj v w := by
  rw [walkCount_succ]
  exact finsum_eq_sum_of_support_subset _ fun w hw => hu w (right_ne_zero_of_mul hw)

/-- In a graph whose edges join vertices of different colours, walks of length `n` from a vertex
coloured `true` end in vertices coloured by the parity of `n`. -/
theorem walkCount_eq_zero_of_colour (c : V → Bool) (hc : ∀ v w, c v = c w → G.adj v w = 0)
    (hbase : c G.base = true) : ∀ (n : ℕ) (v : V), c v = decide (Odd n) → G.walkCount n v = 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have hne : v ≠ G.base := fun h => by simp [h, hbase] at hv
    simp [walkCount, hne]
  | succ n ih =>
    intro v hv
    rw [walkCount_succ]
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rcases Bool.eq_or_eq_not (c w) (c v) with h | h
    · rw [hc v w h.symm, mul_zero]
    · rw [ih w ?_, zero_mul]
      rw [h, hv]
      by_cases ho : Odd n <;> simp [ho, Nat.odd_add_one]

/-- An isomorphism of pointed graphs keeps the numbers of walks. -/
theorem walkCount_congr (H : PointedGraph W) (e : V ≃ W) (hbase : e G.base = H.base)
    (hadj : ∀ v w, H.adj (e v) (e w) = G.adj v w) :
    ∀ (n : ℕ) (v : V), H.walkCount n (e v) = G.walkCount n v := by
  intro n
  induction n with
  | zero =>
    intro v
    classical
    rw [walkCount_zero, walkCount_zero, ← hbase]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  | succ n ih =>
    intro v
    rw [walkCount_succ, walkCount_succ, ← finsum_comp_equiv e]
    simp only [ih, hadj]

/-- For a finite graph the numbers of walks are entries of the powers of the adjacency
matrix. -/
theorem walkCount_eq_pow [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (v : V), G.walkCount n v = (Matrix.of G.adj ^ n) G.base v := by
  intro n
  induction n with
  | zero =>
    intro v
    rw [walkCount_zero, pow_zero, Matrix.one_apply]
    simp only [eq_comm]
  | succ n ih =>
    intro v
    rw [walkCount_succ, pow_succ, Matrix.mul_apply, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun w _ => by rw [ih, Matrix.of_apply, G.adj_comm]

end PointedGraph
