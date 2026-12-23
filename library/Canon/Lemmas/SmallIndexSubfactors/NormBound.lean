import Canon.Lemmas.Subfactor.Gap.Level
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Norm exclusion for weighted graded graphs

A weighted graded graph with eigenvalue `d` carries positive weights that are an eigenvector for
`d`, so one step of a finite piece of it stretches no sum of squares by more than `d ^ 2`.
The same eigen equations bound the squares of the numbers of edges at a
vertex by `d ^ 2`, so a vertex has at most `d ^ 2` children.

## Main results

* `SmallIndexSubfactors.sum_sq_step_le`: the bound on a piece.
* `SmallIndexSubfactors.sum_sq_nearAdj_le`, `SmallIndexSubfactors.card_succ_level_le`: the bounds
  on multiplicities and on the number of children.
-/

noncomputable section

namespace SmallIndexSubfactors

open Subfactor.Gap Finset

variable {V ι : Type*} {G : WGraph V} {d : ℝ}

/-- The number of edges between two vertices whose depths differ by one, and `0` between other
vertices. -/
def nearAdj (G : WGraph V) (v w : V) : ℕ :=
  if G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1 then G.adj v w else 0

/-- Between vertices of consecutive depths `nearAdj` is the number of edges. -/
theorem nearAdj_of_succ {v w : V} (h : G.depth w = G.depth v + 1) :
    nearAdj G v w = G.adj v w :=
  if_pos (Or.inl h)

/-- `nearAdj` is symmetric in a weighted graded graph. -/
theorem nearAdj_comm (h : G.IsGraded d) (v w : V) : nearAdj G v w = nearAdj G w v := by
  by_cases hn : G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1
  · rw [nearAdj, nearAdj, if_pos hn, if_pos hn.symm, h.adj_comm]
  · rw [nearAdj, nearAdj, if_neg hn, if_neg fun h' => hn h'.symm]

/-- The vertices one level above or below a vertex form a finite set. -/
theorem exists_finset_near (h : G.IsGraded d) (v : V) : ∃ u : Finset V,
    ∀ w, G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1 → w ∈ u := by
  refine ⟨((h.finite_depth (G.depth v + 1)).union
    (h.finite_depth (G.depth v - 1))).toFinset, fun w hw => ?_⟩
  rw [Set.Finite.mem_toFinset]
  rcases hw with hw | hw
  · exact Or.inl hw
  · exact Or.inr (by change G.depth w = G.depth v - 1; omega)

/-- The eigenvector equation in terms of `nearAdj`, over any finite set that contains the
vertices of the two neighbouring depths. -/
theorem sum_nearAdj_mul_wt_eq_of_subset (h : G.IsGraded d) (v : V) (u : Finset V)
    (hu : ∀ w, G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1 → w ∈ u) :
    ∑ w ∈ u, (nearAdj G v w : ℝ) * G.wt w = d * G.wt v := by
  classical
  rw [← h.eigen v (u.filter fun w => G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1)
    fun w hw => mem_filter.2 ⟨hu w hw, hw⟩, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [nearAdj]
  split_ifs with hn
  · rfl
  · rw [Nat.cast_zero, zero_mul]

/-- The weights of the neighbours of a vertex in any finite set, counted with the numbers of
edges, add up to at most `d` times its weight. -/
theorem sum_nearAdj_mul_wt_le (h : G.IsGraded d) (v : V) (u : Finset V) :
    ∑ w ∈ u, (nearAdj G v w : ℝ) * G.wt w ≤ d * G.wt v := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_finset_near h v
  rw [← h.eigen v (u ∪ u₀) fun w hw => mem_union_right u (hu₀ w hw)]
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (h.wt_pos w).le).trans
    (sum_le_sum_of_subset_of_nonneg subset_union_left fun w _ _ => ?_)
  · by_cases hn : G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1
    · rw [nearAdj, if_pos hn]
    · rw [nearAdj, if_neg hn, Nat.cast_zero]; exact Nat.cast_nonneg _
  · exact mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le

/-- An edge multiplicity times the weight at one end is at most `d` times the weight at the
other end. -/
theorem nearAdj_mul_wt_le (h : G.IsGraded d) (v w : V) :
    (nearAdj G v w : ℝ) * G.wt w ≤ d * G.wt v := by
  simpa using sum_nearAdj_mul_wt_le h v {w}

/-- The eigenvalue of a weighted graded graph is not negative. -/
theorem nonneg_eigenvalue (h : G.IsGraded d) : 0 ≤ d := by
  have := sum_nearAdj_mul_wt_le h G.base ∅
  rw [sum_empty, h.wt_base, mul_one] at this
  exact this

/-- The squares of the numbers of edges from a vertex to finitely many neighbours add up to at
most `d ^ 2`. -/
theorem sum_sq_nearAdj_le (h : G.IsGraded d) (v : V) (u : Finset V) :
    ∑ w ∈ u, (nearAdj G v w : ℝ) ^ 2 ≤ d ^ 2 := by
  refine le_of_mul_le_mul_right ?_ (h.wt_pos v)
  rw [sum_mul]
  calc ∑ w ∈ u, (nearAdj G v w : ℝ) ^ 2 * G.wt v
      ≤ ∑ w ∈ u, d * ((nearAdj G v w : ℝ) * G.wt w) := sum_le_sum fun w _ => by
        have hw := nearAdj_mul_wt_le h w v
        rw [nearAdj_comm h w v] at hw
        calc (nearAdj G v w : ℝ) ^ 2 * G.wt v
            = (nearAdj G v w : ℝ) * ((nearAdj G v w : ℝ) * G.wt v) := by rw [sq, mul_assoc]
          _ ≤ (nearAdj G v w : ℝ) * (d * G.wt w) :=
              mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
          _ = d * ((nearAdj G v w : ℝ) * G.wt w) := mul_left_comm _ _ _
    _ ≤ d * (d * G.wt v) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_nearAdj_mul_wt_le h v u) (nonneg_eigenvalue h)
    _ = d ^ 2 * G.wt v := by rw [sq, mul_assoc]

/-- With `d ^ 2 < k + 1` the squares of the numbers of edges at a vertex add up to at most `k`. -/
theorem sum_sq_nearAdj_le_nat (h : G.IsGraded d) {k : ℕ} (hk : d ^ 2 < k + 1) (v : V)
    (u : Finset V) : ∑ w ∈ u, nearAdj G v w ^ 2 ≤ k := by
  refine Nat.lt_succ_iff.1 ?_
  have := (sum_sq_nearAdj_le h v u).trans_lt hk
  exact_mod_cast this

/-- With `d ^ 2 < k + 1` at most `k` vertices of one level are joined to a given vertex of the
level below. -/
theorem card_children_le (h : G.IsGraded d) {k : ℕ} (hk : d ^ 2 < k + 1) (v : V) (u : Finset V)
    (hu : ∀ w ∈ u, G.depth w = G.depth v + 1) : {w ∈ u | G.adj v w ≠ 0}.card ≤ k := by
  classical
  refine le_trans ?_ (sum_sq_nearAdj_le_nat h hk v u)
  rw [card_eq_sum_ones, sum_filter]
  refine sum_le_sum fun w hw => ?_
  rw [nearAdj_of_succ (hu w hw)]
  split_ifs with h0
  · exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero h0)
  · exact Nat.zero_le _

/-- With `d ^ 2 < k + 1` a level has at most `k` times as many vertices as the one below. -/
theorem card_succ_level_le (h : G.IsGraded d) {k : ℕ} (hk : d ^ 2 < k + 1) {j : ℕ}
    (u₀ u₁ : Finset V) (hu₀ : ∀ w, w ∈ u₀ ↔ G.depth w = j)
    (hu₁ : ∀ w ∈ u₁, G.depth w = j + 1) : u₁.card ≤ k * u₀.card := by
  classical
  calc u₁.card ≤ (u₀.biUnion fun v => {w ∈ u₁ | G.adj v w ≠ 0}).card := card_le_card fun w hw => by
        obtain ⟨p, hp, hpw⟩ := h.exists_parent w (by rw [hu₁ w hw]; omega)
        exact mem_biUnion.2 ⟨p, (hu₀ p).2 (by have := hu₁ w hw; omega), mem_filter.2 ⟨hw, hpw⟩⟩
    _ ≤ ∑ v ∈ u₀, {w ∈ u₁ | G.adj v w ≠ 0}.card := card_biUnion_le
    _ ≤ ∑ _v ∈ u₀, k := sum_le_sum fun v hv =>
        card_children_le h hk v u₁ fun w hw => by rw [hu₁ w hw, (hu₀ v).1 hv]
    _ = k * u₀.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- One step of a piece of the graph stretches the sum of squares by at most `d ^ 2`. -/
theorem sum_sq_step_le {κ : Type*} [Fintype ι] [Fintype κ]
    (hG : G.IsGraded d) (f : ι ↪ V) (g : κ ↪ V) (M : ι → κ → ℕ)
    (hM : ∀ i j, M i j ≤ nearAdj G (f i) (g j)) (z : ι → ℝ) :
    ∑ j, (∑ i, (M i j : ℝ) * z i) ^ 2 ≤ d ^ 2 * ∑ i, z i ^ 2 := by
  have hw : ∀ v, 0 ≤ G.wt v := fun v => (hG.wt_pos v).le
  have hd := nonneg_eigenvalue hG
  have hrow : ∀ i, ∑ j, (M i j : ℝ) * G.wt (g j) ≤ d * G.wt (f i) := fun i => by
    refine le_trans ?_ (sum_nearAdj_mul_wt_le hG (f i) (Finset.univ.map g))
    rw [Finset.sum_map]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hM i j)) (hw _)
  have hcol : ∀ j, ∑ i, (M i j : ℝ) * G.wt (f i) ≤ d * G.wt (g j) := fun j => by
    refine le_trans ?_ (sum_nearAdj_mul_wt_le hG (g j) (Finset.univ.map f))
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [nearAdj_comm hG (g j)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hM i j)) (hw _)
  have hdiv : ∀ i, 0 ≤ z i ^ 2 / G.wt (f i) := fun i => div_nonneg (sq_nonneg _) (hw _)
  calc ∑ j, (∑ i, (M i j : ℝ) * z i) ^ 2
      ≤ ∑ j, (d * G.wt (g j)) * ∑ i, (M i j : ℝ) * (z i ^ 2 / G.wt (f i)) :=
        Finset.sum_le_sum fun j _ => le_trans
          (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
            (fun i _ => mul_nonneg (Nat.cast_nonneg (M i j)) (hw (f i)))
            (fun i _ => mul_nonneg (Nat.cast_nonneg (M i j)) (hdiv i)) fun i _ => le_of_eq (by
              have := (hG.wt_pos (f i)).ne'
              field_simp))
          (mul_le_mul_of_nonneg_right (hcol j)
            (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hdiv i)))
    _ = d * ∑ i, z i ^ 2 / G.wt (f i) * ∑ j, (M i j : ℝ) * G.wt (g j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ d * ∑ i, z i ^ 2 / G.wt (f i) * (d * G.wt (f i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hrow i) (hdiv i)) hd
    _ = d ^ 2 * ∑ i, z i ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hG.wt_pos (f i)).ne'
        field_simp

end SmallIndexSubfactors

end
