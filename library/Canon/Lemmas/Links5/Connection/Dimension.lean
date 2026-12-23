import Canon.Lemmas.Links5.Connection.PerronFrobenius
import Canon.Lemmas.Published5.ConnectionStrings

/-!
# The dimension of a connection

The numbers of vertical edges of a connection send the Perron–Frobenius eigenvector of the lower
graph to a multiple of that of the upper graph.

## Main results

* `Links5.exists_dimension`: the dimension of a connection from a graph to itself.
-/

open scoped Matrix

noncomputable section

namespace Links5

open Published5

variable {K L : PointedGraph}

/-- The numbers of vertical edges commute with the numbers of horizontal edges. -/
theorem sum_card_mul_card (α : Connection K L) (x : K.Vertex) (w : L.Vertex) :
    ∑ y, (Fintype.card (K.Edge x y) * Fintype.card (α.Edge y w) : ℝ) =
      ∑ z, (Fintype.card (α.Edge x z) * Fintype.card (L.Edge z w) : ℝ) := by
  have h1 := congrArg Matrix.trace (α.matrix_mul_conjTranspose x w)
  have h2 := congrArg Matrix.trace (α.conjTranspose_mul_matrix x w)
  rw [Matrix.trace_mul_comm, h2, Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at h1
  have h3 : ∑ y, Fintype.card (K.Edge x y) * Fintype.card (α.Edge y w) =
      ∑ z, Fintype.card (α.Edge x z) * Fintype.card (L.Edge z w) := by
    simpa only [Fintype.card_sigma, Fintype.card_prod] using h1.symm
  exact_mod_cast h3

/-- The vertical edges send the eigenvector of the lower graph to a multiple of itself. -/
theorem exists_sum_card_mul_weight (α : Connection K K) :
    ∃ d, ∀ x, ∑ z, Fintype.card (α.Edge x z) * K.weight z = d * K.weight x := by
  refine exists_eq_mul_weight fun x => ?_
  have h : ∀ y, (Fintype.card (K.Edge x y) : ℝ) * ∑ z, Fintype.card (α.Edge y z) * K.weight z =
      ∑ z, Fintype.card (K.Edge x y) * Fintype.card (α.Edge y z) * K.weight z := fun y => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_card_mul_card]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_left_comm, ← K.sum_weight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_assoc _ _ _

/-- **The dimension of a connection from a graph to itself.** -/
theorem exists_dimension (α : Connection K K) {x₀ z₀ : K.Vertex} (m : α.Edge x₀ z₀) : ∃ d, 0 < d ∧
    (∀ x, ∑ z, Fintype.card (α.Edge x z) * K.weight z = d * K.weight x) ∧
      ∀ z, ∑ x, Fintype.card (α.Edge x z) * K.weight x = d * K.weight z := by
  obtain ⟨d, hd⟩ := exists_sum_card_mul_weight α
  obtain ⟨d', hd'⟩ := exists_sum_card_mul_weight α.contragredient
  change ∀ z, ∑ x, Fintype.card (α.Edge x z) * K.weight x = d' * K.weight z at hd'
  have h1 : d * ∑ x, K.weight x * K.weight x = d' * ∑ x, K.weight x * K.weight x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [← mul_assoc, ← hd, ← hd', Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _
  have h2 : 0 < ∑ x, K.weight x * K.weight x := Finset.sum_pos
    (fun x _ => mul_pos (K.weight_pos x) (K.weight_pos x)) ⟨K.base, Finset.mem_univ _⟩
  obtain rfl := mul_right_cancel₀ h2.ne' h1
  refine ⟨d, pos_of_mul_pos_left ?_ (K.weight_pos x₀).le, hd, hd'⟩
  rw [← hd]
  exact Finset.sum_pos' (fun z _ => mul_nonneg (Nat.cast_nonneg _) (K.weight_pos z).le)
    ⟨z₀, Finset.mem_univ _, mul_pos (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨m⟩)) (K.weight_pos z₀)⟩

end Links5
