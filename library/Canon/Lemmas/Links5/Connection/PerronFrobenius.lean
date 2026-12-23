import Canon.Lemmas.Published5.PointedGraph

/-!
# The eigenvector of Perron and Frobenius of a pointed graph

## Main results

* `Links5.exists_eq_mul_weight`: an eigenvector with the same eigenvalue is a multiple of it.
* `Links5.eq_norm_and_eq_weight`: the graph determines the eigenvalue and the eigenvector.
-/

namespace Links5

open Published5

variable {K : PointedGraph}

/-- **A vector with the eigenvalue of Perron and Frobenius is a multiple of their eigenvector.** -/
theorem exists_eq_mul_weight {v : K.Vertex → ℝ}
    (h : ∀ x, ∑ y, Fintype.card (K.Edge x y) * v y = K.norm * v x) :
    ∃ c, ∀ x, v x = c * K.weight x := by
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ (fun x => v x / K.weight x)
    ⟨K.base, Finset.mem_univ _⟩
  set c := v x₀ / K.weight x₀
  let w : K.Vertex → ℝ := fun x => v x - c * K.weight x
  have hw : ∀ x, 0 ≤ w x := fun x =>
    sub_nonneg.2 ((le_div_iff₀ (K.weight_pos x)).1 (hx₀ x (Finset.mem_univ x)))
  have h1 : ∀ x, ∑ y, Fintype.card (K.Edge x y) * w y = K.norm * w x := fun x => by
    have h2 := K.sum_weight x
    simp only [w, mul_sub, Finset.sum_sub_distrib, h, mul_left_comm _ c, ← Finset.mul_sum, h2]
  have h2 : ∀ {x y}, K.Edge x y → w x = 0 → w y = 0 := fun {x y} k hx => by
    have h3 := h1 x
    rw [hx, mul_zero, Finset.sum_eq_zero_iff_of_nonneg
      fun y _ => mul_nonneg (Nat.cast_nonneg _) (hw y)] at h3
    exact (mul_eq_zero.1 (h3 y (Finset.mem_univ y))).resolve_left
      (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨k⟩).ne')
  have h3 : ∀ {x}, Relation.ReflTransGen (fun u v => Nonempty (K.Edge u v)) K.base x →
      (w K.base = 0 ↔ w x = 0) := fun {x} hx => by
    induction hx with
    | refl => exact Iff.rfl
    | tail _ k ih => exact k.elim fun k => ih.trans ⟨h2 k, h2 (K.rev k)⟩
  have h4 : w x₀ = 0 := sub_eq_zero.2 (div_mul_cancel₀ _ (K.weight_pos x₀).ne').symm
  exact ⟨c, fun x => sub_eq_zero.1 ((h3 (K.connected x)).1 ((h3 (K.connected x₀)).2 h4))⟩

/-- **The graph determines the eigenvector and the eigenvalue of Perron and Frobenius.** -/
theorem eq_norm_and_eq_weight {v : K.Vertex → ℝ} {r : ℝ} (hv : ∀ x, 0 < v x) (hb : v K.base = 1)
    (h : ∀ x, ∑ y, Fintype.card (K.Edge x y) * v y = r * v x) : r = K.norm ∧ v = K.weight := by
  have h1 : r * ∑ x, K.weight x * v x = K.norm * ∑ x, K.weight x * v x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [mul_left_comm r, ← h, ← mul_assoc, ← K.sum_weight, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.card_congr (PointedGraph.revEquiv x y)]
    ring
  have h2 : 0 < ∑ x, K.weight x * v x :=
    Finset.sum_pos (fun x _ => mul_pos (K.weight_pos x) (hv x)) ⟨K.base, Finset.mem_univ _⟩
  obtain rfl := mul_right_cancel₀ h2.ne' h1
  obtain ⟨c, hc⟩ := exists_eq_mul_weight h
  refine ⟨rfl, funext fun x => ?_⟩
  rw [hc, K.weight_base, mul_one] at hb
  rw [hc, hb, one_mul]

end Links5
