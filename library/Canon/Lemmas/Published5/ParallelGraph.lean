import Canon.Published5.PointedGraph

/-!
# Two vertices with parallel edges

* `Published5.parallelGraph m`: the pointed graph with two vertices that are joined by `m` edges.
-/

namespace Published5

/-- Two vertices that are joined by `m` edges. The norm is `m`. -/
def parallelGraph (m : ℕ) [NeZero m] : PointedGraph where
  Vertex := Bool
  Edge u v := {_i : Fin m // u ≠ v}
  rev e := ⟨e.1, e.2.symm⟩
  rev_rev _ := rfl
  base := false
  odd v := v
  odd_base := rfl
  odd_of_edge e := Bool.eq_not.2 e.2.symm
  connected
    | false => .refl
    | true => .single ⟨⟨0, Bool.false_ne_true⟩⟩
  weight _ := 1
  weight_pos _ := one_pos
  weight_base := rfl
  norm := m
  norm_pos := Nat.cast_pos.2 (NeZero.pos m)
  sum_weight u := by
    cases u <;> simp

end Published5
