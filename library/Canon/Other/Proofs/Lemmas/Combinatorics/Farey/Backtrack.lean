import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Circle
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Separation

/-!
# Walks of Farey triangles with a chord along an edge

A walk of Farey triangles, each entering the next through a common side, that never leaves a
triangle by the side it entered, only moves into ever smaller arcs of the circle. So when a chord
from a corner of the first triangle to a corner of the last is a Farey edge, the walk turns back
somewhere, or starts at an end of its first side, or stops at an end of its last side.
-/

namespace Canon.ModularWord

open FareyCusp

/-- The corners from any one of them on are met anticlockwise. -/
lemma sbtw_corner_succ (g : ModularWord) (k : Fin 3) :
    sbtw (corner g k) (corner g (k + 1)) (corner g (k + 2)) := by
  fin_cases k
  exacts [sbtw_corner g, sbtw_cyclic_left (sbtw_corner g), sbtw_cyclic_right (sbtw_corner g)]

/-- **A walk along an edge turns back**: the triangles `a j` are glued along the side `k j` of one
and the side `l (j + 1)` of the next, and the corner `m₀` of the first and the corner `m₁` of the
last span a Farey edge. -/
theorem exists_backtrack {N : ℕ} (hN : 0 < N) {a : ℕ → ModularWord} {k l : ℕ → Fin 3}
    (hl : ∀ j < N, corner (a (j + 1)) (l (j + 1)) = corner (a j) (k j + 1))
    (hr : ∀ j < N, corner (a (j + 1)) (l (j + 1) + 1) = corner (a j) (k j))
    {m₀ m₁ : Fin 3} (he : IsEdge (corner (a 0) m₀) (corner (a N) m₁)) :
    (∃ j, 0 < j ∧ j < N ∧ k j = l j) ∨ m₀ ≠ k 0 + 2 ∨ m₁ ≠ l N + 2 := by
  by_contra! h
  obtain ⟨hback, rfl, rfl⟩ := h
  set P := corner (a 0) (k 0)
  set Q := corner (a 0) (k 0 + 1)
  have beyond : ∀ j < N, sbtw (corner (a j) (k j)) (corner (a (j + 1)) (l (j + 1) + 2))
      (corner (a j) (k j + 1)) := fun j hj => by
    have := sbtw_corner_succ (a (j + 1)) (l (j + 1))
    rw [hl j hj, hr j hj] at this
    exact sbtw_cyclic_left this
  have key : ∀ j < N, ∀ x, sbtw (corner (a j) (k j)) x (corner (a j) (k j + 1)) → sbtw P x Q := by
    intro j
    induction j with
    | zero => exact fun _ x hx => hx
    | succ j ih =>
      intro hj x hx
      refine ih (by omega) x ?_
      have hb := beyond j (by omega)
      have hk := hback (j + 1) j.succ_pos hj
      rcases (show ∀ u v : Fin 3, u ≠ v → u = v + 1 ∨ u = v + 2 by decide) _ _ hk with e | e <;>
        rw [e] at hx
      · rw [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl, hr j (by omega)] at hx
        exact sbtw_cyclic_right (sbtw_trans_left (sbtw_cyclic_left hx) (sbtw_cyclic_left hb))
      · rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero, hl j (by omega)] at hx
        exact sbtw_trans_left hb hx
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hc' := key n n.lt_succ_self _ (beyond n n.lt_succ_self)
  exact (isEdge_corner (a 0) ((show ∀ u : Fin 3, u ≠ u + 1 by decide) (k 0))).not_crosses he.symm
    (crosses_of_sbtw hc' (sbtw_cyclic_left (sbtw_corner_succ (a 0) (k 0))))

end Canon.ModularWord
