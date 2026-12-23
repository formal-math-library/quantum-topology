import Canon.Lemmas.StateCircles.Meridian
import Mathlib.Algebra.BigOperators.Fin

/-!
# Parallel circles around a circle

The diagram of this file consists of a circle `b` and of `n` parallel circles around it: each of
them crosses `b` twice, passing under `b` at the first crossing and over `b` at the second.  It is
the blackboard cable of the standard diagram of the Hopf link in which one component is drawn `n`
times; that this is so is proved where the cable is at hand, and here the diagram is only a system
of darts in the language of `Canon.Lemmas.StateCircles.Basic`.

The crossings are the pairs `(c, k)`: the `k`-th parallel circle crosses `b` at `(0, k)`, where
`b` is the over strand, and at `(1, k)`, where `b` is the under strand; the darts `1` and `3` of a
crossing lie on its over strand.  Along `b` one meets the crossings `(0, 0), …, (0, n - 1)` and
then `(1, n - 1), …, (1, 0)`.

## Main results

* `StateCircles.HopfCable.edge`, `StateCircles.HopfCable.smooth`: the arcs of the diagram and the
  smoothing of a state.
* `StateCircles.HopfCable.numCircles_succ`: the last parallel circle adds one circle to a state
  when its two crossings are smoothed in the same way, and none otherwise.
-/

namespace StateCircles

namespace HopfCable

open Contraction

/-- The arcs of the diagram of `n` parallel circles around a circle `b`, on the darts `((c, k), i)`
of its crossings: the `k`-th parallel circle consists of the arc from the dart `0` of `(0, k)` to
the dart `3` of `(1, k)` and the arc from the dart `2` of `(0, k)` to the dart `1` of `(1, k)`; the
circle `b` passes through the darts `3` and `1` of `(0, 0), …, (0, n - 1)` and then through the
darts `2` and `0` of `(1, n - 1), …, (1, 0)`. -/
def edge (n : ℕ) : (Fin 2 × Fin n) × ZMod 4 → (Fin 2 × Fin n) × ZMod 4
  | ((0, k), 0) => ((1, k), 3)
  | ((0, k), 1) => if h : (k : ℕ) + 1 < n then ((0, ⟨k + 1, h⟩), 3) else ((1, k), 2)
  | ((0, k), 2) => ((1, k), 1)
  | ((0, k), 3) =>
    if 0 < (k : ℕ) then ((0, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩), 1) else ((1, k), 0)
  | ((1, k), 0) =>
    if 0 < (k : ℕ) then ((1, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩), 2) else ((0, k), 3)
  | ((1, k), 1) => ((0, k), 2)
  | ((1, k), 2) => if h : (k : ℕ) + 1 < n then ((1, ⟨k + 1, h⟩), 0) else ((0, k), 1)
  | ((1, k), 3) => ((0, k), 0)

/-- The smoothing of the diagram prescribed by a state `t`: the crossing `x` gets the smoothing
of the kind `t x`. -/
def smooth {n : ℕ} (t : Fin 2 × Fin n → Bool) (x : (Fin 2 × Fin n) × ZMod 4) :
    (Fin 2 × Fin n) × ZMod 4 :=
  (x.1, crossingSmooth (t x.1) x.2)

variable {n : ℕ}

theorem edge_zero_one (k : Fin n) :
    edge n ((0, k), 1) = if h : (k : ℕ) + 1 < n then ((0, ⟨k + 1, h⟩), 3) else ((1, k), 2) :=
  rfl

theorem edge_zero_three (k : Fin n) :
    edge n ((0, k), 3) =
      if 0 < (k : ℕ) then ((0, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩), 1)
      else ((1, k), 0) :=
  rfl

theorem edge_one_zero (k : Fin n) :
    edge n ((1, k), 0) =
      if 0 < (k : ℕ) then ((1, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩), 2)
      else ((0, k), 3) :=
  rfl

theorem edge_one_two (k : Fin n) :
    edge n ((1, k), 2) = if h : (k : ℕ) + 1 < n then ((1, ⟨k + 1, h⟩), 0) else ((0, k), 1) :=
  rfl

/-- **The last parallel circle.**  In the diagram of `m + 2` parallel circles around a circle, the
last parallel circle is a circle around an arc of the diagram of the first `m + 1`: a state has
one circle more than its restriction to the first `m + 1` parallel circles when the two crossings
of the last one are smoothed in the same way, and as many otherwise. -/
theorem numCircles_succ (m : ℕ) (t : Fin 2 × Fin (m + 2) → Bool) :
    numCircles (edge (m + 2)) (smooth t) =
      numCircles (edge (m + 1)) (smooth fun x => t (x.1, x.2.castSucc)) +
        if t (0, Fin.last (m + 1)) = t (1, Fin.last (m + 1)) then 1 else 0 := by
  have hlast : ∀ k : Fin (m + 2), ¬ (k : ℕ) < m + 1 → k = Fin.last (m + 1) := fun k hk =>
    Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
  refine numCircles_meridian (edge (m + 2)) (smooth t) (edge (m + 1))
    (smooth fun x => t (x.1, x.2.castSucc)) (fun x => ((x.1.1, x.1.2.castSucc), x.2))
    (fun x => ((x.1, Fin.last (m + 1)), x.2))
    (fun x => if h : (x.1.2 : ℕ) < m + 1 then Sum.inl ((x.1.1, ⟨x.1.2, h⟩), x.2)
      else Sum.inr (x.1.1, x.2))
    ((0, Fin.last m), 1) ((1, Fin.last m), 2) (fun c => t (c, Fin.last (m + 1)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨c, k⟩, i⟩
    exact dif_pos k.2
  · rintro ⟨c, i⟩
    exact dif_neg (lt_irrefl (m + 1))
  · rintro ⟨⟨c, k⟩, i⟩
    by_cases hk : (k : ℕ) < m + 1
    · simp only [dif_pos hk, Sum.elim_inl]
      rfl
    · simp only [dif_neg hk, Sum.elim_inr]
      rw [hlast k hk]
  · rw [edge_zero_one, dif_neg (by simp)]
  · rw [edge_one_two, dif_neg (by simp)]
  · -- the arcs of the first parallel circles
    rintro ⟨⟨c, k⟩, i⟩ hP hQ
    have hk := k.2
    fin_cases c <;> fin_cases i
    · rfl
    · have hk' : (k : ℕ) + 1 < m + 1 := by
        by_contra hk'
        exact hP (by
          have : k = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [this]
          rfl)
      show edge (m + 2) ((0, k.castSucc), 1) = _
      rw [edge_zero_one, dif_pos (show ((k.castSucc : Fin (m + 2)) : ℕ) + 1 < m + 2 by
        rw [Fin.val_castSucc]; omega)]
      show _ = (fun x : (Fin 2 × Fin (m + 1)) × ZMod 4 => ((x.1.1, x.1.2.castSucc), x.2))
        (edge (m + 1) ((0, k), 1))
      rw [edge_zero_one, dif_pos hk']
      rfl
    · rfl
    · show edge (m + 2) ((0, k.castSucc), 3) = (fun x : (Fin 2 × Fin (m + 1)) × ZMod 4 =>
        ((x.1.1, x.1.2.castSucc), x.2)) (edge (m + 1) ((0, k), 3))
      rw [edge_zero_three, edge_zero_three]
      by_cases hk0 : 0 < (k : ℕ)
      · rw [if_pos (by simpa using hk0), if_pos hk0]
        rfl
      · rw [if_neg (by simpa using hk0), if_neg hk0]
    · show edge (m + 2) ((1, k.castSucc), 0) = (fun x : (Fin 2 × Fin (m + 1)) × ZMod 4 =>
        ((x.1.1, x.1.2.castSucc), x.2)) (edge (m + 1) ((1, k), 0))
      rw [edge_one_zero, edge_one_zero]
      by_cases hk0 : 0 < (k : ℕ)
      · rw [if_pos (by simpa using hk0), if_pos hk0]
        rfl
      · rw [if_neg (by simpa using hk0), if_neg hk0]
    · rfl
    · have hk' : (k : ℕ) + 1 < m + 1 := by
        by_contra hk'
        exact hQ (by
          have : k = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [this]
          rfl)
      show edge (m + 2) ((1, k.castSucc), 2) = _
      rw [edge_one_two, dif_pos (show ((k.castSucc : Fin (m + 2)) : ℕ) + 1 < m + 2 by
        rw [Fin.val_castSucc]; omega)]
      show _ = (fun x : (Fin 2 × Fin (m + 1)) × ZMod 4 => ((x.1.1, x.1.2.castSucc), x.2))
        (edge (m + 1) ((1, k), 2))
      rw [edge_one_two, dif_pos hk']
      rfl
    · rfl
  · -- the arc from `P` to the last parallel circle
    show edge (m + 2) ((0, (Fin.last m).castSucc), 1) = _
    rw [edge_zero_one, dif_pos (by simp)]
    rfl
  · show edge (m + 2) ((0, Fin.last (m + 1)), 3) = _
    rw [edge_zero_three, if_pos (by simp)]
    rfl
  · show edge (m + 2) ((1, (Fin.last m).castSucc), 2) = _
    rw [edge_one_two, dif_pos (by simp)]
    rfl
  · show edge (m + 2) ((1, Fin.last (m + 1)), 0) = _
    rw [edge_one_zero, if_pos (by simp)]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · show edge (m + 2) ((0, Fin.last (m + 1)), 1) = _
    rw [edge_zero_one, dif_neg (by simp)]
  · show edge (m + 2) ((1, Fin.last (m + 1)), 2) = _
    rw [edge_one_two, dif_neg (by simp)]
  · intro u
    rfl
  · intro c i
    rfl

end HopfCable

end StateCircles
