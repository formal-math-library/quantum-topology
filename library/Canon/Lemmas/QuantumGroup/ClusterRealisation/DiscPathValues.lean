import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathForm

/-!
# Values of the `D_n` form on path exponents

Closed forms of the exchange form of the `D_n`-quiver on initial pieces of the paths.  A piece is
given by the position `J` of its last vertex, so it has `J + 1` vertices; with `a = i + 1` the
index of the source is `r = J - a`, and `J = 2 a` is the whole path.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein
open QuantumGroup.ClusterTriangle

variable {n : ℕ}

/-- Two pieces of one path: only the order of their lengths matters. -/
theorem form_pathExponent_self (s : Bool) (i : Fin n) {J J' : ℕ} (h : J < J')
    (hJ' : J' ≤ 2 * i + 2) :
    quiverForm (discMatrix n) (pathExponent s i (J + 1)) (pathExponent s i (J' + 1)) = -2 := by
  have := i.isLt
  rw [form_pathExponent_same i i s J J' (by omega) hJ',
    rowPairing_self (by omega) _ _ (min_le_right _ _) (min_le_right _ _),
    rowPairing_self (by omega) (J - _) (J' - _) (by omega) (by omega)]
  (repeat' split) <;> omega

/-- Pieces of two paths of one side that are not neighbours are orthogonal. -/
theorem form_pathExponent_far (s : Bool) (i i' : Fin n)
    (h : (i : ℕ) + 1 < i' ∨ (i' : ℕ) + 1 < i) {J J' : ℕ} (hJ : J ≤ 2 * i + 2)
    (hJ' : J' ≤ 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent s i (J + 1)) (pathExponent s i' (J' + 1)) = 0 := by
  rw [form_pathExponent_same i i' s J J' hJ hJ', rowPairing_far (by omega)]
  split
  · rw [rowPairing_far (by omega), add_zero]
  · rw [add_zero]

/-- A piece of the upper of two neighbouring paths against one of the lower: `1` if the upper
index is below the lower one, strictly for negative upper index, `-1` otherwise, and `0` for two
whole paths. -/
theorem form_pathExponent_succ (s : Bool) (i i' : Fin n) (hii : (i' : ℕ) = i + 1) {J J' : ℕ}
    (hJ : J ≤ 2 * i + 2) (hJ' : J' ≤ 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent s i' (J' + 1)) (pathExponent s i (J + 1)) =
      if J = 2 * i + 2 ∧ J' = 2 * i' + 2 then 0
      else if J' ≤ J + 1 ∧ (J' < i' + 1 → J' ≤ J) then 1 else -1 := by
  rw [form_pathExponent_same i' i s J' J hJ' hJ, rowPairing_swap _ _ _ _ (min J' _), hii,
    rowPairing_succ (by omega) _ _ (min_le_right _ _) (min_le_right _ _)]
  rw [rowPairing_swap (m := n + 1) (T := J' - _),
    rowPairing_succ (by omega) _ _ (by omega) (by omega)]
  (repeat' split) <;> omega

/-- The form between pieces of paths on opposite sides, as one closed expression. -/
theorem form_pathExponent_cross (s : Bool) (i i' : Fin n) {J J' : ℕ} (hJ : J ≤ 2 * i + 2)
    (hJ' : J' ≤ 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent s i (J + 1)) (pathExponent (!s) i' (J' + 1)) =
      if (i : ℕ) + i' + 2 = n then
        (if J = 2 * i + 2 then 1 else 0) - (if J' = 2 * i' + 2 then 1 else 0)
      else if (i : ℕ) + i' + 1 = n then
        (if J' = 2 * i' + 2 then 2 else 0) - (if J = 2 * i + 2 then 2 else 0) +
          (if J = 0 ∧ J' = 2 * i' + 1 then 2 else 0) -
          (if J' = 0 ∧ J = 2 * i + 1 then 2 else 0)
      else if n < (i : ℕ) + i' + 1 then
        (if J + n = i + i' + 1 ∧ J' + i + 1 = i' + 1 + n then 2 else 0) -
          (if J' + n = i + i' + 1 ∧ J + i' + 1 = i + 1 + n then 2 else 0) -
          (if J + n = i + i' ∧ J' + i = i' + 1 + n then 2 else 0) +
          (if J' + n = i + i' ∧ J + i' = i + 1 + n then 2 else 0) -
          (if (i : ℕ) + i' = n ∧ J' = 2 * i' + 2 then 1 else 0) +
          (if (i : ℕ) + i' = n ∧ J = 2 * i + 2 then 1 else 0)
      else 0 := by
  have := i.isLt
  have := i'.isLt
  rw [form_pathExponent_opposite i i' s J J' hJ hJ']
  rcases (show (i : ℕ) + i' + 2 < n ∨ (i : ℕ) + i' + 2 = n ∨ (i : ℕ) + i' + 1 = n ∨
      (i : ℕ) + i' = n ∨ n < (i : ℕ) + i' by omega) with h | h | h | h | h <;>
    by_cases hs : (i' : ℕ) + 1 ≤ J' <;> by_cases hr : (i : ℕ) + 1 ≤ J <;>
    simp (disch := omega) only [if_pos, if_neg, crossPairing_eq] <;>
    omega

end QuantumGroup.ClusterRealisation
