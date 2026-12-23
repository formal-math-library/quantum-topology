import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.WordDifferential

/-!
# Powers of the twist about the commutator of the first handle

The regluings form an action of the integers which changes neither the homology of a pair nor its
twist determinant. On tuples the `k`th one conjugates the first handle by the `k`th power of its
commutator. A property stable under one step holds for every power.

## Main results

* `Canon.CassonHeegaard.twistRight_add`, `Canon.CassonHeegaard.twistDet_twistRight`
* `Canon.CassonHeegaard.restriction_twistRight`
* `Canon.CassonHeegaard.sub_eq_zsmul_of_twist_step`
-/

noncomputable section

open Matrix Set
open scoped commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

/-- No regluing changes nothing. -/
@[simp]
theorem twistRight_zero (w : Fin g × Fin 2 → FreeGroup (Fin g)) : twistRight 0 w = w := by
  funext j
  simp [twistRight]

/-- Regluing twice adds the powers. -/
theorem twistRight_add (k l : ℤ) (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    twistRight (k + l) w = twistRight k (twistRight l w) := by
  funext j
  by_cases hj : (j.1 : ℕ) = 0
  · rw [show twistRight k (twistRight l w) j =
        ⁅twistRight l w (j.1, 0), twistRight l w (j.1, 1)⁆ ^ k * twistRight l w j *
          ⁅twistRight l w (j.1, 0), twistRight l w (j.1, 1)⁆ ^ (-k) from if_pos hj,
      commutator_twistRight, twistRight, twistRight, if_pos hj, if_pos hj]
    group
  · simp [twistRight, hj]

/-- Regluing keeps the twist determinant. -/
theorem twistDet_twistRight (k : ℤ) (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    twistDet wU (twistRight k wV) = twistDet wU wV := by
  have h : (fun j : Fin g × Fin 2 => if (j.1 : ℕ) = 0 then 1 else twistRight k wV j) =
      fun j => if (j.1 : ℕ) = 0 then 1 else wV j := by
    funext j
    split_ifs with hj
    · rfl
    · simp [twistRight, hj]
  rw [twistDet, twistDet, homologyMatrix_twistRight, h]

/-- The tuple with the first handle conjugated by the `k`th power of its commutator. -/
def twistTuple (k : ℤ) (x : SUTwoTuple (Fin g × Fin 2)) (j : Fin g × Fin 2) :
    specialUnitaryGroup (Fin 2) ℂ :=
  if (j.1 : ℕ) = 0 then ⁅x (j.1, 0), x (j.1, 1)⁆ ^ k * x j * ⁅x (j.1, 0), x (j.1, 1)⁆ ^ (-k)
  else x j

/-- Restriction along reglued words is restriction followed by the twist. -/
theorem restriction_twistRight (k : ℤ) (w : Fin g × Fin 2 → FreeGroup (Fin g))
    (u : SUTwoTuple (Fin g)) :
    restriction (twistRight k w) u = twistTuple k (restriction w u) := by
  funext j
  unfold restriction twistTuple twistRight
  split_ifs with hj
  · simp only [map_mul, map_zpow, map_commutatorElement]
  · rfl

/-- A quantity which moves by `c` times the twist determinant under one regluing moves by `k` times
as much under `k` of them. -/
theorem sub_eq_zsmul_of_twist_step {N : (Fin g × Fin 2 → FreeGroup (Fin g)) → ℤ} {c : ℤ}
    (step : ∀ w, IsSplittingPair wU w → N (twistRight 1 w) - N w = c * twistDet wU w)
    (h : IsSplittingPair wU wV) (k : ℤ) :
    N (twistRight k wV) - N wV = k * (c * twistDet wU wV) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := step _ (h.twistRight (n : ℤ))
    rw [← twistRight_add, twistDet_twistRight, add_comm (1 : ℤ)] at this
    linear_combination this + ih
  | pred n ih =>
    have := step _ (h.twistRight (-(n : ℤ) - 1))
    rw [← twistRight_add, twistDet_twistRight, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
      at this
    linear_combination ih - this

end Canon.CassonHeegaard

end
