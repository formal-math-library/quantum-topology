import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumLoci
import Canon.StatementNotions.WebsterWilliamson.PerverseStrata

/-!
# The dimensions of the strata of a closed braid
-/

namespace WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

theorem stratumDim_eq (J : Finset (Fin w.length)) :
    stratumDim k J = (w.length * (n + 2) + n - J.card : ℕ) :=
  topologicalKrullDim_stratum J

theorem neg_eq_of_stratumDim_eq {J : Finset (Fin w.length)} {d : ℕ} (h : stratumDim k J = d) :
    (-d : ℤ) = J.card - (w.length * (n + 2) + n) := by
  rw [stratumDim_eq, Nat.cast_inj] at h
  have hJ : J.card ≤ w.length := (Finset.card_le_univ J).trans_eq (Fintype.card_fin _)
  have := Nat.le_mul_of_pos_right w.length (Nat.succ_pos (n + 1))
  rw [← h, Nat.cast_sub (by lia)]
  push_cast
  ring

end WebsterWilliamson
