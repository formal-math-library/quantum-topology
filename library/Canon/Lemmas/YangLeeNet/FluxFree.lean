import Canon.Lemmas.YangLeeNet.Model
import Canon.Published.StringNet.GroundSpace

/-!
# The states without flux are the ground states

The Hamiltonian of a golden string net on a honeycomb torus gives the same energy to every plaquette
with a flux.  Its states of energy zero are the states with trivial flux through every plaquette.

## Main results

* `YangLeeNet.ker_hamiltonian`
-/

namespace YangLeeNet

open YangLee

/-- **The ground states are the states without flux.**  On a honeycomb torus of `L × L` plaquettes,
`L ≥ 3`, at a root `s` of `s⁴ = s² + 1` (the Fibonacci and the Yang-Lee model) and for a coupling
`J ≠ 0`, the Hamiltonian annihilates a state exactly when every plaquette operator fixes it. -/
theorem ker_hamiltonian {L : ℕ} [NeZero L] (hL : 3 ≤ L) {s J : ℂ} (hs : s ^ 4 = s ^ 2 + 1)
    (hJ : J ≠ 0) :
    LinearMap.ker (YangLee.StringNet.hamiltonian J s) = Published.StringNet.groundSpace L s := by
  let p : Param ℂ := ⟨s, hs⟩
  have h1 : L ≠ 1 := by omega
  have hP (f : ZMod L × ZMod L) := plaquetteOperator_eq p h1 f
  have h := Module.End.eigenspace_neg_sum_idempotent_card
    (P := fun f : ZMod L × ZMod L => StringNet.plaquetteOperator s f)
    (fun f => by
      rw [IsIdempotentElem, hP, ← map_mul, plaquetteMatrix_mul_self])
    fun f g => by
      rw [hP, hP]
      exact (plaquetteMatrix_comm p h1 h1 (loopsCommute_of_three_le p hL hL) f g).map (transport L)
  have hsum : ∑ f : ZMod L × ZMod L, (1 - StringNet.plaquetteOperator s f) =
      -∑ f : ZMod L × ZMod L, StringNet.plaquetteOperator s f -
        (-(Fintype.card (ZMod L × ZMod L) : ℂ)) • 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, neg_smul, sub_neg_eq_add,
      Nat.cast_smul_eq_nsmul, neg_add_eq_sub]
  rw [StringNet.hamiltonian, LinearMap.ker_smul _ _ hJ, hsum, ← Module.End.eigenspace_def, h]
  exact iInf_congr fun f => by rw [← neg_sub, LinearMap.ker_neg]

end YangLeeNet
